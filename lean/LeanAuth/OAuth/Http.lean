import LeanAuth.OAuth
import LeanAuth.WebAuth
import CommonUtils.Http.BasicAuth
import HttpLean.Transport

namespace LeanAuth.OAuth.Http

structure HttpConfig where
  cache : CacheConfig := { lenientJwks := true }
  timeoutMs : Nat := 10000
  trustAnchorsPEM : Option String := none

structure ManagedOAuthClient where
  client : OAuthClient
  close : IO Unit

/-- Fixed HTTPS JWKS fetcher compatible with `LeanAuth.Provider`. -/
def jwksFetcher (http : HttpLean.Client) (url : String) : Except Error FetchJwks := do
  let uri ← HttpLean.Url.parseInitial url |>.mapError (fun _ => Error.invalidClaims)
  unless uri.scheme == .https do throw .invalidClaims
  if url.utf8ByteSize > 2048 then throw .tooLarge
  return do
    try
      match ← http.send { url, headers := #[("accept", "application/jwk-set+json, application/json")] } with
      | .error _ => return .error .unavailable
      | .ok response =>
          if response.status != 200 || response.body.size > 65536 then return .error .unavailable
          let some text := String.fromUTF8? response.body | return .error .invalidKey
          return .ok text
    catch _ => return .error .unavailable

-- RFC 6749 §2.3.1 encodes the two credentials separately before Basic encoding.
private def basicAuthorization (clientId secret : String) : String :=
  CommonUtils.Http.BasicAuth.format (encodeFormComponent clientId) (encodeFormComponent secret)

/-- Bounded HTTPS form-POST transport for OAuth 2.0 token and revocation endpoints.
An undecodable 200 body is returned as empty. Revocation uses only the status
(RFC 7009 §2.2), while token exchange and refresh require valid JSON. -/
def formTransport (http : HttpLean.Client) : OAuthTransport :=
  let post (url formBody : String) (auth? : Option String) : IO (Except OAuthError (Nat × String)) := do
    let .ok uri := HttpLean.Url.parseInitial url | return .error .invalidConfig
    if uri.scheme != .https || url.utf8ByteSize > 2048 then return .error .invalidConfig
    let headers := #[("content-type", "application/x-www-form-urlencoded"), ("accept", "application/json")]
    try
      match ← http.send {
        method := "POST"
        url
        headers := match auth? with
          | some value => headers.push ("authorization", value)
          | none => headers
        body := formBody.toUTF8
      } with
      | .error _ => return .error .transportError
      | .ok response =>
          if response.body.size > 65536 then return .error .invalidResponse
          let some text := String.fromUTF8? response.body
            | if response.status == 200 then return .ok (200, "") else return .error .invalidResponse
          return .ok (response.status, text)
    catch _ => return .error .transportError
  { postForm := fun url body => post url body none
    postFormBasic := fun url body id secret => post url body (some (basicAuthorization id secret)) }

/-- Construct a production OAuth 2.0 / OIDC client backed by `HttpLean.Transport`
(TLS 1.3 with certificate/hostname verification, redirects disabled, 64 KiB body
cap, finite per-request deadline, and coalesced JWKS caching). -/
def create (config : ProviderConfig) (httpConfig : HttpConfig := {})
    (nowSeconds : IO Nat := unixSeconds) : IO ManagedOAuthClient := do
  unless config.validate.isOk do
    throw (IO.userError "invalid OAuth provider configuration")
  if httpConfig.timeoutMs == 0 || httpConfig.timeoutMs > 30000 then
    throw (IO.userError "invalid OAuth HTTP timeout")
  let http ← HttpLean.Transport.create {
    client := {
      maximumRequestBytes := 65536
      maximumResponseBytes := 65536
      maximumHeaderBytes := 16384
      maximumConnections := 4
      maximumIdleConnections := 2
      timeoutMs := httpConfig.timeoutMs
      redirects := .disabled
    }
    trustAnchorsPEM := httpConfig.trustAnchorsPEM
  }
  try
    let .ok fetch := jwksFetcher http config.jwksEndpoint
      | throw (IO.userError "invalid OAuth JWKS endpoint")
    let jwksProvider ← Provider.create config.idTokenPolicy fetch httpConfig.cache nowSeconds
    let client : OAuthClient := {
      config
      jwksProvider
      transport := formTransport http
      nowSeconds
    }
    return {
      client
      close := do
        jwksProvider.close
        http.close
    }
  catch _ =>
    http.close
    throw (IO.userError "OAuth client initialization failed")

/-- Parsed OpenID Connect Discovery metadata (RFC 8414 / OIDC Discovery 1.0). -/
structure DiscoveryDocument where
  issuer : String
  authorizationEndpoint : String
  tokenEndpoint : String
  jwksUri : String
  revocationEndpoint? : Option String := none
deriving BEq, DecidableEq, Repr

/-- Convert a validated discovery document into a `ProviderConfig`. -/
def DiscoveryDocument.toProviderConfig (doc : DiscoveryDocument)
    (clientId clientSecret redirectUri : String)
    (scopes : Array String := #["openid", "email", "profile"])
    (algorithms : Array Algorithm := #[.rs256])
    (hostedDomain? : Option String := none)
    (accessType? : Option String := none)
    (prompt? : Option String := none)
    (includeGrantedScopes : Bool := false) : Except OAuthError ProviderConfig := do
  let cfg : ProviderConfig := {
    issuer := doc.issuer
    authorizationEndpoint := doc.authorizationEndpoint
    tokenEndpoint := doc.tokenEndpoint
    jwksEndpoint := doc.jwksUri
    revocationEndpoint? := doc.revocationEndpoint?
    clientId
    clientSecret
    redirectUri
    scopes
    algorithms
    hostedDomain?
    accessType?
    prompt?
    includeGrantedScopes
  }
  cfg.validate
  return cfg

private def stripTrailingSlash (url : String) : String :=
  if url.endsWith "/" then (url.dropEnd 1).toString else url

/-- Fetch and validate `<issuer>/.well-known/openid-configuration` over HTTPS.
Enforces exact issuer equality per OIDC Discovery 1.0 §4.3 and HTTPS endpoints. -/
def discover (http : HttpLean.Client) (issuer : String) : IO (Except OAuthError DiscoveryDocument) := do
  let url := stripTrailingSlash issuer ++ "/.well-known/openid-configuration"
  let .ok uri := HttpLean.Url.parseInitial url | return .error .invalidConfig
  if uri.scheme != .https || url.utf8ByteSize > 2048 then return .error .invalidConfig
  try
    match ← http.send { url, headers := #[("accept", "application/json")] } with
    | .error _ => return .error .transportError
    | .ok response =>
        if response.status != 200 || response.body.size > 65536 then return .error .invalidResponse
        let some text := String.fromUTF8? response.body | return .error .invalidResponse
        let .ok json := StrictJson.parse text 65536 | return .error .invalidResponse
        let .ok returnedIssuer := stringField json "issuer" | return .error .invalidResponse
        if returnedIssuer != issuer then return .error .invalidResponse
        let .ok authEndpoint := stringField json "authorization_endpoint" | return .error .invalidResponse
        if authEndpoint.contains '#' then return .error .invalidResponse
        let .ok tokenEndpoint := stringField json "token_endpoint" | return .error .invalidResponse
        let .ok jwksUri := stringField json "jwks_uri" | return .error .invalidResponse
        let .ok revocationEndpoint? := optionalString json "revocation_endpoint" | return .error .invalidResponse
        for endpoint in #[authEndpoint, tokenEndpoint, jwksUri] do
          let .ok parsed := HttpLean.Url.parseInitial endpoint | return .error .invalidResponse
          if parsed.scheme != .https then return .error .invalidResponse
        if let some rev := revocationEndpoint? then
          let .ok parsed := HttpLean.Url.parseInitial rev | return .error .invalidResponse
          if parsed.scheme != .https then return .error .invalidResponse
        return .ok {
          issuer := returnedIssuer
          authorizationEndpoint := authEndpoint
          tokenEndpoint
          jwksUri
          revocationEndpoint?
        }
  catch _ => return .error .transportError

end LeanAuth.OAuth.Http
