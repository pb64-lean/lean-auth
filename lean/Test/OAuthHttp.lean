import HaclStar.Random
import LeanAuth.OAuth.Http
import Test.Fixtures

open LeanAuth LeanAuth.OAuth Test.Fixtures Std Std.Async

private def signIdToken (payload : Lean.Json) (kid : String := "key") : String := Id.run do
  let header := json [("alg", .str "Ed25519"), ("kid", .str kid), ("typ", .str "JWT")]
  let input := Base64Url.encode header.compress.toUTF8 ++ "." ++ Base64Url.encode payload.compress.toUTF8
  return input ++ "." ++ Base64Url.encode (HaclStar.Signature.ed25519Sign seed input.toUTF8)

private def extractFormField (body key : String) : Option String :=
  (body.splitOn "&").findSome? fun pair =>
    let parts := pair.splitOn "="
    if parts.headD "" == key then some (String.intercalate "=" (parts.drop 1)) else none

private def testDiscovery : IO Unit := do
  let base := "https://issuer.example/tenant"
  let issuer := base ++ "/"
  let metadata := json [
    ("issuer", .str issuer),
    ("authorization_endpoint", .str (base ++ "/authorize")),
    ("token_endpoint", .str (base ++ "/token")),
    ("jwks_uri", .str (base ++ "/jwks"))
  ]
  let discover (expected : String) (doc : Lean.Json) := LeanAuth.OAuth.Http.discover {
    send := fun request => do
      check (request.url == base ++ "/.well-known/openid-configuration") "discovery URL"
      return .ok { status := 200, body := doc.compress.toUTF8 }
    stream := fun _ _ => pure (.error .unsupported)
    close := pure ()
  } expected
  let .ok doc ← discover issuer metadata | throw (IO.userError "matching issuer with trailing slash")
  check (doc.issuer == issuer && doc.revocationEndpoint?.isNone) "exact issuer and absent revocation endpoint"
  let .error .invalidResponse ← discover base metadata
    | throw (IO.userError "unexpected trailing slash in returned issuer")
  let .error .invalidResponse ← discover issuer (replace metadata "issuer" (.str base))
    | throw (IO.userError "missing trailing slash in returned issuer")
  for value in #[Lean.toJson (1 : Nat), .bool false, json [], .arr #[], .null] do
    let .error .invalidResponse ← discover issuer (replace metadata "revocation_endpoint" value)
      | throw (IO.userError "non-string revocation endpoint accepted")
  let .error .invalidResponse ← discover issuer
      (replace metadata "authorization_endpoint" (.str (base ++ "/authorize#fragment")))
    | throw (IO.userError "discovered authorization endpoint with fragment accepted")

private def run (rootPath certPath keyPath : String) : IO Unit := do
  testDiscovery
  let root ← IO.FS.readFile rootPath
  let .ok certificates := TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile certPath)
    | throw (IO.userError "fixture certificate PEM")
  let key ← IO.FS.readBinFile keyPath
  check (key.size == 48) "fixture PKCS8 size"
  let (listener, port) ← listenLocalhost 8
  let issuer := s!"https://localhost:{port}"
  let expectedNonce ← Std.Mutex.new ""
  let expectedVerifier ← Std.Mutex.new ""
  let revocations ← Std.Mutex.new (#[] : Array String)
  let now ← LeanAuth.unixSeconds
  -- Independent URLSearchParams and standard Base64 encoding of the test credentials.
  let clientId := "lip:web+1"
  let basic := "Basic bGlwJTNBd2ViJTJCMTpwJTNBYXMlMkJzKyUyNiUyNSUzRCU3RSo="

  let application : HttpLean.Server.Application := { handle := fun incoming => do
    let auth := (incoming.headers.filter (fun h => h.1.toLower == "authorization")).map Prod.snd
    if incoming.path != #["token"] && incoming.path != #["revoke"] then
      check auth.isEmpty "client credentials confined to authenticated POSTs"
    if incoming.path == #[".well-known", "openid-configuration"] then
      let doc := json [
        ("issuer", .str issuer),
        ("authorization_endpoint", .str s!"{issuer}/authorize"),
        ("token_endpoint", .str s!"{issuer}/token"),
        ("jwks_uri", .str s!"{issuer}/jwks"),
        ("revocation_endpoint", .str s!"{issuer}/revoke")
      ]
      return { status := 200, headers := #[("content-type", "application/json")], body := doc.compress.toUTF8 }
    else if incoming.path == #["jwks"] then
      return { status := 200, headers := #[("content-type", "application/jwk-set+json")], body := jwks.toUTF8 }
    else if incoming.path == #["token"] then
      let .ok bodyBytes ← HttpLean.Server.readBody incoming 65536
        | return { status := 400, body := ByteArray.empty }
      let bodyText := (String.fromUTF8? bodyBytes).getD ""
      check (auth == #[basic] && (extractFormField bodyText "client_id").isNone &&
        (extractFormField bodyText "client_secret").isNone) "token request authenticates only with Basic"
      if extractFormField bodyText "grant_type" == some "authorization_code" then
        check (extractFormField bodyText "code" == some "a+b%2B%7E*") "RFC 6749 Appendix B POST encoding"
        let expV ← expectedVerifier.atomically get
        check (extractFormField bodyText "code_verifier" == some expV) "HTTPS token exchange verifier matches"
        let nonce ← expectedNonce.atomically get
        let payload := json [
          ("iss", .str issuer), ("sub", .str "oidc-user-99"), ("aud", .str clientId),
          ("iat", Lean.toJson now), ("exp", Lean.toJson (now + 600)), ("nonce", .str nonce),
          ("email", .str "bob@softshell.ai"), ("email_verified", .bool true), ("name", .str "Bob")
        ]
        let resp := json [
          ("access_token", .str "live-at-1"), ("token_type", .str "Bearer"),
          ("expires_in", Lean.toJson (3600 : Nat)), ("refresh_token", .str "live-rt-1"),
          ("id_token", .str (signIdToken payload))
        ]
        return { status := 200, headers := #[("content-type", "application/json")], body := resp.compress.toUTF8 }
      else if extractFormField bodyText "grant_type" == some "refresh_token" then
        if extractFormField bodyText "refresh_token" == some "bad-utf8" then
          return { status := 200, body := ⟨#[0xff]⟩ }
        check (extractFormField bodyText "refresh_token" == some "live-rt-1") "HTTPS refresh token matches"
        let resp := json [
          ("access_token", .str "live-at-2"), ("token_type", .str "Bearer"),
          ("expires_in", Lean.toJson (3600 : Nat))
        ]
        return { status := 200, headers := #[("content-type", "application/json")], body := resp.compress.toUTF8 }
      else
        return { status := 400, body := "{\"error\":\"invalid_grant\"}".toUTF8 }
    else if incoming.path == #["revoke"] then
      let .ok bytes ← HttpLean.Server.readBody incoming 65536
        | return { status := 400, body := ByteArray.empty }
      check (incoming.method == "POST" && incoming.target == "/revoke") "revocation uses fixed POST URL"
      if bytes == "token=live-rt-1&token_type_hint=refresh_token".toUTF8 then
        check (auth == #[basic]) "confidential revocation requires exactly one Basic header"
        revocations.atomically (modify (·.push "basic"))
      else
        check (auth.isEmpty && bytes == "token=live-at-2&client_id=lip%3Aweb%2B1".toUTF8)
          "public revocation identifies the client without a secret or Authorization header"
        revocations.atomically (modify (·.push "public"))
      -- RFC 7009 §2.2 makes the success body irrelevant, even when it isn't UTF-8.
      return { status := 200, body := ⟨#[0xff]⟩ }
    else
      return { status := 404, body := ByteArray.empty }
  }

  let acceptOne : IO (AsyncTask Unit) := Async.toIO do
    let socket ← listener.accept
    ContextAsync.run <| HttpLean.Transport.serveTlsConnection socket {
      serverRandom := ← HaclStar.Random.bytes 32
      x25519Private := ← HaclStar.Random.sampleX25519Private
      certificateChain := certificates, signingKey := .ed25519 (key.extract 16 48) } application

  -- 1. Test OIDC discovery over real TLS 1.3
  let discServer ← acceptOne
  let discHttp ← HttpLean.Transport.create {
    client := { maximumResponseBytes := 65536, timeoutMs := 5000, redirects := .disabled }
    trustAnchorsPEM := some root
  }
  let doc ← try
      match ← LeanAuth.OAuth.Http.discover discHttp issuer with
      | .ok d => pure d
      | .error e => throw (IO.userError s!"discovery failed: {e}")
    finally discHttp.close
  (Async.ofAsyncTask discServer).block
  check (doc.tokenEndpoint == s!"{issuer}/token" && doc.jwksUri == s!"{issuer}/jwks") "OIDC discovery endpoints"

  -- 2. Test full managed OAuth client over real TLS 1.3 (token exchange + JWKS + refresh + revoke)
  let .ok cfg := doc.toProviderConfig clientId "p:as+s &%=~*"
      "https://lean.softshell.ai/auth/google/callback" (algorithms := #[.ed25519])
    | throw (IO.userError "ProviderConfig from discovery")
  let cfg := { cfg with clientAuthMethod := .clientSecretBasic }
  let managed ← LeanAuth.OAuth.Http.create cfg { trustAnchorsPEM := some root }
  try
    let .ok (tx, _) ← managed.client.startAuthorization
      | throw (IO.userError "startAuthorization")
    expectedNonce.atomically (set tx.nonce)
    expectedVerifier.atomically (set tx.codeVerifier)
    -- HttpLean pools one keep-alive connection to `issuer`, so token + jwks + refresh + revoke reuse it!
    let oauthServer ← acceptOne
    let .ok (tokens, claims) ← managed.client.completeAuthorization tx { code? := some "a b+~*", state? := some tx.state }
      | throw (IO.userError "HTTPS completeAuthorization failed")
    check (tokens.accessToken == "live-at-1" && claims.subject == "oidc-user-99" &&
      claims.email? == some "bob@softshell.ai" && claims.emailVerified) "HTTPS OIDC login verified"
    let .ok refreshed ← managed.client.refreshToken "live-rt-1"
      | throw (IO.userError "HTTPS refreshToken failed")
    check (refreshed.accessToken == "live-at-2" && refreshed.refreshToken? == some "live-rt-1") "HTTPS refresh verified"
    let .error .invalidResponse ← managed.client.refreshToken "bad-utf8"
      | throw (IO.userError "token endpoint must reject invalid UTF-8")
    check ((← managed.client.revokeToken "live-rt-1" (some "refresh_token")).isOk)
      "HTTPS revocation ignores invalid UTF-8 on success"
    let publicClient := { managed.client with config := { cfg with clientSecret := "" } }
    check ((← publicClient.revokeToken "live-at-2").isOk) "public HTTPS revoke verified"
    check ((← revocations.atomically get) == #["basic", "public"]) "server received both revocations exactly once"
    managed.close
    (Async.ofAsyncTask oauthServer).block
  catch err =>
    managed.close
    throw err
  IO.println "LeanAuth OAuth HTTPS end-to-end TLS 1.3 loopback passed"

def main (arguments : List String) : IO Unit :=
  match arguments with
  | [root, cert, key] => run root cert key
  | _ => throw (IO.userError "expected public test trust root, server certificate and test key paths")
