import LeanAuth.Provider
import HaclStar.Sha256
import HaclStar.Aead
import Std.Data.HashMap
import Std.Sync.Mutex

namespace LeanAuth.OAuth

open Lean

/-- Deliberately redacted: no error retains tokens, client secrets, or peer text. -/
inductive OAuthError where
  | invalidConfig
  | invalidState
  | expiredTransaction
  | accessDenied
  | providerError
  | invalidResponse
  | invalidIdToken (cause : Error)
  | nonceMismatch
  | azpMismatch
  | hostedDomainMismatch
  | cipherError
  | transportError
  | unavailable
deriving BEq, DecidableEq, Repr

instance : ToString OAuthError := ⟨fun error => reprStr error⟩

private theorem or_uint8_eq_zero {x y : UInt8} (h : (x ||| y) = 0) : x = 0 ∧ y = 0 := by
  have hx : x.toBitVec ||| y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
  have hbit : ∀ (i : Nat) (hi : i < 8), x.toBitVec[i] = false ∧ y.toBitVec[i] = false := by
    intro i hi
    have h0 := congrArg (fun bv : BitVec 8 => bv[i]) hx
    simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h0
    exact h0
  constructor
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    change x.toBitVec[i] = (0#8)[i]; simp [(hbit i hi).1]
  · apply UInt8.eq_of_toBitVec_eq; ext i hi
    change y.toBitVec[i] = (0#8)[i]; simp [(hbit i hi).2]

private theorem xor_uint8_eq_zero {x y : UInt8} (h : (x ^^^ y) = 0) : x = y := by
  apply UInt8.eq_of_toBitVec_eq
  have hbv : x.toBitVec ^^^ y.toBitVec = 0#8 := congrArg UInt8.toBitVec h
  ext i hi
  have h0 := congrArg (fun bv : BitVec 8 => bv[i]) hbv
  simp only [BitVec.getElem_xor, BitVec.getElem_zero] at h0
  cases hx : x.toBitVec[i] <;> cases hy : y.toBitVec[i] <;> simp_all

private def ctFold (a b : ByteArray) : Nat → UInt8 → UInt8
  | 0, acc => acc
  | n + 1, acc =>
    let x := a.data[n]?.getD 0
    let y := b.data[n]?.getD 0
    ctFold a b n (acc ||| (x ^^^ y))

private theorem ctFold_eq_zero {a b : ByteArray} (n : Nat) :
    ∀ {acc : UInt8}, ctFold a b n acc = 0 →
      acc = 0 ∧ ∀ i, i < n → a.data[i]?.getD 0 = b.data[i]?.getD 0 := by
  induction n with
  | zero =>
    intro acc h
    exact ⟨h, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    intro acc h
    unfold ctFold at h
    rcases ih h with ⟨hacc, hrest⟩
    rcases or_uint8_eq_zero hacc with ⟨ha, hxor⟩
    refine ⟨ha, fun i hi => ?_⟩
    cases Nat.lt_succ_iff_lt_or_eq.mp hi with
    | inl hlt => exact hrest i hlt
    | inr heq => subst heq; exact xor_uint8_eq_zero hxor

/-- Constant-time byte array comparison without early exit. -/
def constantTimeBytesEqual (a b : ByteArray) : Bool :=
  let lenDiff : UInt8 := if a.size == b.size then 0 else 1
  ctFold a b (max a.size b.size) lenDiff == 0

theorem constantTimeBytesEqual_eq_true {a b : ByteArray}
    (h : constantTimeBytesEqual a b = true) : a = b := by
  unfold constantTimeBytesEqual at h
  have hz : ctFold a b (max a.size b.size) (if a.size == b.size then 0 else 1) = 0 :=
    beq_iff_eq.mp h
  rcases ctFold_eq_zero (max a.size b.size) hz with ⟨hlen, hbytes⟩
  have hsz : a.size = b.size := by
    by_cases heq : a.size = b.size
    · exact heq
    · simp [heq] at hlen
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i ha hb
    have hlt : i < max a.size b.size := Nat.lt_of_lt_of_le ha (Nat.le_max_left _ _)
    have hget := hbytes i hlt
    simp only [Array.getElem?_eq_getElem ha, Array.getElem?_eq_getElem hb, Option.getD_some] at hget
    exact hget

/-- Constant-time UTF-8 string comparison without early exit. -/
def constantTimeEqual (a b : String) : Bool :=
  constantTimeBytesEqual a.toUTF8 b.toUTF8

theorem constantTimeEqual_eq_true {a b : String}
    (h : constantTimeEqual a b = true) : a = b := by
  have hb : a.toUTF8 = b.toUTF8 := constantTimeBytesEqual_eq_true h
  exact String.toByteArray_inj.mp hb

private def hexUpper : Array Char :=
  "0123456789ABCDEF".toList.toArray

private def isUnreservedByte (byte : UInt8) : Bool :=
  let n := byte.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) ||
    n == 45 || n == 46 || n == 95 || n == 126

/-- RFC 3986 percent-encoding of a single query or form parameter component. -/
def percentEncode (value : String) : String := Id.run do
  let bytes := value.toUTF8
  let mut out : Array Char := #[]
  for byte in bytes.data do
    if isUnreservedByte byte then
      out := out.push (Char.ofNat byte.toNat)
    else
      out := out.push '%'
      out := out.push hexUpper[byte.toNat / 16]!
      out := out.push hexUpper[byte.toNat % 16]!
  return String.ofList out.toList

/-- Encode key-value pairs as `application/x-www-form-urlencoded` (RFC 3986 safe). -/
def encodeForm (params : Array (String × String)) : String :=
  String.intercalate "&" <| params.toList.map fun (k, v) =>
    percentEncode k ++ "=" ++ percentEncode v

/-- PKCE S256 verifier and challenge pair (RFC 7636). -/
structure Pkce where
  verifier : String
  challenge : String
deriving BEq, DecidableEq

namespace Pkce

/-- RFC 7636 §4.2 S256 challenge derivation: `BASE64URL(SHA256(ASCII(verifier)))`. -/
def challengeOf (verifier : String) : String :=
  Base64Url.encode (HaclStar.sha256 verifier.toUTF8)

theorem challengeOf_eq (verifier : String) :
    challengeOf verifier = Base64Url.encode (HaclStar.sha256 verifier.toUTF8) := rfl

/-- RFC 7636 §4.1 verifier syntax: 43..128 unreserved characters. -/
def validVerifier (verifier : String) : Bool :=
  let bytes := verifier.toUTF8
  bytes.size ≥ 43 && bytes.size ≤ 128 && bytes.data.all isUnreservedByte

/-- Generate a 256-bit CSPRNG PKCE S256 verifier (43 base64url chars) and challenge. -/
def generate : IO Pkce := do
  let bytes ← IO.getRandomBytes 32
  let verifier := Base64Url.encode bytes
  return { verifier, challenge := challengeOf verifier }

end Pkce

private def isAsciiNoControl (value : String) : Bool :=
  value.toList.all fun c => c.toNat ≥ 33 && c.toNat < 127

private def isHttpsUrl (url : String) : Bool :=
  url.startsWith "https://" && url.utf8ByteSize > 8 && url.utf8ByteSize ≤ 2048 && isAsciiNoControl url

private def isValidRedirectUri (url : String) : Bool :=
  url.utf8ByteSize ≤ 2048 && isAsciiNoControl url &&
    (url.startsWith "https://" && url.utf8ByteSize > 8 ||
     url.startsWith "http://localhost:" || url.startsWith "http://localhost/" ||
     url.startsWith "http://127.0.0.1:" || url.startsWith "http://127.0.0.1/")

/-- OAuth 2.0 / OpenID Connect client configuration for one fixed provider. -/
structure ProviderConfig where
  issuer : String
  authorizationEndpoint : String
  tokenEndpoint : String
  jwksEndpoint : String
  revocationEndpoint? : Option String := none
  clientId : String
  clientSecret : String
  redirectUri : String
  scopes : Array String := #["openid", "email", "profile"]
  algorithms : Array Algorithm := #[.rs256]
  /-- Optional Google Workspace hosted domain (`hd`) restriction. -/
  hostedDomain? : Option String := none
  /-- Optional OAuth `access_type` (e.g. `some "offline"` for refresh tokens). -/
  accessType? : Option String := none
  /-- Optional OIDC `prompt` (e.g. `some "select_account"` or `some "consent"`). -/
  prompt? : Option String := none
  /-- Request incremental authorization when adding scopes later. -/
  includeGrantedScopes : Bool := false
  clockSkewSeconds : Nat := 30
  maximumIdTokenLifetimeSeconds : Nat := 86400

namespace ProviderConfig

/-- Google OpenID Connect / OAuth 2.0 preset. -/
def google (clientId clientSecret redirectUri : String)
    (scopes : Array String := #["openid", "email", "profile"])
    (hostedDomain? : Option String := none)
    (accessType? : Option String := none)
    (prompt? : Option String := none)
    (includeGrantedScopes : Bool := false) : ProviderConfig := {
  issuer := "https://accounts.google.com"
  authorizationEndpoint := "https://accounts.google.com/o/oauth2/v2/auth"
  tokenEndpoint := "https://oauth2.googleapis.com/token"
  jwksEndpoint := "https://www.googleapis.com/oauth2/v3/certs"
  revocationEndpoint? := some "https://oauth2.googleapis.com/revoke"
  clientId
  clientSecret
  redirectUri
  scopes
  algorithms := #[.rs256]
  hostedDomain?
  accessType?
  prompt?
  includeGrantedScopes
}

/-- Derive the `LeanAuth.Policy` used to verify OIDC ID tokens from this provider. -/
def idTokenPolicy (config : ProviderConfig) : Policy := {
  issuer := config.issuer
  audience := config.clientId
  algorithms := config.algorithms
  tokenType := "JWT"
  allowMissingTokenType := true
  clockSkewSeconds := config.clockSkewSeconds
  maximumLifetimeSeconds := config.maximumIdTokenLifetimeSeconds
}

def validate (config : ProviderConfig) : Except OAuthError Unit := do
  unless isHttpsUrl config.issuer &&
      isHttpsUrl config.authorizationEndpoint &&
      isHttpsUrl config.tokenEndpoint &&
      isHttpsUrl config.jwksEndpoint do
    throw .invalidConfig
  if let some revokeUrl := config.revocationEndpoint? then
    unless isHttpsUrl revokeUrl do throw .invalidConfig
  unless isValidRedirectUri config.redirectUri do throw .invalidConfig
  if config.clientId.isEmpty || config.clientId.utf8ByteSize > 512 then throw .invalidConfig
  if config.clientSecret.utf8ByteSize > 1024 then throw .invalidConfig
  if config.scopes.isEmpty || config.scopes.size > 32 ||
      config.scopes.any (fun s => s.isEmpty || s.utf8ByteSize > 256 || !isAsciiNoControl s) then
    throw .invalidConfig
  if config.algorithms.isEmpty then throw .invalidConfig
  if let some hd := config.hostedDomain? then
    if hd.isEmpty || hd.utf8ByteSize > 255 || !isAsciiNoControl hd then throw .invalidConfig
  unless config.idTokenPolicy.validate.isOk do throw .invalidConfig

/-- Parse GCP's downloaded OAuth 2.0 Web Client JSON (`{"web": {...}}`). -/
def parseGoogleClientJson (text redirectUri : String)
    (scopes : Array String := #["openid", "email", "profile"])
    (hostedDomain? : Option String := none)
    (accessType? : Option String := none)
    (prompt? : Option String := none)
    (includeGrantedScopes : Bool := false) : Except OAuthError ProviderConfig := do
  let doc ← StrictJson.parse text 65536 |>.mapError (fun _ => OAuthError.invalidConfig)
  let web ← doc.getObjVal? "web" |>.mapError (fun _ => OAuthError.invalidConfig)
  let clientId ← stringField web "client_id" |>.mapError (fun _ => OAuthError.invalidConfig)
  let clientSecret ← stringField web "client_secret" |>.mapError (fun _ => OAuthError.invalidConfig)
  if let .ok urisJson := web.getObjVal? "redirect_uris" then
    let uris ← urisJson.getArr? |>.mapError (fun _ => OAuthError.invalidConfig)
    let strings ← uris.mapM (fun u => u.getStr? |>.mapError (fun _ => OAuthError.invalidConfig))
    unless strings.contains redirectUri do throw .invalidConfig
  let config := google clientId clientSecret redirectUri scopes hostedDomain? accessType? prompt? includeGrantedScopes
  config.validate
  return config

end ProviderConfig

/-- Sanitize a post-login relative redirect target to prevent open redirects. -/
def sanitizeReturnTo (target? : Option String) : String :=
  match target? with
  | none => "/"
  | some target =>
    if target.startsWith "/" && !target.startsWith "//" && !target.startsWith "/\\" &&
        target.utf8ByteSize ≤ 512 && isAsciiNoControl target then
      target
    else "/"

/-- Single-use pending authorization transaction stored server-side and bound to an HttpOnly cookie. -/
structure AuthTransaction where
  state : String
  nonce : String
  codeVerifier : String
  createdAt : Nat
  expiresAt : Nat
  returnTo : String := "/"
deriving BEq, DecidableEq

/-- Build the provider authorization redirect URL for an existing transaction. -/
def buildAuthorizationUrl (config : ProviderConfig) (tx : AuthTransaction)
    (extraScopes : Array String := #[]) (loginHint? : Option String := none) :
    Except OAuthError String := do
  config.validate
  unless Pkce.validVerifier tx.codeVerifier &&
      !tx.state.isEmpty && tx.state.utf8ByteSize ≤ 256 &&
      !tx.nonce.isEmpty && tx.nonce.utf8ByteSize ≤ 256 do
    throw .invalidState
  for s in extraScopes do
    if s.isEmpty || s.utf8ByteSize > 256 || !isAsciiNoControl s then throw .invalidConfig
  let scopes := (config.scopes.toList ++ extraScopes.toList).eraseDups
  let mut params : Array (String × String) := #[
    ("response_type", "code"),
    ("client_id", config.clientId),
    ("redirect_uri", config.redirectUri),
    ("scope", String.intercalate " " scopes),
    ("state", tx.state),
    ("nonce", tx.nonce),
    ("code_challenge", Pkce.challengeOf tx.codeVerifier),
    ("code_challenge_method", "S256")
  ]
  if let some accessType := config.accessType? then
    params := params.push ("access_type", accessType)
  if let some prompt := config.prompt? then
    params := params.push ("prompt", prompt)
  if config.includeGrantedScopes then
    params := params.push ("include_granted_scopes", "true")
  if let some hd := config.hostedDomain? then
    params := params.push ("hd", hd)
  if let some hint := loginHint? then
    if !hint.isEmpty && hint.utf8ByteSize ≤ 254 && isAsciiNoControl hint then
      params := params.push ("login_hint", hint)
  let separator := if config.authorizationEndpoint.contains '?' then "&" else "?"
  return config.authorizationEndpoint ++ separator ++ encodeForm params

/-- Create a fresh authorization transaction (CSPRNG `state`, `nonce`, PKCE `S256`) and its redirect URL. -/
def startAuthorization (config : ProviderConfig)
    (ttlSeconds : Nat := 600)
    (extraScopes : Array String := #[])
    (returnTo? : Option String := none)
    (loginHint? : Option String := none)
    (nowSeconds : IO Nat := unixSeconds) :
    IO (Except OAuthError (AuthTransaction × String)) := do
  if let .error err := config.validate then return .error err
  if ttlSeconds == 0 || ttlSeconds > 3600 then return .error .invalidConfig
  let stateBytes ← IO.getRandomBytes 32
  let nonceBytes ← IO.getRandomBytes 32
  let pkce ← Pkce.generate
  let now ← nowSeconds
  let tx : AuthTransaction := {
    state := Base64Url.encode stateBytes
    nonce := Base64Url.encode nonceBytes
    codeVerifier := pkce.verifier
    createdAt := now
    expiresAt := now + ttlSeconds
    returnTo := sanitizeReturnTo returnTo?
  }
  match buildAuthorizationUrl config tx extraScopes loginHint? with
  | .error err => return .error err
  | .ok url => return .ok (tx, url)

/-- Parsed query parameters received on the OAuth callback route. -/
structure CallbackParams where
  code? : Option String := none
  state? : Option String := none
  error? : Option String := none
deriving BEq, DecidableEq

private def requireOAuth (condition : Bool) (error : OAuthError) : Except OAuthError Unit :=
  if condition then .ok () else .error error

private theorem bind_oauth_success {α β : Type} {c : Except OAuthError α}
    {next : α → Except OAuthError β} {result : β} :
    (c >>= next) = .ok result ↔ ∃ v, c = .ok v ∧ next v = .ok result := by
  cases c <;> simp [bind, Except.bind]

private theorem requireOAuth_success {cond : Bool} {err : OAuthError} {u : Unit} :
    requireOAuth cond err = .ok u ↔ cond = true := by
  cases u; cases cond <;> simp [requireOAuth]

/-- Validate callback expiry, provider errors, CSRF `state`, and authorization `code`. -/
def validateCallback (tx : AuthTransaction) (params : CallbackParams) (now : Nat) :
    Except OAuthError String := do
  requireOAuth (now < tx.expiresAt) .expiredTransaction
  match params.error? with
  | some err =>
      if err == "access_denied" then throw .accessDenied else throw .providerError
  | none => pure ()
  let some returnedState := params.state? | throw .invalidState
  requireOAuth (!tx.state.isEmpty && constantTimeEqual tx.state returnedState) .invalidState
  let some code := params.code? | throw .invalidResponse
  requireOAuth (!code.isEmpty && code.utf8ByteSize ≤ 4096) .invalidResponse
  return code

/-- Successful callback validation guarantees an unexpired transaction, no provider error,
exact constant-time state match, and a bounded non-empty authorization code. -/
theorem validateCallback_success {tx : AuthTransaction} {params : CallbackParams} {now : Nat}
    {code : String} (success : validateCallback tx params now = .ok code) :
    now < tx.expiresAt ∧
    params.error? = none ∧
    params.state? = some tx.state ∧
    params.code? = some code ∧
    code.isEmpty = false ∧
    code.utf8ByteSize ≤ 4096 := by
  unfold validateCallback at success
  cases hnow : decide (now < tx.expiresAt) with
  | false => simp [requireOAuth, hnow, bind, Except.bind] at success
  | true =>
    have hlt : now < tx.expiresAt := of_decide_eq_true hnow
    cases herr : params.error? with
    | some err =>
      by_cases hden : err = "access_denied"
      · simp [requireOAuth, hnow, herr, hden, bind, Except.bind, throw, throwThe] at success
      · simp [requireOAuth, hnow, herr, hden, bind, Except.bind, throw, throwThe] at success
    | none =>
      cases hst : params.state? with
      | none => simp [requireOAuth, hnow, herr, hst, bind, Except.bind, throw, throwThe] at success
      | some returnedState =>
        cases hmatch : (!tx.state.isEmpty && constantTimeEqual tx.state returnedState) with
        | false =>
          simp [requireOAuth, hnow, herr, hst, hmatch, bind, Except.bind] at success
        | true =>
          have hct : constantTimeEqual tx.state returnedState = true := (Bool.and_eq_true _ _ |>.mp hmatch).2
          have hsteq : tx.state = returnedState := constantTimeEqual_eq_true hct
          cases hcode : params.code? with
          | none =>
            simp [requireOAuth, hnow, herr, hst, hmatch, hcode, bind, Except.bind, throw, throwThe] at success
          | some c =>
            cases hcv : (!c.isEmpty && decide (c.utf8ByteSize ≤ 4096)) with
            | false =>
              simp [requireOAuth, hnow, herr, hst, hmatch, hcode, hcv, bind, Except.bind] at success
            | true =>
              simp only [requireOAuth, hnow, herr, hst, hmatch, hcode, hcv, bind, Except.bind,
                pure, Except.pure, ↓reduceIte, Except.ok.injEq] at success
              subst success
              rcases Bool.and_eq_true _ _ |>.mp hcv with ⟨hne, hbound⟩
              exact ⟨hlt, rfl, congrArg some hsteq.symm, rfl,
                by cases hc : c.isEmpty <;> simp_all,
                of_decide_eq_true hbound⟩

/-- Build the `application/x-www-form-urlencoded` body for `grant_type=authorization_code`. -/
def buildCodeExchangeBody (config : ProviderConfig) (code codeVerifier : String) : String :=
  let base : Array (String × String) := #[
    ("grant_type", "authorization_code"),
    ("code", code),
    ("redirect_uri", config.redirectUri),
    ("client_id", config.clientId),
    ("code_verifier", codeVerifier)
  ]
  let params := if config.clientSecret.isEmpty then base else base.push ("client_secret", config.clientSecret)
  encodeForm params

/-- Build the `application/x-www-form-urlencoded` body for `grant_type=refresh_token`. -/
def buildRefreshBody (config : ProviderConfig) (refreshToken : String)
    (scopes? : Option (Array String) := none) : String :=
  let base : Array (String × String) := #[
    ("grant_type", "refresh_token"),
    ("refresh_token", refreshToken),
    ("client_id", config.clientId)
  ]
  let params := if config.clientSecret.isEmpty then base else base.push ("client_secret", config.clientSecret)
  let params := match scopes? with
    | some scopes => if scopes.isEmpty then params else params.push ("scope", String.intercalate " " scopes.toList)
    | none => params
  encodeForm params

/-- Build the `application/x-www-form-urlencoded` body for RFC 7009 token revocation. -/
def buildRevokeBody (token : String) (tokenTypeHint? : Option String := none) : String :=
  let base : Array (String × String) := #[("token", token)]
  let params := match tokenTypeHint? with
    | some hint => base.push ("token_type_hint", hint)
    | none => base
  encodeForm params

/-- Parsed OAuth 2.0 token response (RFC 6749 §5.1). Intentionally has no `Repr`/`ToString`
to prevent accidental secret leakage in logs. -/
structure TokenSet where
  accessToken : String
  tokenType : String
  expiresIn? : Option Nat := none
  expiresAt? : Option Nat := none
  refreshToken? : Option String := none
  scope? : Option String := none
  idToken? : Option String := none
deriving BEq, DecidableEq, Inhabited

/-- Parse a bounded OAuth 2.0 JSON token response using `StrictJson.parse`. -/
def parseTokenResponse (body : String) (now : Nat) : Except OAuthError TokenSet := do
  let doc ← StrictJson.parse body 65536 |>.mapError (fun _ => OAuthError.invalidResponse)
  let accessToken ← stringField doc "access_token" |>.mapError (fun _ => OAuthError.invalidResponse)
  if accessToken.isEmpty || accessToken.utf8ByteSize > 16384 then throw .invalidResponse
  let tokenType ← stringField doc "token_type" |>.mapError (fun _ => OAuthError.invalidResponse)
  if tokenType.isEmpty || tokenType.utf8ByteSize > 64 then throw .invalidResponse
  let expiresIn? ← match doc.getObjVal? "expires_in" with
    | .error _ => pure none
    | .ok val =>
      let n ← val.getNat? |>.mapError (fun _ => OAuthError.invalidResponse)
      if n == 0 || n > 31536000 then throw .invalidResponse
      pure (some n)
  let refreshToken? ← optionalString doc "refresh_token" |>.mapError (fun _ => OAuthError.invalidResponse)
  if let some rt := refreshToken? then
    if rt.isEmpty || rt.utf8ByteSize > 16384 then throw .invalidResponse
  let scope? ← optionalString doc "scope" |>.mapError (fun _ => OAuthError.invalidResponse)
  let idToken? ← optionalString doc "id_token" |>.mapError (fun _ => OAuthError.invalidResponse)
  if let some idt := idToken? then
    if idt.isEmpty || idt.utf8ByteSize > 32768 then throw .invalidResponse
  return {
    accessToken
    tokenType
    expiresIn?
    expiresAt? := expiresIn?.map (now + ·)
    refreshToken?
    scope?
    idToken?
  }

/-- Verified OpenID Connect ID token claims. -/
structure OidcClaims where
  identity : Identity
  issuer : String
  subject : String
  nonce : String
  email? : Option String := none
  emailVerified : Bool := false
  name? : Option String := none
  picture? : Option String := none
  hostedDomain? : Option String := none
  authorizedParty? : Option String := none

private def optionalBool (document : Json) (key : String) : Except OAuthError (Option Bool) :=
  match document.getObjVal? key with
  | .error _ => .ok none
  | .ok val => val.getBool? |>.map some |>.mapError (fun _ => OAuthError.invalidResponse)

/-- Validate OIDC Core §3.1.3.7 claims on an already signature-verified `LeanAuth.Identity`. -/
def verifyIdTokenClaims (config : ProviderConfig) (expectedNonce : String)
    (identity : Identity) : Except OAuthError OidcClaims := do
  requireOAuth (!expectedNonce.isEmpty) .nonceMismatch
  let nonce ← stringField identity.claims "nonce" |>.mapError (fun _ => OAuthError.nonceMismatch)
  requireOAuth (constantTimeEqual expectedNonce nonce) .nonceMismatch
  let azp? ← optionalString identity.claims "azp" |>.mapError (fun _ => OAuthError.azpMismatch)
  requireOAuth (azp?.all (· == config.clientId)) .azpMismatch
  requireOAuth (identity.audience.size ≤ 1 || azp? == some config.clientId) .azpMismatch
  let hd? ← optionalString identity.claims "hd" |>.mapError (fun _ => OAuthError.hostedDomainMismatch)
  requireOAuth (config.hostedDomain?.all (fun requiredHd => hd? == some requiredHd)) .hostedDomainMismatch
  let email? ← optionalString identity.claims "email" |>.mapError (fun _ => OAuthError.invalidResponse)
  let emailVerified? ← optionalBool identity.claims "email_verified"
  let name? ← optionalString identity.claims "name" |>.mapError (fun _ => OAuthError.invalidResponse)
  let picture? ← optionalString identity.claims "picture" |>.mapError (fun _ => OAuthError.invalidResponse)
  return {
    identity
    issuer := identity.issuer
    subject := identity.subject
    nonce
    email?
    emailVerified := emailVerified?.getD false
    name?
    picture?
    hostedDomain? := hd?
    authorizedParty? := azp?
  }

/-- Verify an OIDC ID token's signature, standard JWT claims, nonce, `azp`, and optional `hd`. -/
def verifyIdToken (config : ProviderConfig) (keys : Array VerificationKey) (now : Nat)
    (expectedNonce : String) (idToken : String) : Except OAuthError OidcClaims := do
  let identity ← LeanAuth.verify config.idTokenPolicy keys now idToken
    |>.mapError OAuthError.invalidIdToken
  verifyIdTokenClaims config expectedNonce identity

/-- OIDC ID-token verification evidence: chains `LeanAuth.verify` with OIDC Core §3.1.3.7
`nonce`, `azp`, and optional `hd` enforcement. -/
structure OidcVerificationEvidence (config : ProviderConfig) (keys : Array VerificationKey)
    (now : Nat) (expectedNonce : String) (raw : String) (claims : OidcClaims) : Prop where
  jwtVerified : LeanAuth.verify config.idTokenPolicy keys now raw = .ok claims.identity
  issuer : claims.issuer = config.issuer
  subject : claims.subject = claims.identity.subject
  nonceClaim : stringField claims.identity.claims "nonce" = .ok claims.nonce
  nonceMatches : claims.nonce = expectedNonce
  azpMatches : ∀ azp, claims.authorizedParty? = some azp → azp = config.clientId
  multiAudienceAzp : claims.identity.audience.size > 1 → claims.authorizedParty? = some config.clientId
  hostedDomainMatches : ∀ hd, config.hostedDomain? = some hd → claims.hostedDomain? = some hd

private theorem verifyIdTokenClaims_success {config : ProviderConfig} {expectedNonce : String}
    {identity : Identity} {claims : OidcClaims}
    (hiss : identity.issuer = config.issuer)
    (success : verifyIdTokenClaims config expectedNonce identity = .ok claims) :
    claims.identity = identity ∧
    claims.issuer = config.issuer ∧
    claims.subject = identity.subject ∧
    stringField identity.claims "nonce" = .ok claims.nonce ∧
    claims.nonce = expectedNonce ∧
    (∀ azp, claims.authorizedParty? = some azp → azp = config.clientId) ∧
    (identity.audience.size > 1 → claims.authorizedParty? = some config.clientId) ∧
    (∀ hd, config.hostedDomain? = some hd → claims.hostedDomain? = some hd) := by
  unfold verifyIdTokenClaims at success
  simp only [bind_oauth_success, requireOAuth_success, exists_const, pure, Except.pure, Except.ok.injEq] at success
  rcases success with ⟨_, nonce, hnonceRead, hnonceCt, azp?, _, hazpAll, hmulti, hd?, _, hhdAll,
    email?, _, ev?, _, name?, _, pic?, _, hret⟩
  subst hret
  have hnonceStr : stringField identity.claims "nonce" = .ok nonce := by
    cases h : stringField identity.claims "nonce" with
    | error _ => simp [h, Except.mapError] at hnonceRead
    | ok v => simpa only [h, Except.mapError, Except.ok.injEq] using hnonceRead
  have hnonceEq : nonce = expectedNonce := (constantTimeEqual_eq_true hnonceCt).symm
  refine ⟨rfl, hiss, rfl, hnonceStr, hnonceEq, ?_, ?_, ?_⟩
  · intro azp hazp
    subst hazp
    simpa [Option.all, beq_iff_eq] using hazpAll
  · intro hgt
    have hnotle : ¬ (identity.audience.size ≤ 1) := Nat.not_le_of_gt hgt
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hmulti
    exact hmulti.resolve_left hnotle
  · intro hd hreq
    rw [hreq] at hhdAll
    simpa [Option.all, beq_iff_eq] using hhdAll

theorem verifyIdToken_success {config : ProviderConfig} {keys : Array VerificationKey}
    {now : Nat} {expectedNonce raw : String} {claims : OidcClaims}
    (success : verifyIdToken config keys now expectedNonce raw = .ok claims) :
    OidcVerificationEvidence config keys now expectedNonce raw claims := by
  unfold verifyIdToken at success
  rcases bind_oauth_success.mp success with ⟨identity, hjwtMap, hclaims⟩
  have hjwt : LeanAuth.verify config.idTokenPolicy keys now raw = .ok identity := by
    cases h : LeanAuth.verify config.idTokenPolicy keys now raw with
    | error _ => simp [h, Except.mapError] at hjwtMap
    | ok id => simpa only [h, Except.mapError, Except.ok.injEq] using hjwtMap
  rcases verify_success hjwt with ⟨_, _, _, _, _, _, _, hev⟩
  have hiss : identity.issuer = config.issuer := hev.identityPolicy.issuer
  rcases verifyIdTokenClaims_success hiss hclaims with
    ⟨hid, hiss', hsub, hnc, hneq, hazp, hmulti, hhd⟩
  rw [← hid] at hjwt hsub hnc hmulti
  exact ⟨hjwt, hiss', hsub, hnc, hneq, hazp, hmulti, hhd⟩

/-! Authenticated encryption for OAuth tokens at rest (ChaCha20-Poly1305, RFC 8439).
Ciphertexts bind AAD (such as issuer + subject + user ID) and serialize as
`v1.<base64url-nonce>.<base64url-ciphertext-and-tag>`. -/
namespace TokenCipher

private def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

private def decodeHex32 (text : String) : Option ByteArray := do
  let chars := text.toList.toArray
  guard (chars.size == 64)
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [:32] do
    let hi ← hexVal chars[2 * i]!
    let lo ← hexVal chars[2 * i + 1]!
    out := out.push (UInt8.ofNat (16 * hi + lo))
  return out

/-- Parse a 32-byte encryption key from 64 hex characters or canonical 43-char base64url. -/
def parseKey (raw : String) : Except OAuthError ByteArray := do
  let trimmed := raw.trimAscii.toString
  if let some bytes := decodeHex32 trimmed then
    return bytes
  match Base64Url.decode trimmed 32 with
  | .ok bytes =>
      if bytes.size == 32 then return bytes else throw .cipherError
  | .error _ => throw .cipherError

/-- Encrypt `plaintext` under 32-byte `key` with authenticated `aad` and a fresh 96-bit CSPRNG nonce. -/
def encrypt (key aad : ByteArray) (plaintext : String) : IO (Except OAuthError String) := do
  if key.size != 32 || plaintext.utf8ByteSize > 65536 then return .error .cipherError
  let nonce ← IO.getRandomBytes 12
  if nonce.size != 12 then return .error .cipherError
  let ct := HaclStar.ChaCha20Poly1305.encrypt key nonce aad plaintext.toUTF8
  if ct.size < 16 then return .error .cipherError
  return .ok ("v1." ++ Base64Url.encode nonce ++ "." ++ Base64Url.encode ct)

/-- Decrypt and authenticate an envelope produced by `encrypt`, verifying `aad`. -/
def decrypt (key aad : ByteArray) (envelope : String) : Except OAuthError String := do
  if key.size != 32 || envelope.utf8ByteSize > 131072 then throw .cipherError
  let ["v1", nonceEnc, ctEnc] := envelope.splitOn "." | throw .cipherError
  let nonce ← Base64Url.decode nonceEnc 12 |>.mapError (fun _ => OAuthError.cipherError)
  if nonce.size != 12 then throw .cipherError
  let ct ← Base64Url.decode ctEnc 65552 |>.mapError (fun _ => OAuthError.cipherError)
  if ct.size < 16 then throw .cipherError
  let some plainBytes := HaclStar.ChaCha20Poly1305.decrypt key nonce aad ct | throw .cipherError
  let some text := String.fromUTF8? plainBytes | throw .cipherError
  return text

end TokenCipher

/-- Abstract bounded HTTPS form-POST capability for OAuth token/revocation endpoints. -/
structure OAuthTransport where
  /-- `postForm url formBody` returns `(httpStatus, responseBody)`. -/
  postForm : String → String → IO (Except OAuthError (Nat × String))

/-- Transport-independent OAuth 2.0 / OIDC client combining PKCE code exchange,
coalesced JWKS ID-token verification, token refresh, and token revocation. -/
structure OAuthClient where
  config : ProviderConfig
  jwksProvider : Provider
  transport : OAuthTransport
  nowSeconds : IO Nat := unixSeconds

namespace OAuthClient

def startAuthorization (client : OAuthClient)
    (ttlSeconds : Nat := 600)
    (extraScopes : Array String := #[])
    (returnTo? : Option String := none)
    (loginHint? : Option String := none) :
    IO (Except OAuthError (AuthTransaction × String)) :=
  LeanAuth.OAuth.startAuthorization client.config ttlSeconds extraScopes returnTo? loginHint? client.nowSeconds

/-- Complete an Authorization Code + PKCE callback:
1. Validate callback expiry, provider error, CSRF `state`, and authorization `code`.
2. Exchange `code` + `codeVerifier` at the provider's token endpoint.
3. Verify the returned OIDC `id_token` signature (via coalesced JWKS cache) and `nonce`/`azp`/`hd`. -/
def completeAuthorization (client : OAuthClient) (tx : AuthTransaction)
    (params : CallbackParams) : IO (Except OAuthError (TokenSet × OidcClaims)) := do
  let now ← client.nowSeconds
  let code ← match validateCallback tx params now with
    | .error err => return .error err
    | .ok code => pure code
  let formBody := buildCodeExchangeBody client.config code tx.codeVerifier
  let (status, respBody) ← match ← client.transport.postForm client.config.tokenEndpoint formBody with
    | .error err => return .error err
    | .ok pair => pure pair
  if status != 200 then return .error .providerError
  let tokens ← match parseTokenResponse respBody now with
    | .error err => return .error err
    | .ok t => pure t
  let some idToken := tokens.idToken? | return .error .invalidResponse
  let identity ← match ← client.jwksProvider.authenticate idToken with
    | .error err => return .error (.invalidIdToken err)
    | .ok id => pure id
  match verifyIdTokenClaims client.config tx.nonce identity with
  | .error err => return .error err
  | .ok claims => return .ok (tokens, claims)

/-- Exchange a refresh token for a fresh access token, preserving `refreshToken` if the
provider omits a rotated token (standard Google behavior). -/
def refreshToken (client : OAuthClient) (currentRefreshToken : String)
    (scopes? : Option (Array String) := none) : IO (Except OAuthError TokenSet) := do
  if currentRefreshToken.isEmpty then return .error .invalidConfig
  let now ← client.nowSeconds
  let formBody := buildRefreshBody client.config currentRefreshToken scopes?
  let (status, respBody) ← match ← client.transport.postForm client.config.tokenEndpoint formBody with
    | .error err => return .error err
    | .ok pair => pure pair
  if status != 200 then return .error .providerError
  match parseTokenResponse respBody now with
  | .error err => return .error err
  | .ok tokens =>
      return .ok { tokens with refreshToken? := tokens.refreshToken?.or (some currentRefreshToken) }

/-- Revoke an access or refresh token at the provider's RFC 7009 revocation endpoint. -/
def revokeToken (client : OAuthClient) (token : String)
    (tokenTypeHint? : Option String := none) : IO (Except OAuthError Unit) := do
  let some revokeUrl := client.config.revocationEndpoint? | return .error .invalidConfig
  if token.isEmpty then return .error .invalidConfig
  let formBody := buildRevokeBody token tokenTypeHint?
  match ← client.transport.postForm revokeUrl formBody with
  | .error err => return .error err
  | .ok (status, _) =>
      if status == 200 then return .ok () else return .error .providerError

end OAuthClient

/-- Per-grant coalesced refresh coordinator so concurrent in-app API requests never
double-refresh (and invalidate) rotating OAuth refresh tokens. -/
structure RefreshManager where
  private inFlight : Std.Mutex (Std.HashMap String (IO.Promise (Except OAuthError TokenSet) × Nat))

namespace RefreshManager

def create : IO RefreshManager := do
  return { inFlight := ← Std.Mutex.new {} }

/-- Number of callers currently waiting on an in-flight refresh for `grantKey`. -/
def waiterCount (manager : RefreshManager) (grantKey : String) : IO Nat :=
  manager.inFlight.atomically do
    return ((← get)[grantKey]?.map Prod.snd).getD 0

/-- Execute `action` once per `grantKey`; concurrent callers share its result. -/
def coalesce (manager : RefreshManager) (grantKey : String)
    (action : IO (Except OAuthError TokenSet)) : IO (Except OAuthError TokenSet) := do
  let existingOrMine ← manager.inFlight.atomically do
    let map ← get
    match map[grantKey]? with
    | some (promise, waiters) =>
      set (map.insert grantKey (promise, waiters + 1))
      return Sum.inl promise
    | none =>
      let promise ← IO.Promise.new
      set (map.insert grantKey (promise, 0))
      return Sum.inr promise
  match existingOrMine with
  | .inl promise =>
      match ← IO.wait promise.result? with
      | some res => return res
      | none => return .error .unavailable
  | .inr promise =>
      let result ← try action catch _ => pure (.error .unavailable)
      manager.inFlight.atomically do modify (·.erase grantKey)
      promise.resolve result
      return result

end RefreshManager

end LeanAuth.OAuth
