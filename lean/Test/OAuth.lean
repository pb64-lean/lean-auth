import HaclStar.Hmac
import Test.Fixtures

open LeanAuth LeanAuth.OAuth Test.Fixtures Lean

private def rejected (result : Except OAuthError α) (expected : OAuthError) : Bool :=
  match result with | .error err => err == expected | .ok _ => false

private def signIdToken (payload : Lean.Json) (kid : String := "key")
    (typ? : Option String := some "JWT") : String := Id.run do
  let headerFields := [("alg", .str "Ed25519"), ("kid", .str kid)] ++
    (match typ? with | some t => [("typ", .str t)] | none => [])
  let header := json headerFields
  let input := Base64Url.encode header.compress.toUTF8 ++ "." ++ Base64Url.encode payload.compress.toUTF8
  return input ++ "." ++ Base64Url.encode (HaclStar.Signature.ed25519Sign seed input.toUTF8)

def main : IO Unit := do
  -- 1. RFC 7636 Appendix B PKCE S256 test vector
  let rfcVerifier := "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"
  let rfcChallenge := "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM"
  check (Pkce.validVerifier rfcVerifier) "RFC 7636 verifier syntax"
  check (Pkce.challengeOf rfcVerifier == rfcChallenge) "RFC 7636 S256 test vector"
  check (!Pkce.validVerifier "too-short") "short verifier rejected"
  let generated ← Pkce.generate
  check (Pkce.validVerifier generated.verifier) "generated verifier valid"
  check (generated.challenge == Pkce.challengeOf generated.verifier) "generated challenge matches"

  -- 2. Constant-time comparison & URL/form encoding & open-redirect sanitization
  check (constantTimeEqual "abc" "abc") "constant-time equal"
  check (!constantTimeEqual "abc" "abd") "constant-time unequal"
  check (!constantTimeEqual "abc" "ab") "constant-time length mismatch"
  check (percentEncode "https://lean.softshell.ai/auth/google/callback?a=1 b" ==
    "https%3A%2F%2Flean.softshell.ai%2Fauth%2Fgoogle%2Fcallback%3Fa%3D1%20b") "RFC 3986 percent-encoding"
  check (percentEncode "é +~*%" == "%C3%A9%20%2B~%2A%25") "URI component escaping"
  check (encodeForm #[("a&b", "é +~*%"), ("a&b", "")] == "a%26b=%C3%A9+%2B%7E*%25&a%26b=")
    "form escaping preserves repeated fields and empty values"
  check (sanitizeReturnTo (some "/#narrow/channel/general") == "/#narrow/channel/general") "safe relative returnTo"
  check (sanitizeReturnTo (some "//evil.example") == "/") "protocol-relative open redirect blocked"
  check (sanitizeReturnTo (some "https://evil.example") == "/") "absolute open redirect blocked"
  check (sanitizeReturnTo (some "/\r\nSet-Cookie: x=1") == "/") "CRLF returnTo blocked"

  -- 3. ProviderConfig validation & GCP client JSON parsing
  let googleCfg := ProviderConfig.google "client-123" "secret-456"
    "https://lean.softshell.ai/auth/google/callback"
    (accessType? := some "offline") (prompt? := some "select_account") (includeGrantedScopes := true)
  check googleCfg.validate.isOk "Google preset validates"
  check (rejected { googleCfg with trustedAudiences := [""] }.validate .invalidConfig)
    "empty trusted audience rejected"
  check (rejected ({ googleCfg with tokenEndpoint := "http://insecure.example/token" }).validate .invalidConfig)
    "non-HTTPS token endpoint rejected"
  check (rejected ({ googleCfg with redirectUri := "http://evil.example/cb" }).validate .invalidConfig)
    "non-localhost HTTP redirect URI rejected"
  check (({ googleCfg with redirectUri := "http://localhost:8080/auth/google/callback" }).validate.isOk)
    "localhost HTTP redirect URI permitted for dev"

  let sampleGcpJson := json [("web", json [
    ("client_id", .str "819594.apps.googleusercontent.com"),
    ("client_secret", .str "test-secret"),
    ("redirect_uris", .arr #[.str "https://lean.softshell.ai/auth/google/callback", .str "http://localhost:8080/auth/google/callback"])
  ])] |>.compress
  let .ok parsedCfg := ProviderConfig.parseGoogleClientJson sampleGcpJson "https://lean.softshell.ai/auth/google/callback"
    | throw (IO.userError "valid GCP JSON parsed")
  check (parsedCfg.clientId == "819594.apps.googleusercontent.com") "GCP client_id extracted"
  check (rejected (ProviderConfig.parseGoogleClientJson sampleGcpJson "https://other.example/cb") .invalidConfig)
    "unlisted redirect_uri rejected"

  -- 4. Authorization URL generation & callback validation
  let testCfg : ProviderConfig := {
    issuer := "https://issuer.example"
    authorizationEndpoint := "https://issuer.example/authorize"
    tokenEndpoint := "https://issuer.example/token"
    jwksEndpoint := "https://issuer.example/jwks"
    revocationEndpoint? := some "https://issuer.example/revoke"
    clientId := "lip-client"
    clientSecret := "lip-secret"
    redirectUri := "https://lean.softshell.ai/auth/google/callback"
    algorithms := #[.ed25519]
    hostedDomain? := none
    accessType? := some "offline"
    includeGrantedScopes := true
    clockSkewSeconds := 0
  }
  let .ok (tx, authUrl) ← startAuthorization testCfg 600 #["https://www.googleapis.com/auth/calendar.readonly"]
    (returnTo? := some "/chat") (loginHint? := some "alice@softshell.ai") (nowSeconds := pure 1000)
    | throw (IO.userError "startAuthorization succeeded")
  check (authUrl.startsWith "https://issuer.example/authorize?") "authorize URL prefix"
  check (authUrl.contains "scope=openid%20email%20profile%20") "authorization URI retains RFC 3986 spaces"
  check (authUrl.contains "code_challenge_method=S256") "PKCE S256 in authorize URL"
  check (authUrl.contains ("code_challenge=" ++ Pkce.challengeOf tx.codeVerifier)) "PKCE challenge matches verifier"
  check (authUrl.contains ("state=" ++ tx.state)) "state in authorize URL"
  check (authUrl.contains ("nonce=" ++ tx.nonce)) "nonce in authorize URL"
  check (authUrl.contains "access_type=offline") "offline access_type"
  check (authUrl.contains "include_granted_scopes=true") "incremental scopes flag"
  check (tx.expiresAt == 1600 && tx.returnTo == "/chat") "transaction expiry and returnTo"

  for suffix in ["#fragment", "?tenant=one#", "?tenant=one#fragment"] do
    let cfg := { testCfg with authorizationEndpoint := testCfg.authorizationEndpoint ++ suffix }
    check (rejected cfg.validate .invalidConfig && rejected (buildAuthorizationUrl cfg tx) .invalidConfig)
      "authorization endpoints cannot contain a fragment"
  let withQuery := { testCfg with authorizationEndpoint := testCfg.authorizationEndpoint ++ "?tenant=a%23b" }
  let .ok url := buildAuthorizationUrl withQuery tx | throw (IO.userError "valid authorization endpoint query")
  check (url.startsWith (withQuery.authorizationEndpoint ++ "&response_type=code&"))
    "preserve existing query and percent-encoded hash"

  check ((validateCallback tx { code? := some "auth-code-1", state? := some tx.state } 1599).toOption == some "auth-code-1")
    "valid callback accepted"
  check (rejected (validateCallback tx { code? := some "auth-code-1", state? := some tx.state } 1600) .expiredTransaction)
    "expired transaction rejected"
  check (rejected (validateCallback tx { code? := some "auth-code-1", state? := some "wrong-state" } 1100) .invalidState)
    "CSRF state mismatch rejected"
  check (rejected (validateCallback tx { error? := some "access_denied", state? := some tx.state } 1100) .accessDenied)
    "access_denied mapped cleanly"
  check (rejected (validateCallback tx { error? := some "server_error", state? := some tx.state } 1100) .providerError)
    "provider error mapped cleanly"

  -- 5. Filtered JWKS parsing (skips enc / unknown keys, still rejects private fields & duplicates)
  let encKey := json [("kty", .str "RSA"), ("use", .str "enc"), ("kid", .str "enc-1"), ("n", .str "AQAB"), ("e", .str "AQAB")]
  let es384Key := json [("kty", .str "EC"), ("crv", .str "P-384"), ("alg", .str "ES384"), ("use", .str "sig"), ("kid", .str "ec-384"), ("x", .str "AA"), ("y", .str "AA")]
  let mixedJwks := (json [("keys", .arr #[encKey, es384Key, jwk "key"])]).compress
  check (!(parseJwks mixedJwks).isOk) "strict parseJwks rejects mixed set"
  let .ok filteredKeys := parseJwksFiltered mixedJwks | throw (IO.userError "filtered parseJwks accepts mixed set")
  check (filteredKeys.size == 1 && (filteredKeys[0]?.map (·.keyId)) == some "key") "filtered parseJwks keeps valid key"
  let leakedPrivate := (json [("keys", .arr #[replace (jwk "bad") "d" (.str "secret"), jwk "key"])]).compress
  check (!(parseJwksFiltered leakedPrivate).isOk) "filtered parseJwks still rejects private JWK fields"
  let dupKids := (json [("keys", .arr #[encKey, replace (jwk "enc-1") "use" (.str "sig")])]).compress
  check (!(parseJwksFiltered dupKids).isOk) "filtered parseJwks still rejects duplicate kids"

  -- 6. OIDC ID token verification (typ=JWT, omitted typ, nonce, azp, hd, email_verified)
  let idClaims := json [
    ("iss", .str testCfg.issuer), ("sub", .str "google-sub-42"), ("aud", .str testCfg.clientId),
    ("iat", toJson (1000 : Nat)), ("exp", toJson (2000 : Nat)), ("nonce", .str tx.nonce),
    ("email", .str "alice@softshell.ai"), ("email_verified", .bool true),
    ("name", .str "Alice"), ("hd", .str "softshell.ai")
  ]
  let .ok verified := verifyIdToken testCfg filteredKeys 1100 tx.nonce (signIdToken idClaims "key" (some "JWT"))
    | throw (IO.userError "valid JWT-typed ID token")
  check (verified.subject == "google-sub-42" && verified.email? == some "alice@softshell.ai" &&
    verified.emailVerified && verified.name? == some "Alice" && verified.hostedDomain? == some "softshell.ai")
    "OIDC claims extracted"
  check ((verifyIdToken testCfg filteredKeys 1100 tx.nonce (signIdToken idClaims "key" none)).isOk)
    "OIDC ID token without typ header accepted"
  check (rejected (verifyIdToken testCfg filteredKeys 1100 "wrong-nonce" (signIdToken idClaims "key" (some "JWT"))) .nonceMismatch)
    "ID token nonce mismatch rejected"
  let multiAudNoAzp := replace idClaims "aud" (.arr #[.str "other-client", .str testCfg.clientId])
  check (rejected (verifyIdToken testCfg filteredKeys 1100 tx.nonce (signIdToken multiAudNoAzp)) .azpMismatch)
    "multi-audience ID token without azp rejected"
  let multiAudGoodAzp := replace multiAudNoAzp "azp" (.str testCfg.clientId)
  let multiToken := signIdToken multiAudGoodAzp
  check (rejected (verifyIdToken testCfg filteredKeys 1100 tx.nonce multiToken)
    (.invalidIdToken .audienceMismatch)) "matching azp cannot authorize an untrusted audience"
  let trusted := { testCfg with trustedAudiences := ["other-client", "peer"] }
  check ((verifyIdToken trusted filteredKeys 1100 tx.nonce multiToken).isOk)
    "explicitly trusted additional audience and matching azp accepted"
  let mixed := replace multiAudGoodAzp "aud" (.arr #[.str testCfg.clientId, .str "peer", .str "unknown"])
  check (rejected (verifyIdToken trusted filteredKeys 1100 tx.nonce (signIdToken mixed))
    (.invalidIdToken .audienceMismatch)) "each additional audience must be trusted"
  let peerOnly := replace idClaims "aud" (.str "peer")
  check (rejected (verifyIdToken trusted filteredKeys 1100 tx.nonce (signIdToken peerOnly))
    (.invalidIdToken .audienceMismatch)) "trusted peer cannot replace the client"
  check (rejected (verifyIdTokenClaims trusted tx.nonce { verified.identity with audience := #["peer"] })
    (.invalidIdToken .audienceMismatch)) "claims validation independently requires the client"
  for payload in #[multiAudNoAzp, replace multiAudNoAzp "azp" (.str "peer"),
      replace idClaims "azp" (.str "peer")] do
    check (rejected (verifyIdToken trusted filteredKeys 1100 tx.nonce (signIdToken payload)) .azpMismatch)
      "additional trust does not relax azp checks"
  let hdCfg := { testCfg with hostedDomain? := some "softshell.ai" }
  check ((verifyIdToken hdCfg filteredKeys 1100 tx.nonce (signIdToken idClaims)).isOk) "matching hd accepted"
  check (rejected (verifyIdToken hdCfg filteredKeys 1100 tx.nonce (signIdToken (replace idClaims "hd" (.str "other.org")))) .hostedDomainMismatch)
    "wrong hd rejected"

  -- 7. ChaCha20-Poly1305 TokenCipher envelope encryption
  let hexKey := "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
  let .ok keyBytes := TokenCipher.parseKey hexKey | throw (IO.userError "hex key parsed")
  let .ok keyBytesB64 := TokenCipher.parseKey (Base64Url.encode keyBytes) | throw (IO.userError "b64url key parsed")
  check (keyBytes == keyBytesB64) "hex and base64url key equivalence"
  check ((TokenCipher.parseKey (" " ++ hexKey.toUpper ++ "\n")).toOption == some keyBytes)
    "uppercase hex with surrounding whitespace"
  for invalid in [hexKey ++ "00", (hexKey.dropEnd 2).toString, hexKey.replace "1f" "1g"] do
    check (rejected (TokenCipher.parseKey invalid) .cipherError) "invalid hex key rejected"
  let aad := "https://accounts.google.com|sub-42|user-1".toUTF8
  let plaintext := "refresh-token-secret-value"
  -- Independent Node.js crypto vectors (createHmac and createCipheriv).
  let legacy := "v1.ICEiIyQlJicoKSor.AYLuDnSclBfvqsatJxL83RgcG0Y9H_4h84Q0z4UAADsnDYe2paSivE4_"
  let reference := "v2.ICEiIyQlJicoKSorLC0uLzAxMjM0NTY3ODk6Ozw9Pj8.Hhc_eEwirP09_W6mvOrMNfb2MFeB6inqVAnCcKDeoFfMTIQh_eVYXcrV"
  let .ok env ← TokenCipher.encrypt keyBytes aad plaintext | throw (IO.userError "encrypt")
  for sample in [legacy, reference, env] do
    check ((TokenCipher.decrypt keyBytes aad sample).toOption == some plaintext) "envelope decryption"
    check (rejected (TokenCipher.decrypt keyBytes "wrong-aad".toUTF8 sample) .cipherError) "wrong AAD rejected"
    check (rejected (TokenCipher.decrypt (keyBytes.set! 0 255) aad sample) .cipherError) "wrong key rejected"

  let ["v2", saltEnc, ctEnc] := env.splitOn "." | throw (IO.userError "expected v2 envelope")
  let .ok salt := Base64Url.decode saltEnc 32 | throw (IO.userError "salt encoding")
  let .ok ct := Base64Url.decode ctEnc 65552 | throw (IO.userError "ciphertext encoding")
  check (salt.size == 32 && ct.size == plaintext.utf8ByteSize + 16) "v2 salt and tag widths"
  -- RFC 5869 §2.3, one block. Cross-check the writer independently of its HKDF helper.
  let referenceCt (parameter : ByteArray) :=
    let info := "lean-auth/TokenCipher/v2/ChaCha20-Poly1305".toUTF8 ++ parameter
    let subkey := HaclStar.hmacSha256 keyBytes (info.push 1)
    HaclStar.ChaCha20Poly1305.encrypt subkey ⟨Array.replicate 12 0⟩ aad plaintext.toUTF8
  check (ct == referenceCt salt) "v2 per-message key and fixed nonce"
  for badSalt in [salt.extract 0 31, salt.push 0] do
    let malformed := s!"v2.{Base64Url.encode badSalt}.{Base64Url.encode (referenceCt badSalt)}"
    check (rejected (TokenCipher.decrypt keyBytes aad malformed) .cipherError)
      "wrong salt width rejected even with a valid tag"
  let .ok again ← TokenCipher.encrypt keyBytes aad plaintext | throw (IO.userError "second encryption")
  let ["v2", salt2, ct2] := again.splitOn "." | throw (IO.userError "second v2 envelope")
  check (salt2 != saltEnc && ct2 != ctEnc) "repeated encryption uses a fresh salt and subkey"
  let altered := Base64Url.encode (ct.set! 0 (ct[0]! ^^^ 1))
  for invalid in [s!"v2.{salt2}.{ctEnc}", s!"v2.{saltEnc}.{altered}",
      s!"v1.{saltEnc}.{ctEnc}", s!"v3.{saltEnc}.{ctEnc}"] do
    check (rejected (TokenCipher.decrypt keyBytes aad invalid) .cipherError) "altered envelope rejected"

  -- 8. Full mock OAuthClient flow (code exchange, refresh preserving refresh_token, revocation, coalesced RefreshManager)
  let tokenCalls ← Std.Mutex.new (0 : Nat)
  let clock ← IO.mkRef (1100 : Nat)
  let revoked ← Std.Mutex.new false
  let mockTransport : OAuthTransport := {
    postForm := fun url body => do
      check (body.contains "client_id=lip-client" && body.contains "client_secret=lip-secret")
        "client credentials sent on exchange, refresh and revocation"
      if url == testCfg.tokenEndpoint then
        clock.modify (· + 7) -- Simulate time spent waiting for each token response.
        let count ← tokenCalls.atomically do modify (· + 1); get
        if body.contains "grant_type=authorization_code" then
          check (body.contains ("code_verifier=" ++ tx.codeVerifier)) "PKCE verifier sent in exchange"
          let resp := json [
            ("access_token", .str "at-1"), ("token_type", .str "Bearer"),
            ("expires_in", toJson (3600 : Nat)), ("refresh_token", .str "rt-1"),
            ("scope", .str "openid email profile"),
            ("id_token", .str (signIdToken idClaims))
          ]
          return .ok (200, resp.compress)
        else if body.contains "grant_type=refresh_token" then
          let resp := json [
            ("access_token", .str s!"at-refreshed-{count}"), ("token_type", .str "Bearer"),
            ("expires_in", toJson (3600 : Nat))
          ]
          return .ok (200, resp.compress)
        else
          return .ok (400, "{\"error\":\"unsupported_grant_type\"}")
      else if some url == testCfg.revocationEndpoint? then
        check (body == "token=rt-1&token_type_hint=refresh_token&client_id=lip-client&client_secret=lip-secret")
          "revocation authenticates once and preserves token and hint"
        revoked.atomically (set true)
        return .ok (200, "")
      else
        return .error .transportError
  }
  let jwksProv ← Provider.create testCfg.idTokenPolicy (pure (.ok mixedJwks)) { lenientJwks := true } clock.get (pure 0)
  let client : OAuthClient := { config := testCfg, jwksProvider := jwksProv, transport := mockTransport, nowSeconds := clock.get }
  let .ok (tokens, claims) ← client.completeAuthorization tx { code? := some "code-xyz", state? := some tx.state }
    | throw (IO.userError "completeAuthorization succeeded")
  check (tokens.accessToken == "at-1" && tokens.refreshToken? == some "rt-1") "token exchange result"
  check (tokens.expiresAt? == some (1107 + 3600)) "code exchange expiry starts at response receipt"
  check (claims.subject == "google-sub-42") "OIDC subject verified"
  let .ok refreshed ← client.refreshToken "rt-1" | throw (IO.userError "refreshToken succeeded")
  check (refreshed.accessToken.startsWith "at-refreshed-" && refreshed.refreshToken? == some "rt-1")
    "refresh preserved original refresh_token"
  check (refreshed.expiresAt? == some (1114 + 3600)) "refresh expiry starts at response receipt"
  check ((← client.revokeToken "rt-1" (some "refresh_token")).isOk && (← revoked.atomically get))
    "revocation succeeded"
  let basic := { client with config := { testCfg with clientAuthMethod := .clientSecretBasic } }
  check (rejected (← basic.revokeToken "rt-1") .invalidConfig)
    "unsupported Basic authentication cannot fall back to form credentials"
  let special := { testCfg with clientId := "a b+~*", clientSecret := "s&=!" }
  check (buildRevokeBody "a/b" none (some special) ==
    "token=a%2Fb&client_id=a+b%2B%7E*&client_secret=s%26%3D%21")
    "RFC 6749 Appendix B POST form encodes credentials separately from the token"

  -- Coalesced RefreshManager test
  let rm ← RefreshManager.create
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let refreshCount ← Std.Mutex.new (0 : Nat)
  let slowRefresh : IO (Except OAuthError TokenSet) := do
    let c ← refreshCount.atomically do modify (· + 1); get
    if c == 1 then
      entered.resolve ()
      let _ ← IO.wait release.result?
    return .ok { accessToken := s!"shared-{c}", tokenType := "Bearer", refreshToken? := some "rt-1" }
  let grant := "user-1:google"
  let owner ← IO.asTask (rm.coalesce grant slowRefresh) .dedicated
  let _ ← IO.wait entered.result?
  let waiters ← (List.range 8).mapM fun _ => IO.asTask (rm.coalesce grant slowRefresh) .dedicated
  while (← rm.waiterCount grant) < waiters.length do
    IO.sleep 1
  -- Run one more caller synchronously at publication, before resolve returns.
  -- Erasing first would let this caller become a second owner.
  let ⟨inFlight⟩ := rm
  let some (promise, _) ← inFlight.atomically (do return (← get)[grant]?)
    | throw (IO.userError "missing in-flight refresh")
  let joining ← IO.mapTask (fun _ => rm.coalesce grant slowRefresh) promise.result? (sync := true)
  release.resolve ()
  let .ok (.ok ownerTok) ← IO.wait owner | throw (IO.userError "coalesce owner failed")
  check (ownerTok.accessToken == "shared-1") "coalesce owner token"
  for w in waiters do
    let .ok (.ok wTok) ← IO.wait w | throw (IO.userError "coalesce waiter failed")
    check (wTok.accessToken == "shared-1") "coalesce waiter shared result"
  let .ok (.ok joined) ← IO.wait joining | throw (IO.userError "coalesce during publication failed")
  check (joined == ownerTok) "grant still shares the result during publication"
  check ((← refreshCount.atomically get) == 1) "concurrent refreshes coalesced to 1 call"
  let .ok next ← rm.coalesce grant slowRefresh | throw (IO.userError "subsequent refresh failed")
  check (next.accessToken == "shared-2") "completed grant cleared for the next refresh"

  jwksProv.close
  IO.println "LeanAuth OAuth 2.0 / OIDC unit tests passed"
