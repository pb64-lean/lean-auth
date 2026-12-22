import LeanAuth.Password
import LeanAuth.WebAuth
import HaclStar.Hex

open LeanAuth

private def ensure (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError s!"Password/WebAuth test failed: {msg}")

private def isOkEq [BEq α] (res : Except ε α) (expected : α) : Bool :=
  match res with | .ok v => v == expected | .error _ => false

private def isErrEq [BEq ε] (res : Except ε α) (expected : ε) : Bool :=
  match res with | .error e => e == expected | .ok _ => false

-- Check the fallback computation by definitional equality. A test of just its
-- final Boolean would also pass if the comparison were short-circuited.
example (stored : Option String) (password : String) (policy : Password.Policy)
    (valid : policy.valid password = true) (missing : stored.bind Password.parseHash = none) :
    Password.verify stored password policy = (do
      unless policy.iterations > 0 && policy.iterations ≤ Password.maxVerifyIterations do
        throw .derivationFailed
      let derived ← Password.deriveHex ⟨Array.replicate 16 0⟩ password policy.iterations
      return HaclStar.ConstantTime.stringEqual (String.ofList (List.replicate 64 '0')) derived && false) := by
  unfold Password.verify
  simp only [valid, missing, ↓reduceIte]
  rfl

def main : IO Unit := do
  -- 1. Password hashing & constant-time verification
  let .ok hashed ← Password.hash "correct horse battery staple"
    | throw (IO.userError "Password.hash failed")
  ensure (hashed.startsWith "pbkdf2-sha256-600000$") "hash format prefix"
  ensure (isOkEq (Password.verify (some hashed) "correct horse battery staple") true) "valid password verifies"
  ensure (isOkEq (Password.verify (some hashed) "wrong horse battery staple") false) "wrong password rejected"
  ensure (isOkEq (Password.verify none "correct horse battery staple") false) "missing hash fails closed"
  ensure (isOkEq (Password.verify (some "pbkdf2-sha256-600000$bad-salt$abcd") "correct horse battery staple") false)
    "malformed salt fails closed"
  ensure (isOkEq (Password.verify (some hashed) "short") false) "short password rejected"
  let shortHash ← Password.hash "short"
  ensure (isErrEq shortHash .invalidLength) "short password hash rejected"

  -- Legacy OpenSSL parity hash verification
  let legacyHash := "pbkdf2-sha256-600000$0123456789abcdef0123456789abcdef$411a6c56295b2dd411fd7f8f5497fec302ab094a7c58eaaad1723e726920bc35"
  ensure (isOkEq (Password.verify (some legacyHash) "alice-password-123") true) "legacy OpenSSL hash verifies"
  ensure (isOkEq (Password.verify (some legacyHash) "alice-password-124") false) "legacy OpenSSL hash rejects wrong pw"

  -- A valid record with the dummy salt must authenticate only when present.
  let policy : Password.Policy := { iterations := 101 }
  let password := "same-salt-password"
  let salt : ByteArray := ⟨Array.replicate 16 0⟩
  let .ok digest := Password.deriveHex salt password policy.iterations
    | throw (IO.userError "dummy-salt fixture derivation failed")
  let record := s!"pbkdf2-sha256-{policy.iterations}${HaclStar.Hex.encode salt}${digest}"
  let longest := record.replace "-101$" "-10000000$"
  ensure (Password.parseHash longest).isSome "maximum iteration field fits the record bound"
  let oversized := record.replace "-101$" "-000000101$"
  ensure (Password.parseHash oversized).isNone "oversized iteration field rejected before derivation"
  ensure (isOkEq (Password.verify (some record) password policy) true) "valid record using dummy salt"
  ensure (isOkEq (Password.verify (some record) password { policy with iterations := 102 }) true)
    "historical iteration count preserved"
  for missing in #[none, some (record ++ "x"), some ("invalid-" ++ record), some oversized] do
    ensure (isOkEq (Password.verify missing password policy) false) "dummy record cannot authenticate"
  for iterations in #[0, Password.maxVerifyIterations + 1] do
    let invalid := { policy with iterations }
    ensure (isErrEq (← Password.hash password invalid) .derivationFailed) "invalid hashing cost"
    for stored in #[none, some oversized, some record] do
      ensure (isErrEq (Password.verify stored password invalid) .derivationFailed)
        "invalid verification cost rejected regardless of record"

  -- 2. Standard RFC 4648 Base64
  ensure (Base64.encode "".toUTF8 == "") "base64 empty"
  ensure (Base64.encode "f".toUTF8 == "Zg==") "base64 f"
  ensure (Base64.encode "fo".toUTF8 == "Zm8=") "base64 fo"
  ensure (Base64.encode "foo".toUTF8 == "Zm9v") "base64 foo"
  ensure (Base64.encode "foobar".toUTF8 == "Zm9vYmFy") "base64 foobar"
  ensure (isOkEq (Base64.decode "Zm9vYmFy") "foobar".toUTF8) "base64 decode foobar"
  ensure (isOkEq (Base64.decode "Zg==") "f".toUTF8) "base64 decode padded 2"
  ensure (isOkEq (Base64.decode "Zm8=") "fo".toUTF8) "base64 decode padded 1"
  ensure (isErrEq (Base64.decode "Zh==") .malformedToken) "base64 rejects non-zero trailing bits"
  ensure (isErrEq (Base64.decode "abc" 0) .malformedToken) "base64 checks length before size"
  ensure (isErrEq (Base64.decode "Zm8=" 1) .tooLarge) "base64 enforces decoded limit"
  ensure (isErrEq (Base64.decode "Zm9vYmFy" 3) .tooLarge) "base64 enforces encoded limit"
  ensure (isErrEq (Base64.decode "-_8=") .malformedToken) "base64 rejects URL alphabet"

  -- 3. HTTP Basic Auth (including passwords containing colons)
  let basicHdr := "Basic " ++ Base64.encode "alice@example.test:sec:ret:key".toUTF8
  ensure (BasicAuth.parse basicHdr == some ("alice@example.test", "sec:ret:key")) "BasicAuth parses colon-containing secret"
  ensure (BasicAuth.parse ("basic " ++ Base64.encode "u:p".toUTF8) == some ("u", "p")) "BasicAuth case-insensitive scheme"
  ensure (BasicAuth.parse "Bearer abc" == none) "BasicAuth rejects Bearer"
  ensure (BasicAuth.parse ("Basic " ++ Base64.encode "nocolon".toUTF8) == none) "BasicAuth rejects missing colon"
  ensure (BasicAuth.parse "\tBasic dTpw  " 3 == some ("u", "p")) "BasicAuth trims outer whitespace"
  ensure (BasicAuth.parse "Basic  dTpw" == none) "BasicAuth requires a single separator"
  ensure (BasicAuth.parse "Basic dTpw" 2 == none) "BasicAuth byte limit includes the colon"

  -- 4. Cookie parsing & formatting
  let sc := Cookie.formatSetCookie "sessionid" "tok123" { maxAge := some 3600, httpOnly := true, secure := true }
  ensure (sc == "sessionid=tok123; Path=/; Max-Age=3600; SameSite=Lax; HttpOnly; Secure") "Set-Cookie mismatch"
  let scLocal := Cookie.formatSetCookie "app_oauth" "tx1" { path := "/auth/google", maxAge := some 600, secure := false }
  ensure (scLocal == "app_oauth=tx1; Path=/auth/google; Max-Age=600; SameSite=Lax; HttpOnly") "Set-Cookie local mismatch"
  ensure (Cookie.parseHeader "a=1; sessionid=abc=def; b=2" "sessionid" == some "abc=def") "Cookie.parseHeader preserves '=' in value"
  ensure (Cookie.parseHeader "a=1; b=2" "sessionid" == none) "Cookie.parseHeader missing"
  ensure (Cookie.parseHeader "a =1; a=\"2\"; a=3" "a" == some "\"2\"") "Cookie.parseHeader first literal match"

  -- 5. CSRF token validation
  ensure (Csrf.validateToken "tok" (some "tok")) "Csrf.validateToken accepts exact match"
  ensure (!Csrf.validateToken "" (some "")) "Csrf.validateToken rejects empty expected"
  ensure (!Csrf.validateToken "tok" (some "tol")) "Csrf.validateToken rejects mismatch"
  ensure (!Csrf.validateToken "tok" none) "Csrf.validateToken rejects none"
  let hex32 := "0123456789abcdef0123456789abcdef"
  ensure (Csrf.validateHexToken hex32 hex32 32) "Csrf.validateHexToken valid"
  ensure (Csrf.validateHexToken "aB3" "aB3" 3) "CSRF width counts hex digits"
  ensure (!Csrf.validateHexToken "ab" "AB" 2) "CSRF compares exact hex text"
  ensure (!Csrf.validateHexToken "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz" "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz" 32)
    "Csrf.validateHexToken rejects non-hex"

  IO.println "LeanAuth Password & WebAuth tests passed!"
