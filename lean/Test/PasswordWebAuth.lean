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

  -- 2. Standard RFC 4648 Base64
  ensure (Base64.encode "".toUTF8 == "") "base64 empty"
  ensure (Base64.encode "f".toUTF8 == "Zg==") "base64 f"
  ensure (Base64.encode "fo".toUTF8 == "Zm8=") "base64 fo"
  ensure (Base64.encode "foo".toUTF8 == "Zm9v") "base64 foo"
  ensure (Base64.encode "foobar".toUTF8 == "Zm9vYmFy") "base64 foobar"
  ensure (isOkEq (Base64.decode "Zm9vYmFy") "foobar".toUTF8) "base64 decode foobar"
  ensure (isOkEq (Base64.decode "Zg==") "f".toUTF8) "base64 decode padded 2"
  ensure (isOkEq (Base64.decode "Zm8=") "fo".toUTF8) "base64 decode padded 1"
  ensure ((Base64.decode "Zh==").isOk == false) "base64 rejects non-zero trailing bits"
  ensure ((Base64.decode "abc").isOk == false) "base64 rejects unpadded length"

  -- 3. HTTP Basic Auth (including passwords containing colons)
  let basicHdr := "Basic " ++ Base64.encode "alice@example.test:sec:ret:key".toUTF8
  ensure (BasicAuth.parse basicHdr == some ("alice@example.test", "sec:ret:key")) "BasicAuth parses colon-containing secret"
  ensure (BasicAuth.parse ("basic " ++ Base64.encode "u:p".toUTF8) == some ("u", "p")) "BasicAuth case-insensitive scheme"
  ensure (BasicAuth.parse "Bearer abc" == none) "BasicAuth rejects Bearer"
  ensure (BasicAuth.parse ("Basic " ++ Base64.encode "nocolon".toUTF8) == none) "BasicAuth rejects missing colon"

  -- 4. Cookie parsing & formatting
  let sc := Cookie.formatSetCookie "sessionid" "tok123" { maxAge := some 3600, httpOnly := true, secure := true }
  ensure (sc == "sessionid=tok123; Path=/; Max-Age=3600; SameSite=Lax; HttpOnly; Secure") s!"Set-Cookie mismatch: {sc}"
  let scLocal := Cookie.formatSetCookie "lip_oauth" "tx1" { path := "/auth/google", maxAge := some 600, secure := false }
  ensure (scLocal == "lip_oauth=tx1; Path=/auth/google; Max-Age=600; SameSite=Lax; HttpOnly") s!"Set-Cookie local mismatch: {scLocal}"
  ensure (Cookie.parseHeader "a=1; sessionid=abc=def; b=2" "sessionid" == some "abc=def") "Cookie.parseHeader preserves '=' in value"
  ensure (Cookie.parseHeader "a=1; b=2" "sessionid" == none) "Cookie.parseHeader missing"

  -- 5. CSRF token validation
  ensure (Csrf.validateToken "tok" (some "tok")) "Csrf.validateToken accepts exact match"
  ensure (!Csrf.validateToken "" (some "")) "Csrf.validateToken rejects empty expected"
  ensure (!Csrf.validateToken "tok" (some "tol")) "Csrf.validateToken rejects mismatch"
  ensure (!Csrf.validateToken "tok" none) "Csrf.validateToken rejects none"
  let hex32 := "0123456789abcdef0123456789abcdef"
  ensure (Csrf.validateHexToken hex32 hex32 32) "Csrf.validateHexToken valid"
  ensure (!Csrf.validateHexToken "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz" "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz" 32)
    "Csrf.validateHexToken rejects non-hex"

  IO.println "LeanAuth Password & WebAuth tests passed!"
