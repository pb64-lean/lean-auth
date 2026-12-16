import LeanAuth.Core

open LeanAuth

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw (IO.userError detail)

def main : IO Unit := do
  for text in #["", "f", "fo", "foo", "foob", "fooba", "foobar", "λ"] do
    check ((Base64Url.decode (Base64Url.encode text.toUTF8)).toOption == some text.toUTF8) "base64url round trip"
  for invalid in #["A", "Zh", "Zm9", "Zg==", "Z+", "Z/"] do
    check (!(Base64Url.decode invalid).isOk) "noncanonical base64url accepted"
  for invalid in #["{\"x\":1,\"x\":2}", "{\"x\":1,\"\\u0078\":2}",
      "{\"outer\":{\"x\":1,\"x\":2}}", "[1,]", "1e999999999", "{\"x\":1} trailing"] do
    check (!(StrictJson.parse invalid).isOk) "ambiguous or unbounded JSON accepted"
  check ((StrictJson.parse "{\"x\":[1,true,null,\"\\\"\"],\"y\":{}}").isOk) "valid bounded JSON rejected"
  for (text, expected) in #[("1e+3", Lean.Json.num 1000), ("1E+0", .num 1), ("1e-3", .num ⟨1, 3⟩)] do
    check ((StrictJson.parse text).toOption == some expected) "incorrect JSON exponent decoding"
  for invalid in #["1e+", "1E-", "1e+-3", "1e+1_0", "1e-1_001", "1e+٣"] do
    let .error .malformedToken := StrictJson.parse invalid
      | throw (IO.userError "expected malformed JSON exponent")
  for oversized in #["1e+1001", "1E-1001"] do
    let .error .tooLarge := StrictJson.parse oversized
      | throw (IO.userError "expected JSON exponent limit")
  let headerPart := Base64Url.encode "{\"alg\":\"Ed25519\",\"kid\":\"key\",\"typ\":\"JWT\"}".toUTF8
  let payload := Base64Url.encode "{\"iss\":\"issuer\",\"sub\":\"subject\",\"exp\":100}".toUTF8
  let token := headerPart ++ "." ++ payload ++ "." ++ Base64Url.encode ⟨#[1]⟩
  let .ok parsed := parseToken token | throw (IO.userError "valid JWS parse")
  check (parsed.signingInput == (headerPart ++ "." ++ payload).toUTF8) "original signing input retained"
  for header in #["{\"kid\":\"key\"}", "{\"alg\":1,\"kid\":\"key\"}",
      "{\"alg\":\"Ed25519\"}", "{\"alg\":\"Ed25519\",\"kid\":false}",
      "{\"alg\":\"Ed25519\",\"kid\":\"key\",\"typ\":null}"] do
    let .error .invalidHeader := parseToken (Base64Url.encode header.toUTF8 ++ "." ++ payload ++ ".AQ")
      | throw (IO.userError "expected protected-header field error")
  let badHeader := Base64Url.encode "{\"alg\":\"none\",\"kid\":\"key\"}".toUTF8
  let .error .unsupportedAlgorithm := parseToken (badHeader ++ "." ++ payload ++ ".AQ")
    | throw (IO.userError "expected unsupported algorithm")
  let .error .invalidClaims := parseToken (headerPart ++ "." ++ Base64Url.encode "[]".toUTF8 ++ ".AQ")
    | throw (IO.userError "expected claims object error")
  IO.println "LeanAuth strict parser tests passed"
