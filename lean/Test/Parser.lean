import LeanAuth.Core

open LeanAuth

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw (IO.userError detail)

private def rejected (result : Except Error α) (expected : Error) : Bool :=
  match result with | .error err => err == expected | .ok _ => false

private def checkJsonLimits : IO Unit := do
  let nested := fun (value : String) =>
    String.ofList (List.replicate 16 '[') ++ value ++ String.ofList (List.replicate 16 ']')
  let array := fun n => "[" ++ ",".intercalate (List.replicate n "0") ++ "]"
  let object := fun n =>
    "{" ++ ",".intercalate ((List.range n).map fun i => s!"\"{i}\":0") ++ "}"
  for (valid, oversized) in #[(nested "[]", nested "[0]"), (nested "{}", nested "{\"x\":0}"),
      (array 1024, array 1025), (object 128, object 129), ("1e1000", "1e1001")] do
    check (StrictJson.parse valid).isOk "JSON at limit rejected"
    check (rejected (StrictJson.parse oversized) .tooLarge) "JSON limit not enforced"
  check (rejected (StrictJson.parse (nested "[1e+]")) .tooLarge) "depth checked before child syntax"
  let digits := String.ofList (List.replicate 64 '1')
  check (StrictJson.parse digits).isOk "64-digit number rejected"
  check (rejected (StrictJson.parse (digits ++ "1")) .malformedToken) "JSON number length"
  check (rejected (StrictJson.parse ("1e" ++ digits)) .malformedToken) "overlong exponent syntax"
  check (StrictJson.parse "\"λ\"" 4).isOk "UTF-8 JSON at byte limit rejected"
  check (rejected (StrictJson.parse "\"λ\"" 3) .tooLarge) "JSON byte limit"

def main : IO Unit := do
  for text in #["", "f", "fo", "foo", "foob", "fooba", "foobar", "λ"] do
    check ((Base64Url.decode (Base64Url.encode text.toUTF8)).toOption == some text.toUTF8) "base64url round trip"
  for invalid in #["A", "Zh", "Zm9", "Zg==", "Z+", "Z/"] do
    check (rejected (Base64Url.decode invalid) .malformedToken) "noncanonical base64url accepted"
  check ((Base64Url.decode "-_8" 2).toOption == some ⟨#[251, 255]⟩) "base64url at limit"
  check (rejected (Base64Url.decode "-_8" 1) .tooLarge) "unpadded base64url limit"
  check (rejected (Base64Url.decode "Zg==" 1) .tooLarge) "base64url checks size before padding"
  checkJsonLimits
  for invalid in #["{\"x\":1,\"x\":2}", "{\"x\":1,\"\\u0078\":2}",
      "{\"outer\":{\"x\":1,\"x\":2}}", "{\"😀\":1,\"\\ud83d\\ude00\":2}",
      "\"\\ud800\"", "[1,]", "{\"x\":1} trailing"] do
    check (rejected (StrictJson.parse invalid) .malformedToken) "expected malformed JSON"
  check ((StrictJson.parse "{\"x\":[1,true,null,\"\\\"\"],\"y\":{}}").isOk) "valid bounded JSON rejected"
  check ((StrictJson.parse "\"\\ud83d\\ude00\"").toOption == some (.str "😀")) "JSON surrogate pair"
  for (text, expected) in #[("1e+3", Lean.Json.num 1000), ("1E+0", .num 1), ("1e-3", .num ⟨1, 3⟩)] do
    check ((StrictJson.parse text).toOption == some expected) "incorrect JSON exponent decoding"
  for invalid in #["1e+", "1E-", "1e+-3", "1e+1_0", "1e-1_001", "1e1001_0", "1e+٣"] do
    let .error .malformedToken := StrictJson.parse invalid
      | throw (IO.userError "expected malformed JSON exponent")
  for oversized in #["1e+1001", "1E-1001", "1e999999999"] do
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
