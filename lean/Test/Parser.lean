import AuthLean.Core

open AuthLean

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
  let headerPart := Base64Url.encode "{\"alg\":\"Ed25519\",\"kid\":\"key\",\"typ\":\"JWT\"}".toUTF8
  let payload := Base64Url.encode "{\"iss\":\"issuer\",\"sub\":\"subject\",\"exp\":100}".toUTF8
  let token := headerPart ++ "." ++ payload ++ "." ++ Base64Url.encode ⟨#[1]⟩
  let .ok parsed := parseToken token | throw (IO.userError "valid JWS parse")
  check (parsed.signingInput == (headerPart ++ "." ++ payload).toUTF8) "original signing input retained"
  let badHeader := Base64Url.encode "{\"alg\":\"none\",\"kid\":\"key\"}".toUTF8
  check (!(parseToken (badHeader ++ "." ++ payload ++ ".AQ")).isOk) "none accepted"
  IO.println "AuthLean strict parser tests passed"
