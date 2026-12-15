import Test.Fixtures

open LeanAuth Test.Fixtures Lean

private def rejected (result : Except Error α) (expected : Error) : Bool :=
  match result with | .error error => error == expected | .ok _ => false

def main : IO Unit := do
  let .ok keys := parseJwks jwks | throw (IO.userError "valid JWKS")
  let credential := sign
  let .ok identity := verify policy keys 1000 credential | throw (IO.userError "valid Ed25519 JWT")
  check (identity.issuer == policy.issuer && identity.subject == "external-user") "issuer+subject identity"
  check ((verify policy keys 1999 credential).isOk) "expiry preceding boundary"
  check (rejected (verify policy keys 2000 credential) .expired) "expiry exact boundary"
  check (rejected (verify policy keys 999 credential) .notYetValid) "issued-at future"
  check ((verify { policy with clockSkewSeconds := 1 } keys 999 credential).isOk) "clock skew allowed"
  check (rejected (verify policy keys 253402300800 credential) .invalidClaims) "clock bounds"
  for (field, value, error) in #[("iss", Lean.Json.str "attacker", Error.issuerMismatch),
      ("aud", .str "other", .audienceMismatch), ("sub", .str "", .invalidClaims),
      ("iat", toJson (3000 : Nat), .invalidClaims), ("exp", toJson (1000 : Nat), .invalidClaims),
      ("nbf", toJson (1500 : Nat), .notYetValid), ("nbf", toJson (2000 : Nat), .invalidClaims)] do
    check (rejected (verify policy keys 1000 (sign (replace claims field value))) error) ("claim validation " ++ field)
  check ((verify policy keys 1000 (sign (replace claims "aud" (.arr #[.str "other", .str "orders"])))).isOk) "audience array"
  check (rejected (verify policy keys 1000 (sign claims "key" "Ed25519" "JWT")) .invalidHeader) "purpose binding"
  check (rejected (verify { policy with algorithms := #[.rs256] } keys 1000 credential) .unsupportedAlgorithm) "explicit algorithm allowlist"
  let parts := credential.splitOn "."
  let tampered := parts[0]! ++ "." ++ Base64Url.encode (replace claims "sub" (.str "admin")).compress.toUTF8 ++ "." ++ parts[2]!
  check (rejected (verify policy keys 1000 tampered) .invalidSignature) "signature tamper"
  check (rejected (verify policy keys 1000 (sign claims "key" "EdDSA")) .unsupportedAlgorithm) "legacy opt-in"
  let .ok legacyKeys := parseJwks (json [("keys", .arr #[jwk "key" "EdDSA"])]).compress
    | throw (IO.userError "legacy key")
  check ((verify { policy with algorithms := #[.legacyEdDsa] } legacyKeys 1000 (sign claims "key" "EdDSA")).isOk) "explicit legacy compatibility"
  check (rejected (verify { policy with algorithms := #[.legacyEdDsa] } keys 1000 (sign claims "key" "EdDSA")) .invalidSignature) "key algorithm binding"
  for key in #[replace jwk "use" (.str "enc"), replace jwk "key_ops" (.arr #[.str "sign"]),
      replace jwk "d" (.str "private"), replace jwk "alg" (.str "RS256"), replace jwk "x" (.str "AQ")] do
    check (!(parseJwks (json [("keys", .arr #[key])]).compress).isOk) "invalid JWK rejected"
  check (!(parseJwks (json [("keys", .arr #[jwk, jwk])]).compress).isOk) "duplicate key ID rejected"
  for extra in ["\"crit\":[\"x\"]", "\"b64\":false", "\"jku\":\"https://attacker\"", "\"alg\":\"Ed25519\""] do
    let header := "{\"alg\":\"Ed25519\",\"kid\":\"key\",\"typ\":\"at+jwt\"," ++ extra ++ "}"
    check (!(parseToken (Base64Url.encode header.toUTF8 ++ "." ++ parts[1]! ++ "." ++ parts[2]!)).isOk) "unsupported/duplicate protected header"
  for headers in #[#[], #[("authorization", "Bearer " ++ credential), ("Authorization", "Bearer other")],
      #[("authorization", "Bearer  " ++ credential)], #[("authorization", "Basic secret")]] do
    check (!(bearer headers).isOk) "ambiguous authorization rejected"
  check ((bearer #[("AUTHORIZATION", "bearer " ++ credential)]).isOk) "case insensitive bearer"
  let scalar := HaclStar.Hex.decode! "0000000000000000000000000000000000000000000000000000000000000001"
  let nonce := HaclStar.Hex.decode! "0000000000000000000000000000000000000000000000000000000000000002"
  let some point := HaclStar.P256.publicKey scalar | throw (IO.userError "P256 point")
  let ecKey := json [("kty", .str "EC"), ("crv", .str "P-256"), ("alg", .str "ES256"),
    ("kid", .str "ec"), ("x", .str (Base64Url.encode (point.extract 1 33))),
    ("y", .str (Base64Url.encode (point.extract 33 65)))]
  let .ok ecKeys := parseJwks (json [("keys", .arr #[ecKey])]).compress | throw (IO.userError "EC JWKS")
  let input := Base64Url.encode "{\"alg\":\"ES256\",\"kid\":\"ec\",\"typ\":\"at+jwt\"}".toUTF8 ++ "." ++ Base64Url.encode claims.compress.toUTF8
  let some signature := HaclStar.Signature.ecdsaP256Sha256Sign scalar input.toUTF8 nonce | throw (IO.userError "EC signature")
  check ((verify policy ecKeys 1000 (input ++ "." ++ Base64Url.encode signature)).isOk) "actual ES256 JWT"
  check (!(verify policy ecKeys 1000 (input ++ "." ++ Base64Url.encode (signature.set! 0 (signature[0]! ^^^ 1)))).isOk) "ES256 tamper"
  let rsaKey := json [("kty", .str "RSA"), ("alg", .str "RS256"), ("kid", .str "rsa"),
    ("n", .str (Base64Url.encode rsaModulus)), ("e", .str "AQAB")]
  let .ok rsaKeys := parseJwks (json [("keys", .arr #[rsaKey])]).compress | throw (IO.userError "RSA JWKS")
  check ((verify policy rsaKeys 1000 rsaCredential).isOk) "independent OpenSSL RS256 fixture"
  let .ok rsa := parseToken rsaCredential | throw (IO.userError "RS256 fixture parsing")
  let badSignature := rsa.signature.set! 0 (rsa.signature[0]! ^^^ 1)
  let forged := String.fromUTF8! rsa.signingInput ++ "." ++ Base64Url.encode badSignature
  check (rejected (verify policy rsaKeys 1000 forged) .invalidSignature) "RS256 tamper"
  -- Both moduli occupy 256 bytes. Only the original reaches the 2048-bit minimum.
  let shortKey := replace rsaKey "n" (.str (Base64Url.encode (rsaModulus.set! 0 0x7f)))
  check (rejected (parseJwks (json [("keys", .arr #[shortKey])]).compress) .invalidKey) "2047-bit RSA modulus rejected"
  check (!(parseJwks (json [("keys", .arr #[replace rsaKey "n" (.str "AQ")])]).compress).isOk) "small RSA modulus rejected"
  check (!(parseJwks (json [("keys", .arr #[replace rsaKey "e" (.str "Ag")])]).compress).isOk) "invalid RSA exponent rejected"
  IO.println "LeanAuth signature and policy tests passed"
