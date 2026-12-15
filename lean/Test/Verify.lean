import Test.Fixtures

open LeanAuth Test.Fixtures Lean

private def rejected (result : Except Error α) (expected : Error) : Bool :=
  match result with | .error error => error == expected | .ok _ => false

private def singleJwks (key : Lean.Json) : String :=
  (json [("keys", .arr #[key])]).compress

private def checkInvalidKey (description : String) (key : Lean.Json) (algorithm : Algorithm)
    (material : TLS13.X509.PublicKey) (input signature : ByteArray) : IO Unit := do
  check (rejected (parseJwks (singleJwks key)) .invalidKey) (description ++ " rejected at admission")
  check (rejected (parseJwksFiltered (singleJwks key)) .invalidKey) (description ++ " filtered out")
  -- Require a key error specifically. A signature mismatch alone would pass a weaker test.
  check (rejected (verifyJwsSignature algorithm material input signature) .invalidKey)
    (description ++ " rejected before signature verification")

private def checkEdKeys : IO Unit := do
  -- RFC 8032 §7.1, TEST SHA(abc). This valid key has its x sign bit set.
  let key := HaclStar.Hex.decode! "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf"
  let message := HaclStar.sha512 "abc".toUTF8
  let signature := HaclStar.Hex.decode! ("dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b589" ++
    "09351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704")
  check (parseJwks (singleJwks (replace jwk "x" (.str (Base64Url.encode key))))).isOk "Ed25519 sign bit"
  check (verifyJwsSignature .ed25519 (.ed25519 key) message signature).isOk "RFC 8032 signature"
  check (rejected (verifyJwsSignature .ed25519 (.ed25519 key) (message.push 0) signature) .invalidSignature)
    "Ed25519 message binding"
  let zero : ByteArray := ⟨Array.replicate 32 0⟩
  let prime := HaclStar.Hex.decode! "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"
  -- Cover all eight torsion points and both forbidden signs for x = 0.
  for (description, y) in #[
      ("Ed25519 identity", zero.set! 0 1),
      ("Ed25519 order 2", prime.set! 0 0xec),
      ("Ed25519 order 4", zero),
      ("Ed25519 order 8", HaclStar.Hex.decode! "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05"),
      ("Ed25519 order 8", HaclStar.Hex.decode! "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a"),
      ("Ed25519 y = p", prime),
      ("Ed25519 y = p + 3", prime.set! 0 0xf0),
      ("Ed25519 nonsquare x²", zero.set! 0 2)] do
    for encoded in #[y, y.set! 31 (y[31]! ||| 0x80)] do
      let invalid := replace jwk "x" (.str (Base64Url.encode encoded))
      checkInvalidKey description invalid .ed25519 (.ed25519 encoded) message signature
      checkInvalidKey description (replace invalid "alg" (.str "EdDSA"))
        .legacyEdDsa (.ed25519 encoded) message signature

private def p256Jwk (x y : ByteArray) : Lean.Json :=
  json [("kty", .str "EC"), ("crv", .str "P-256"), ("alg", .str "ES256"),
    ("kid", .str "ec"), ("x", .str (Base64Url.encode x)), ("y", .str (Base64Url.encode y))]

private def rsaJwk (modulus : ByteArray) : Lean.Json :=
  json [("kty", .str "RSA"), ("alg", .str "RS256"), ("kid", .str "rsa"),
    ("n", .str (Base64Url.encode modulus)), ("e", .str "AQAB")]

private def checkRsaKeys : IO Unit := do
  for (bits, bytes, credential) in #[(2048, rsaModulus, rsaCredential),
      (4097, rsa4097Modulus, rsa4097Credential), (8192, rsa8192Modulus, rsa8192Credential)] do
    let modulus := TLS13.X509.RSA.os2ip bytes
    check (modulus.log2 + 1 == bits) s!"{bits}-bit RSA fixture modulus"
    let .ok keys := parseJwks (singleJwks (rsaJwk bytes)) | throw (IO.userError s!"{bits}-bit RSA JWKS")
    let .ok token := parseToken credential | throw (IO.userError s!"{bits}-bit RS256 fixture parsing")
    check (token.signature.size == (bits + 7) / 8) s!"{bits}-bit RS256 signature width"
    check (verify policy keys 1000 credential).isOk s!"{bits}-bit OpenSSL RS256 JWT"
    -- Keep the altered signature full-width and below n so it reaches exponentiation.
    let last := token.signature.size - 1
    let bad := token.signature.set! last (token.signature[last]! ^^^ 1)
    check (TLS13.X509.RSA.os2ip bad < modulus) s!"{bits}-bit tampered signature in range"
    let forged := String.fromUTF8! token.signingInput ++ "." ++ Base64Url.encode bad
    check (rejected (verify policy keys 1000 forged) .invalidSignature) s!"{bits}-bit RS256 tamper"
    let material := TLS13.X509.PublicKey.rsa { modulus, exponent := 65537 }
    check (rejected (verifyJwsSignature .rs256 material token.signingInput (token.signature.extract 0 last))
      .invalidSignature) s!"{bits}-bit RSA rejects wrong signature width"
  -- Both moduli occupy 256 bytes. Only the original reaches the 2048-bit minimum.
  let shortKey := rsaJwk (rsaModulus.set! 0 0x7f)
  check (rejected (parseJwks (singleJwks shortKey)) .invalidKey) "2047-bit RSA modulus rejected"
  let oversized := (ByteArray.mk #[1]) ++ rsa8192Modulus
  let material := TLS13.X509.PublicKey.rsa { modulus := TLS13.X509.RSA.os2ip oversized, exponent := 65537 }
  let .ok rsa := parseToken rsa8192Credential | throw (IO.userError "RS256 fixture parsing")
  checkInvalidKey "8193-bit RSA" (rsaJwk oversized) .rs256 material rsa.signingInput rsa.signature
  check (!(parseJwks (singleJwks (rsaJwk ⟨#[1]⟩))).isOk) "small RSA modulus rejected"
  check (!(parseJwks (singleJwks (replace (rsaJwk rsaModulus) "e" (.str "Ag")))).isOk) "invalid RSA exponent rejected"

def main : IO Unit := do
  checkEdKeys
  checkRsaKeys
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
  let ecKey := p256Jwk (point.extract 1 33) (point.extract 33 65)
  let .ok ecKeys := parseJwks (singleJwks ecKey) | throw (IO.userError "EC JWKS")
  let input := Base64Url.encode "{\"alg\":\"ES256\",\"kid\":\"ec\",\"typ\":\"at+jwt\"}".toUTF8 ++ "." ++ Base64Url.encode claims.compress.toUTF8
  let some signature := HaclStar.Signature.ecdsaP256Sha256Sign scalar input.toUTF8 nonce | throw (IO.userError "EC signature")
  check ((verify policy ecKeys 1000 (input ++ "." ++ Base64Url.encode signature)).isOk) "actual ES256 JWT"
  check (!(verify policy ecKeys 1000 (input ++ "." ++ Base64Url.encode (signature.set! 0 (signature[0]! ^^^ 1)))).isOk) "ES256 tamper"
  let zero : ByteArray := ⟨Array.replicate 32 0⟩
  let .ok p := TLS13.X509.RSA.i2osp (HaclStar.ECDSA.Curve.prime .p256) 32
    | throw (IO.userError "P-256 field prime")
  -- Both invalid coordinates below would describe valid points if reduced modulo p.
  let rootB := HaclStar.Hex.decode! "66485c780e2f83d72433bd5d84a06bb6541c2af31dae871728bf856a174f93f4"
  let xForYOne := HaclStar.Hex.decode! "8d0177ebab9c6e9e10db6dd095dbac0d6375e8a97b70f611875d877f0069d2c7"
  check (parseJwks (singleJwks (p256Jwk zero rootB))).isOk "P-256 valid zero x"
  check (parseJwks (singleJwks (p256Jwk xForYOne (zero.set! 31 1)))).isOk "P-256 valid y = 1"
  let .ok pPlusOne := TLS13.X509.RSA.i2osp (HaclStar.ECDSA.Curve.prime .p256 + 1) 32
    | throw (IO.userError "P-256 field prime plus one")
  for (description, x, y) in #[("P-256 off curve", zero, zero),
      ("P-256 x out of range", p, rootB), ("P-256 y out of range", xForYOne, pPlusOne)] do
    checkInvalidKey description (p256Jwk x y) .es256 (.p256 (⟨#[4]⟩ ++ x ++ y)) input.toUTF8 signature
  check (rejected (verifyJwsSignature .es256 (.p256 ⟨#[0]⟩) input.toUTF8 signature) .invalidKey)
    "P-256 point at infinity"
  IO.println "LeanAuth signature and policy tests passed"
