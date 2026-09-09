import AuthLean.Core
import HaclStar.Signature
import TLS13.X509.RSA

namespace AuthLean

structure VerificationKey where
  private mk ::
  keyId : String
  algorithm : Algorithm
  private material : TLS13.X509.PublicKey

private def bytesField (document : Lean.Json) (key : String) (maximum : Nat) : Except Error ByteArray := do
  let encoded ← stringField document key
  Base64Url.decode encoded maximum |>.mapError (fun _ => Error.invalidKey)

private def parseKey (document : Lean.Json) : Except Error VerificationKey := do
  let keyId ← stringField document "kid"
  if keyId.isEmpty || keyId.utf8ByteSize > 128 then throw .invalidKey
  if (← optionalString document "use").any (· != "sig") then throw .invalidKey
  if let .ok operations := document.getObjVal? "key_ops" then
    let operations ← operations.getArr? |>.mapError (fun _ => Error.invalidKey)
    if operations.size != 1 || (operations[0]?.bind (fun op => op.getStr?.toOption)) != some "verify" then
      throw .invalidKey
  for privateField in #["d", "p", "q", "dp", "dq", "qi", "oth", "k"] do
    if (document.getObjVal? privateField).isOk then throw .invalidKey
  let kind ← stringField document "kty"
  let alg? ← optionalString document "alg"
  let (algorithm, material) ← match kind with
    | "RSA" => do
        if alg?.any (· != "RS256") then throw .invalidKey
        let n ← bytesField document "n" 512
        let e ← bytesField document "e" 4
        if n.isEmpty || e.isEmpty || n[0]! == 0 || e[0]! == 0 then throw .invalidKey
        let modulus := TLS13.X509.RSA.os2ip n
        let exponent := TLS13.X509.RSA.os2ip e
        if modulus.log2 + 1 < 2048 || modulus.log2 + 1 > 4096 || modulus % 2 != 1 ||
            exponent < 3 || exponent % 2 != 1 then throw .invalidKey
        pure (.rs256, .rsa { modulus, exponent })
    | "EC" => do
        if alg?.any (· != "ES256") || (← stringField document "crv") != "P-256" then throw .invalidKey
        let x ← bytesField document "x" 32
        let y ← bytesField document "y" 32
        if x.size != 32 || y.size != 32 then throw .invalidKey
        pure (.es256, .p256 (⟨#[4]⟩ ++ x ++ y))
    | "OKP" => do
        if (← stringField document "crv") != "Ed25519" then throw .invalidKey
        let algorithm ← Algorithm.parse (alg?.getD "Ed25519")
        if algorithm != .ed25519 && algorithm != .legacyEdDsa then throw .invalidKey
        let key ← bytesField document "x" 32
        if key.size != 32 then throw .invalidKey
        pure (algorithm, .ed25519 key)
    | _ => throw .invalidKey
  return ⟨keyId, algorithm, material⟩

/-- Public-only JWK sets with explicit key IDs; ambiguity and unusable entries
fail closed instead of silently changing which key an identifier selects. -/
def parseJwks (text : String) : Except Error (Array VerificationKey) := do
  let document ← StrictJson.parse text 65536 |>.mapError (fun _ => Error.invalidKey)
  let keys ← (document.getObjVal? "keys" >>= Lean.Json.getArr?) |>.mapError (fun _ => Error.invalidKey)
  if keys.isEmpty || keys.size > 32 then throw .invalidKey
  let mut seen : Std.HashSet String := {}
  let mut output := #[]
  for raw in keys do
    let key ← parseKey raw |>.mapError (fun _ => Error.invalidKey)
    if seen.contains key.keyId then throw .invalidKey
    seen := seen.insert key.keyId
    output := output.push key
  return output

structure Policy where
  issuer : String
  audience : String
  algorithms : Array Algorithm := #[.rs256, .es256, .ed25519]
  /-- Explicit token purpose prevents access-token/ID-token substitution. -/
  tokenType : String := "at+jwt"
  clockSkewSeconds : Nat := 30
  maximumLifetimeSeconds : Nat := 86400

def Policy.validate (policy : Policy) : Except Error Unit := do
  if policy.issuer.isEmpty || policy.issuer.utf8ByteSize > 2048 ||
      policy.audience.isEmpty || policy.audience.utf8ByteSize > 2048 ||
      policy.tokenType.isEmpty || policy.tokenType.utf8ByteSize > 128 ||
      policy.algorithms.isEmpty || policy.clockSkewSeconds > 300 ||
      policy.maximumLifetimeSeconds == 0 || policy.maximumLifetimeSeconds > 604800 then
    throw .invalidClaims

/-- Authenticated identity retains issuer+subject. An application must explicitly
map this identity to its own principal ID; no implicit hashing/coercion occurs. -/
structure Identity where
  issuer : String
  subject : String
  audience : Array String
  issuedAt : Nat
  expiresAt : Nat
  claims : Lean.Json

private def date (claims : Lean.Json) (name : String) : Except Error Nat := do
  let value ← (claims.getObjVal? name >>= Lean.Json.getNat?) |>.mapError (fun _ => Error.invalidClaims)
  if value > 253402300799 then throw .invalidClaims
  return value

private def validateClaims (policy : Policy) (now : Nat) (claims : Lean.Json) : Except Error Identity := do
  let issuer ← stringField claims "iss"
  unless issuer == policy.issuer do throw .issuerMismatch
  let subject ← stringField claims "sub"
  if subject.isEmpty || subject.utf8ByteSize > 1024 then throw .invalidClaims
  let aud ← claims.getObjVal? "aud" |>.mapError (fun _ => Error.invalidClaims)
  let audience ← match aud with
    | .str value => pure #[value]
    | .arr values => values.mapM (fun val => val.getStr? |>.mapError (fun _ => Error.invalidClaims))
    | _ => throw .invalidClaims
  if audience.isEmpty || audience.size > 32 || audience.any String.isEmpty then throw .invalidClaims
  unless audience.contains policy.audience do throw .audienceMismatch
  let issuedAt ← date claims "iat"
  let expiresAt ← date claims "exp"
  if expiresAt ≤ issuedAt || expiresAt - issuedAt > policy.maximumLifetimeSeconds then throw .invalidClaims
  if now ≥ expiresAt + policy.clockSkewSeconds then throw .expired
  if issuedAt > now + policy.clockSkewSeconds then throw .notYetValid
  if (claims.getObjVal? "nbf").isOk then
    let notBefore ← date claims "nbf"
    if notBefore ≥ expiresAt then throw .invalidClaims
    if notBefore > now + policy.clockSkewSeconds then throw .notYetValid
  return { issuer, subject, audience, issuedAt, expiresAt, claims }

private def verifySignature (key : VerificationKey) (token : Token) : Bool :=
  if key.algorithm != token.header.algorithm then false else
  match key.algorithm, key.material with
  | .rs256, .rsa publicKey => TLS13.X509.RSA.verify publicKey .pkcs1v15Sha256 token.signingInput token.signature
  | .es256, .p256 point =>
      token.signature.size == 64 && HaclStar.Signature.ecdsaP256Sha256 point token.signingInput
        (token.signature.extract 0 32) (token.signature.extract 32 64)
  | .ed25519, .ed25519 publicKey | .legacyEdDsa, .ed25519 publicKey =>
      token.signature.size == 64 && HaclStar.Signature.ed25519 publicKey token.signingInput token.signature
  | _, _ => false

private def verifyParsed (policy : Policy) (keys : Array VerificationKey) (now : Nat) (token : Token) : Except Error Identity := do
  policy.validate
  if now > 253402300799 then throw .invalidClaims
  unless policy.algorithms.contains token.header.algorithm do throw .unsupportedAlgorithm
  unless token.header.tokenType == some policy.tokenType do throw .invalidHeader
  let candidates := keys.filter (fun key => key.keyId == token.header.keyId)
  if candidates.size != 1 then throw .invalidKey
  let some key := candidates[0]? | throw .invalidKey
  unless verifySignature key token do throw .invalidSignature
  validateClaims policy now token.claims

def verify (policy : Policy) (keys : Array VerificationKey) (now : Nat) (token : String) : Except Error Identity := do
  verifyParsed policy keys now (← parseToken token)

/-- Require one unambiguous bearer credential. Error rendering never includes it. -/
def bearer (headers : Array (String × String)) : Except Error String := do
  let entries := headers.filter (fun entry => entry.1.toLower == "authorization")
  if entries.size != 1 then throw .unauthorized
  let value := entries[0]!.2
  let [scheme, credential] := value.splitOn " " | throw .unauthorized
  if scheme.toLower != "bearer" || credential.isEmpty || credential.utf8ByteSize > 32768 then throw .unauthorized
  return credential

end AuthLean
