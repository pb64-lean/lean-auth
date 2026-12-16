import LeanAuth.Core
import HaclStar.ECDSA
import HaclStar.Signature
import TLS13.X509.RSA

namespace LeanAuth

private theorem bind_success {α β : Type} {computation : Except Error α}
    {next : α → Except Error β} {result : β} :
    (computation >>= next) = .ok result ↔
      ∃ value, computation = .ok value ∧ next value = .ok result := by
  cases computation <;> simp [bind, Except.bind]

private def require (condition : Bool) (error : Error) : Except Error Unit :=
  if condition then .ok () else .error error

private theorem require_success {condition : Bool} {error : Error} {result : Unit} :
    require condition error = .ok result ↔ condition = true := by
  cases result
  cases condition <;> simp [require]

private theorem require_bind_success {α : Type} {condition : Bool} {error : Error}
    {next : Unit → Except Error α} {result : α} :
    (require condition error >>= next) = .ok result ↔
      condition = true ∧ next () = .ok result := by
  cases condition <;> simp [require, bind, Except.bind]

structure VerificationKey where
  private mk ::
  keyId : String
  algorithm : Algorithm
  private material : TLS13.X509.PublicKey

/-- RFC 8032 §§5.1.2–5.1.4, on public inputs only. The two possible signs of
nonzero x have identical validity. Reject all points whose order divides 8. -/
private def validEd25519Key (key : ByteArray) : Bool := Id.run do
  if key.size != 32 then return false
  let p : Nat := 2^255 - 19
  let d : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555
  let y : Nat := key.data.foldr (fun byte acc => acc * 256 + byte.toNat) (0 : Nat) % 2^255
  if y ≥ p then return false
  let yy := y * y % p
  let u := (yy + p - 1) % p
  let v := (d * yy + 1) % p
  -- x² = u/v. Orders 1 and 2 have x = 0, order 4 has y = 0, and
  -- order 8 doubles to y = 0, i.e. x² + y² = 0 by the doubling formula.
  if u == 0 || y == 0 || (u + yy * v) % p == 0 then return false
  -- Euler's criterion on u*v tests whether u/v is a nonzero square,
  -- since multiplying by v² preserves quadratic residuosity.
  return TLS13.X509.RSA.modPow (u * v) ((p - 1) / 2) p == 1

private def validPublicKey (algorithm : Algorithm) (material : TLS13.X509.PublicKey) : Bool :=
  match algorithm, material with
  | .rs256, .rsa key =>
      let bits := key.modulus.log2 + 1
      TLS13.X509.RSA.minRSABits ≤ bits && bits ≤ TLS13.X509.RSA.maxRSABits &&
        key.modulus % 2 == 1 && 3 ≤ key.exponent && key.exponent < 2^32 && key.exponent % 2 == 1
  | .es256, .p256 point => point.size == 65 && HaclStar.ECDSA.validPoint .p256 point
  | .ed25519, .ed25519 key | .legacyEdDsa, .ed25519 key => validEd25519Key key
  | _, _ => false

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
        let n ← bytesField document "n" ((TLS13.X509.RSA.maxRSABits + 7) / 8)
        let e ← bytesField document "e" 4
        if n.isEmpty || e.isEmpty || n[0]! == 0 || e[0]! == 0 then throw .invalidKey
        let modulus := TLS13.X509.RSA.os2ip n
        let exponent := TLS13.X509.RSA.os2ip e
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
        pure (algorithm, .ed25519 key)
    | _ => throw .invalidKey
  unless validPublicKey algorithm material do throw .invalidKey
  return ⟨keyId, algorithm, material⟩

private def hasPrivateJwkField (document : Lean.Json) : Bool :=
  #["d", "p", "q", "dp", "dq", "qi", "oth", "k"].any fun field =>
    (document.getObjVal? field).isOk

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

/-- Public OIDC JWKS parser that ignores encryption keys and unsupported public key
types/algorithms while still rejecting private key material, duplicate key IDs,
malformed JSON, and sets with no usable verification keys. -/
def parseJwksFiltered (text : String) : Except Error (Array VerificationKey) := do
  let document ← StrictJson.parse text 65536 |>.mapError (fun _ => Error.invalidKey)
  let keys ← (document.getObjVal? "keys" >>= Lean.Json.getArr?) |>.mapError (fun _ => Error.invalidKey)
  if keys.isEmpty || keys.size > 64 then throw .invalidKey
  let mut seen : Std.HashSet String := {}
  let mut output := #[]
  for raw in keys do
    let _ ← raw.getObj? |>.mapError (fun _ => Error.invalidKey)
    if hasPrivateJwkField raw then throw .invalidKey
    if let some keyId ← optionalString raw "kid" |>.mapError (fun _ => Error.invalidKey) then
      if keyId.isEmpty || keyId.utf8ByteSize > 128 then throw .invalidKey
      if seen.contains keyId then throw .invalidKey
      seen := seen.insert keyId
    match parseKey raw with
    | .ok key => output := output.push key
    | .error _ => pure ()
  if output.isEmpty then throw .invalidKey
  return output

structure Policy where
  issuer : String
  audience : String
  algorithms : Array Algorithm := #[.rs256, .es256, .ed25519]
  /-- Explicit token purpose prevents access-token/ID-token substitution. -/
  tokenType : String := "at+jwt"
  /-- Permit omitted `typ` header when explicitly opted in (e.g. OIDC ID tokens). -/
  allowMissingTokenType : Bool := false
  clockSkewSeconds : Nat := 30
  maximumLifetimeSeconds : Nat := 86400

def Policy.acceptsTokenType (policy : Policy) (tokenType : Option String) : Bool :=
  tokenType == some policy.tokenType || (policy.allowMissingTokenType && tokenType.isNone)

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
  require (value ≤ 253402300799) .invalidClaims
  return value

/-- A bounded integral JWT numeric date in the original claims document. -/
def NumericDate (claims : Lean.Json) (name : String) (value : Nat) : Prop :=
  (claims.getObjVal? name >>= Lean.Json.getNat?) = .ok value ∧ value ≤ 253402300799

private theorem date_success {claims : Lean.Json} {name : String} {value : Nat}
    (success : date claims name = .ok value) : NumericDate claims name value := by
  unfold date at success
  rcases bind_success.mp success with ⟨result, parsed, success⟩
  have source : (claims.getObjVal? name >>= Lean.Json.getNat?) = .ok result := by
    cases h : claims.getObjVal? name >>= Lean.Json.getNat? with
    | error error => simp [h, Except.mapError] at parsed
    | ok result => simpa only [h, Except.mapError, Except.ok.injEq] using parsed
  have result := require_bind_success.mp success
  simp only [pure, Except.pure, Except.ok.injEq, decide_eq_true_eq] at result
  exact result.2 ▸ ⟨source, result.1⟩

/-- Read the JWT `aud` claim, preserving a string as a singleton or all array entries in order. -/
def audienceClaim (claims : Lean.Json) : Except Error (Array String) := do
  let aud ← claims.getObjVal? "aud" |>.mapError (fun _ => Error.invalidClaims)
  match aud with
    | .str value => pure #[value]
    | .arr values => values.mapM (fun val => val.getStr? |>.mapError (fun _ => Error.invalidClaims))
    | _ => throw .invalidClaims

/-- The claim constraints required of an authenticated identity. -/
structure Identity.Satisfies (identity : Identity) (policy : Policy) (now : Nat) : Prop where
  issuer : identity.issuer = policy.issuer
  issuerClaim : stringField identity.claims "iss" = .ok identity.issuer
  subjectClaim : stringField identity.claims "sub" = .ok identity.subject
  subjectNonempty : identity.subject.isEmpty = false
  subjectBound : identity.subject.utf8ByteSize ≤ 1024
  audienceClaim : LeanAuth.audienceClaim identity.claims = .ok identity.audience
  audience : policy.audience ∈ identity.audience
  audienceNonempty : identity.audience.isEmpty = false
  audienceBound : identity.audience.size ≤ 32
  audienceEntries : identity.audience.any String.isEmpty = false
  issuedAt : NumericDate identity.claims "iat" identity.issuedAt
  expiresAt : NumericDate identity.claims "exp" identity.expiresAt
  positiveLifetime : identity.issuedAt < identity.expiresAt
  boundedLifetime : identity.expiresAt - identity.issuedAt ≤ policy.maximumLifetimeSeconds
  unexpired : now < identity.expiresAt + policy.clockSkewSeconds
  issued : identity.issuedAt ≤ now + policy.clockSkewSeconds
  notBefore : (identity.claims.getObjVal? "nbf").isOk = true →
    ∃ value, NumericDate identity.claims "nbf" value ∧
      value < identity.expiresAt ∧ value ≤ now + policy.clockSkewSeconds

private def validateNotBefore (policy : Policy) (now expiresAt : Nat) (claims : Lean.Json) :
    Except Error Unit := do
  if (claims.getObjVal? "nbf").isOk then
    let notBefore ← date claims "nbf"
    require (notBefore < expiresAt) .invalidClaims
    require (notBefore ≤ now + policy.clockSkewSeconds) .notYetValid

private theorem validateNotBefore_success {policy : Policy} {now expiresAt : Nat} {claims : Lean.Json}
    (success : validateNotBefore policy now expiresAt claims = .ok ())
    (present : (claims.getObjVal? "nbf").isOk = true) :
    ∃ value, NumericDate claims "nbf" value ∧ value < expiresAt ∧
      value ≤ now + policy.clockSkewSeconds := by
  simp only [validateNotBefore, present, ↓reduceIte] at success
  rcases bind_success.mp success with ⟨value, parsed, success⟩
  have next := require_bind_success.mp success
  refine ⟨value, date_success parsed, of_decide_eq_true next.1, ?_⟩
  simpa [require] using next.2

private def validateClaims (policy : Policy) (now : Nat) (claims : Lean.Json) : Except Error Identity := do
  let issuer ← stringField claims "iss"
  require (issuer == policy.issuer) .issuerMismatch
  let subject ← stringField claims "sub"
  require (!(subject.isEmpty || subject.utf8ByteSize > 1024)) .invalidClaims
  let audience ← audienceClaim claims
  require (!(audience.isEmpty || audience.size > 32 || audience.any String.isEmpty)) .invalidClaims
  require (audience.contains policy.audience) .audienceMismatch
  let issuedAt ← date claims "iat"
  let expiresAt ← date claims "exp"
  require (!(expiresAt ≤ issuedAt || expiresAt - issuedAt > policy.maximumLifetimeSeconds)) .invalidClaims
  require (now < expiresAt + policy.clockSkewSeconds) .expired
  require (issuedAt ≤ now + policy.clockSkewSeconds) .notYetValid
  validateNotBefore policy now expiresAt claims
  return { issuer, subject, audience, issuedAt, expiresAt, claims }

private theorem validateClaims_success {policy : Policy} {now : Nat} {claims : Lean.Json}
    {identity : Identity} (success : validateClaims policy now claims = .ok identity) :
    identity.claims = claims ∧ identity.Satisfies policy now := by
  unfold validateClaims at success
  simp only [bind_success, require_success, exists_const, pure, Except.pure, Except.ok.injEq] at success
  rcases success with ⟨issuer, issuerRead, issuerMatches, subject, subjectRead, subjectValid,
    audience, audienceRead, audienceValid, audienceMatches, issuedAt, issuedRead,
    expiresAt, expiresRead, lifetime, unexpired, issued, completion, notBefore, result⟩
  subst identity
  cases completion
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq, beq_iff_eq, Array.contains_iff_mem, Nat.not_lt, Nat.not_le]
    at issuerMatches subjectValid audienceValid audienceMatches lifetime unexpired issued
  exact ⟨rfl, ⟨issuerMatches, issuerRead, subjectRead, subjectValid.1, subjectValid.2,
    audienceRead, audienceMatches, audienceValid.1.1, audienceValid.1.2, audienceValid.2,
    date_success issuedRead, date_success expiresRead, lifetime.1, lifetime.2,
    unexpired, issued, validateNotBefore_success notBefore⟩⟩

/-- Check a JWS signature with an explicitly selected algorithm and public key.
This low-level operation does not parse JWTs or check claims. -/
def verifyJwsSignature (algorithm : Algorithm) (material : TLS13.X509.PublicKey)
    (signingInput signature : ByteArray) : Except Error Unit := do
  require (validPublicKey algorithm material) .invalidKey
  let accepted := match material with
    | .rsa key => TLS13.X509.RSA.verify key .pkcs1v15Sha256 signingInput signature
    | .p256 point =>
        signature.size == 64 && HaclStar.Signature.ecdsaP256Sha256 point signingInput
          (signature.extract 0 32) (signature.extract 32 64)
    | .ed25519 key =>
        signature.size == 64 && HaclStar.Signature.ed25519 key signingInput signature
    | _ => false
  require accepted .invalidSignature

/-- Check a JWS signature using this key's bound algorithm and the supplied signing bytes. -/
def VerificationKey.acceptsSignature (key : VerificationKey) (algorithm : Algorithm)
    (signingInput signature : ByteArray) : Bool :=
  if key.algorithm != algorithm then false else
  (verifyJwsSignature algorithm key.material signingInput signature).isOk

/-- Signature acceptance requires the algorithm bound to the key. -/
theorem VerificationKey.acceptsSignature_algorithm {key : VerificationKey} {algorithm : Algorithm}
    {signingInput signature : ByteArray}
    (accepted : key.acceptsSignature algorithm signingInput signature = true) :
    key.algorithm = algorithm := by
  unfold acceptsSignature at accepted
  split at accepted
  · contradiction
  · simpa using ‹¬ (key.algorithm != algorithm) = true›

private def verifyParsed (policy : Policy) (keys : Array VerificationKey) (now : Nat) (token : Token) : Except Error Identity := do
  policy.validate
  require (now ≤ 253402300799) .invalidClaims
  require (policy.algorithms.contains token.header.algorithm) .unsupportedAlgorithm
  require (policy.acceptsTokenType token.header.tokenType) .invalidHeader
  let candidates := keys.filter (fun key => key.keyId == token.header.keyId)
  require (candidates.size == 1) .invalidKey
  let some key := candidates[0]? | throw .invalidKey
  require (key.acceptsSignature token.header.algorithm token.signingInput token.signature) .invalidSignature
  validateClaims policy now token.claims

/-- Policy, claims, and key-selection evidence for a parsed authenticated token. -/
structure VerificationEvidence (policy : Policy) (keys : Array VerificationKey) (now : Nat)
    (token : Token) (identity : Identity) : Prop where
  policyValid : policy.validate = .ok ()
  clockBound : now ≤ 253402300799
  algorithmAllowed : token.header.algorithm ∈ policy.algorithms
  tokenPurpose : policy.acceptsTokenType token.header.tokenType = true
  signingKey : ∃ key,
    keys.filter (fun candidate => candidate.keyId == token.header.keyId) = #[key] ∧
    key.algorithm = token.header.algorithm ∧
    key.acceptsSignature token.header.algorithm token.signingInput token.signature = true
  claims : identity.claims = token.claims
  identityPolicy : identity.Satisfies policy now

private theorem verifyParsed_success {policy : Policy} {keys : Array VerificationKey} {now : Nat}
    {token : Token} {identity : Identity}
    (success : verifyParsed policy keys now token = .ok identity) :
    VerificationEvidence policy keys now token identity := by
  unfold verifyParsed at success
  simp only [bind_success, require_success, exists_const] at success
  rcases success with ⟨completion, policyValid, clockBound, allowed, purpose, unique, success⟩
  cases completion
  simp only [decide_eq_true_eq, Array.contains_iff_mem, beq_iff_eq] at clockBound allowed unique
  rcases Array.size_eq_one_iff.mp unique with ⟨key, selected⟩
  simp only [selected, Array.getElem?_singleton] at success
  rcases require_bind_success.mp success with ⟨signature, claims⟩
  exact ⟨policyValid, clockBound, allowed, purpose,
    ⟨key, selected, VerificationKey.acceptsSignature_algorithm signature, signature⟩,
    (validateClaims_success claims).1, (validateClaims_success claims).2⟩

def verify (policy : Policy) (keys : Array VerificationKey) (now : Nat) (token : String) : Except Error Identity := do
  verifyParsed policy keys now (← parseToken token)

/-- Successful verification enforces the policy and checks the original compact signing bytes.
The parser and cryptographic checkers are computational boundaries of this theorem. -/
theorem verify_success {policy : Policy} {keys : Array VerificationKey} {now : Nat}
    {raw : String} {identity : Identity} (success : verify policy keys now raw = .ok identity) :
    ∃ token protectedPart payloadPart signaturePart,
      parseToken raw = .ok token ∧
      raw.splitOn "." = [protectedPart, payloadPart, signaturePart] ∧
      token.signingInput = (protectedPart ++ "." ++ payloadPart).toUTF8 ∧
      VerificationEvidence policy keys now token identity := by
  rcases bind_success.mp success with ⟨token, parsed, verified⟩
  rcases parseToken_signingInput parsed with ⟨protectedPart, payloadPart, signaturePart, parts, bytes⟩
  exact ⟨token, protectedPart, payloadPart, signaturePart, parsed, parts, bytes,
    verifyParsed_success verified⟩

/-- Require one unambiguous bearer credential. Error rendering never includes it. -/
def bearer (headers : Array (String × String)) : Except Error String := do
  let entries := headers.filter (fun entry => entry.1.toLower == "authorization")
  if entries.size != 1 then throw .unauthorized
  let value := entries[0]!.2
  let [scheme, credential] := value.splitOn " " | throw .unauthorized
  if scheme.toLower != "bearer" || credential.isEmpty || credential.utf8ByteSize > 32768 then throw .unauthorized
  return credential

end LeanAuth
