import HaclStar.ConstantTime
import HaclStar.Hex
import HaclStar.Pbkdf2
import HaclStar.Random

/-!
Versioned PBKDF2-HMAC-SHA256 password hashing and constant-time verification
backed by `HaclStar.Pbkdf2` (HACL* SHA-256 / Vale SHA-NI) and `HaclStar.ConstantTime`.

Hash format: `pbkdf2-sha256-<iterations>$<32-hex-salt>$<64-hex-key>`
where the password input is hex-encoded UTF-8 bytes so arbitrary Unicode and
control characters are handled unambiguously and legacy hashes verify
byte-for-byte without migration.
-/

namespace LeanAuth.Password

/-- Deliberately redacted: errors never leak password bytes or derived keys. -/
inductive PasswordError where
  | invalidLength
  | invalidHashFormat
  | derivationFailed
  deriving BEq, DecidableEq, Repr

instance : ToString PasswordError := ⟨fun err => reprStr err⟩

structure Policy where
  minChars : Nat := 8
  maxUtf8Bytes : Nat := 256
  iterations : Nat := 600000
  deriving BEq, Repr

def Policy.valid (policy : Policy) (password : String) : Bool :=
  password.length ≥ policy.minChars && password.utf8ByteSize ≤ policy.maxUtf8Bytes

def saltBytesLen : Nat := 16
def keyBytesLen : Nat := 32
def maxVerifyIterations : Nat := 10000000

private def validIterations (iterations : Nat) : Bool :=
  iterations > 0 && iterations ≤ maxVerifyIterations

private def dummySaltBytes : ByteArray := ByteArray.mk (Array.replicate saltBytesLen 0)
private def dummyDigest : String := String.ofList (List.replicate (2 * keyBytesLen) '0')
private def hashPrefix := "pbkdf2-sha256-"

/-- Derive a lowercase 64-hex-char PBKDF2-HMAC-SHA256 key from `saltBytes` and `password`. -/
def deriveHex (saltBytes : ByteArray) (password : String) (iterations : Nat := 600000) :
    Except PasswordError String := do
  let input := HaclStar.Hex.encode password.toUTF8
  match HaclStar.Pbkdf2.hmacSha256 input.toUTF8 saltBytes iterations keyBytesLen with
  | .ok key => return HaclStar.Hex.encode key
  | .error _ => throw .derivationFailed

/-- Parse `pbkdf2-sha256-<iterations>$<32-hex-salt>$<64-hex-key>`. -/
def parseHash (stored : String) : Option (Nat × ByteArray × String) := do
  -- Bound malformed records before splitting, parsing a Nat or decoding hex.
  guard (stored.utf8ByteSize ≤ hashPrefix.utf8ByteSize + (toString maxVerifyIterations).length +
    2 + 2 * (saltBytesLen + keyBytesLen))
  let [scheme, saltHex, keyHex] := stored.splitOn "$" | none
  guard (scheme.startsWith hashPrefix)
  let iterStr := (scheme.drop hashPrefix.length).toString
  let iterations ← iterStr.toNat?
  guard (validIterations iterations)
  let saltBytes ← HaclStar.Hex.decode? saltHex
  guard (saltBytes.size == saltBytesLen)
  let keyBytes ← HaclStar.Hex.decode? keyHex
  guard (keyBytes.size == keyBytesLen)
  return (iterations, saltBytes, keyHex.toLower)

/-- Generate a salted PBKDF2-HMAC-SHA256 password hash using OS randomness. -/
def hash (password : String) (policy : Policy := {}) : IO (Except PasswordError String) := do
  unless policy.valid password do return .error .invalidLength
  unless validIterations policy.iterations do return .error .derivationFailed
  let saltBytes ← HaclStar.Random.bytes saltBytesLen
  if saltBytes.size != saltBytesLen then return .error .derivationFailed
  match deriveHex saltBytes password policy.iterations with
  | .error err => return .error err
  | .ok keyHex =>
    return .ok s!"{hashPrefix}{policy.iterations}${HaclStar.Hex.encode saltBytes}${keyHex}"

-- Keep the comparison independent of which branch supplied the digest. In
-- particular, do not specialize the missing-record case to a constant false.
@[noinline] private def compareDigest (expected derived : String) (eligible : Bool) : Bool :=
  HaclStar.ConstantTime.stringEqual expected derived && eligible

/-- For policy-valid passwords, absent and malformed records use the policy's
PBKDF2 cost, a dummy salt, and the same full-width comparison as valid records.
Historical hashes retain their stored cost, so different iteration counts can
still be distinguished by timing. Rehash old records after successful login. -/
def verify (storedHash : Option String) (password : String) (policy : Policy := {}) :
    Except PasswordError Bool := do
  unless policy.valid password do return false
  unless validIterations policy.iterations do throw .derivationFailed
  let (iterations, saltBytes, expected, eligible) := match storedHash.bind parseHash with
    | some (n, salt, digest) => (n, salt, digest, !digest.isEmpty)
    | none => (policy.iterations, dummySaltBytes, dummyDigest, false)
  let derived ← deriveHex saltBytes password iterations
  return compareDigest expected derived eligible

theorem verify_eq_true {storedHash : Option String} {password : String} {policy : Policy}
    (h : verify storedHash password policy = .ok true) :
    policy.valid password = true ∧
    ∃ stored iterations saltBytes expected,
      storedHash = some stored ∧
      parseHash stored = some (iterations, saltBytes, expected) ∧
      !expected.isEmpty = true ∧
      deriveHex saltBytes password iterations = .ok expected := by
  unfold verify compareDigest at h
  cases hval : policy.valid password
  · simp [hval, pure, Except.pure] at h
  · cases hcost : validIterations policy.iterations
    · simp [hval, hcost, bind, Except.bind, throw, throwThe] at h
    simp only [hval, hcost, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    cases hst : storedHash with
    | none =>
      simp only [hst, Option.bind_none] at h
      cases hder : deriveHex dummySaltBytes password policy.iterations with
      | error e => simp [hder] at h
      | ok d => simp [hder] at h
    | some stored =>
      simp only [hst, Option.bind_some] at h
      cases hparse : parseHash stored with
      | none =>
        simp only [hparse] at h
        cases hder : deriveHex dummySaltBytes password policy.iterations with
        | error e => simp [hder] at h
        | ok d => simp [hder] at h
      | some triple =>
        rcases triple with ⟨iterations, saltBytes, expected⟩
        simp only [hparse] at h
        cases hder : deriveHex saltBytes password iterations with
        | error e => simp [hder] at h
        | ok derived =>
          simp only [hder, Except.ok.injEq, Bool.and_eq_true] at h
          rcases h with ⟨hct, hne⟩
          have heq := (HaclStar.ConstantTime.stringEqual_iff expected derived).mp hct
          subst heq
          exact ⟨rfl, stored, iterations, saltBytes, expected, rfl, hparse, hne, hder⟩

end LeanAuth.Password
