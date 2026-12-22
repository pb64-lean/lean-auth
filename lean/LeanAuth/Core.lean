import CommonUtils.Codecs.Base64
import CommonUtils.Codecs.Json.Strict
import Std.Data.HashSet

namespace LeanAuth

/-- Deliberately redacted: no error retains tokens, key material, or peer text. -/
inductive Error where
  | malformedToken | invalidHeader | unsupportedAlgorithm | invalidKey
  | invalidSignature | invalidClaims | expired | notYetValid
  | issuerMismatch | audienceMismatch | unavailable | unauthorized | tooLarge
deriving BEq, DecidableEq, Repr

instance : ToString Error := ⟨fun error => reprStr error⟩

inductive Algorithm where
  | rs256 | es256 | ed25519 | legacyEdDsa
deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Repr

def Algorithm.name : Algorithm → String
  | .rs256 => "RS256" | .es256 => "ES256" | .ed25519 => "Ed25519" | .legacyEdDsa => "EdDSA"

def Algorithm.parse : String → Except Error Algorithm
  | "RS256" => .ok .rs256 | "ES256" => .ok .es256
  | "Ed25519" => .ok .ed25519 | "EdDSA" => .ok .legacyEdDsa
  | _ => .error .unsupportedAlgorithm

namespace Base64Url

def encode (bytes : ByteArray) : String :=
  CommonUtils.Codecs.Base64.encodeUrlUnpadded bytes

/-- Decode canonical unpadded base64url up to `maximumBytes`. -/
def decode (text : String) (maximumBytes : Nat := 65536) : Except Error ByteArray := do
  if text.utf8ByteSize > (maximumBytes * 4 + 2) / 3 then throw .tooLarge
  CommonUtils.Codecs.Base64.decodeBounded .urlUnpadded maximumBytes text
    |>.mapError (fun _ => Error.malformedToken)

end Base64Url

namespace StrictJson

open CommonUtils.Codecs.Json

private def checkShape : Nat → Strict.Value → Except Error Unit
  | 0, _ => .error .tooLarge
  | n + 1, .array items => do
    if items.size > 1024 then throw .tooLarge
    items.forM (checkShape n)
  | n + 1, .object fields => do
    if fields.size > 128 then throw .tooLarge
    fields.forM fun (_, value) => checkShape n value
  | _, _ => .ok ()

/-- Reject duplicate decoded keys and enforce the authentication profile's bounds. -/
def parse (text : String) (maximumBytes : Nat := 65536) : Except Error Lean.Json := do
  let limits : Strict.Limits := {
    maxBytes := maximumBytes, maxDepth := 16, maxNumberLength := 64, maxExponent := 1000
  }
  let levels := limits.maxDepth + 1
  let value ← match Strict.parse .reject limits text with
    | .ok value => pure value
    | .error "maximum depth exceeded" =>
      -- The root is at depth zero. Only an empty container may open at depth 16.
      Strict.parse .reject { limits with maxDepth := levels } text |>.mapError (fun _ => Error.tooLarge)
    | .error "document too large" => throw .tooLarge
    | .error "exponent too large" =>
      -- Check syntax and length before reporting overflow. Never convert this number.
      let syntaxOnly := { limits with maxExponent := 10 ^ limits.maxNumberLength }
      if (Strict.parse .reject syntaxOnly text).isOk then throw .tooLarge
      else throw .malformedToken
    | .error _ => throw .malformedToken
  checkShape levels value
  value.toLeanJson? |>.mapError (fun _ => Error.malformedToken)

end StrictJson

structure Header where
  algorithm : Algorithm
  keyId : String
  tokenType : Option String

/-- Unverified parsed input. It intentionally has no Repr/ToString instance. -/
structure Token where
  private mk ::
  header : Header
  claims : Lean.Json
  signingInput : ByteArray
  signature : ByteArray

def stringField (document : Lean.Json) (key : String) : Except Error String := do
  let value ← document.getObjVal? key |>.mapError (fun _ => Error.invalidClaims)
  value.getStr? |>.mapError (fun _ => Error.invalidClaims)

def optionalString (document : Lean.Json) (key : String) : Except Error (Option String) :=
  match document.getObjVal? key with
  | .error _ => .ok none
  | .ok val => val.getStr? |>.map some |>.mapError (fun _ => Error.invalidClaims)

private def parseTokenParts (protectedPart payloadPart signaturePart : String) :
    Except Error (Header × Lean.Json × ByteArray) := do
  if protectedPart.isEmpty || payloadPart.isEmpty || signaturePart.isEmpty then throw .malformedToken
  let protectedBytes ← Base64Url.decode protectedPart 4096
  let payloadBytes ← Base64Url.decode payloadPart 16384
  let signature ← Base64Url.decode signaturePart 1024
  let some protectedText := String.fromUTF8? protectedBytes | throw .malformedToken
  let some payloadText := String.fromUTF8? payloadBytes | throw .malformedToken
  let headerJson ← StrictJson.parse protectedText 4096
  let object ← headerJson.getObj? |>.mapError (fun _ => Error.invalidHeader)
  for (key, _) in object.toList do
    unless #["alg", "kid", "typ"].contains key do throw .invalidHeader
  let algorithmName ← stringField headerJson "alg" |>.mapError (fun _ => Error.invalidHeader)
  let algorithm ← Algorithm.parse algorithmName
  let keyId ← stringField headerJson "kid" |>.mapError (fun _ => Error.invalidHeader)
  if keyId.isEmpty || keyId.utf8ByteSize > 128 then throw .invalidHeader
  let tokenType ← optionalString headerJson "typ" |>.mapError (fun _ => Error.invalidHeader)
  let claims ← StrictJson.parse payloadText 16384
  let _ ← claims.getObj? |>.mapError (fun _ => Error.invalidClaims)
  return ({ algorithm, keyId, tokenType }, claims, signature)

def parseToken (text : String) : Except Error Token := do
  if text.utf8ByteSize > 32768 then throw .tooLarge
  let [protectedPart, payloadPart, signaturePart] := text.splitOn "." | throw .malformedToken
  let (header, claims, signature) ← parseTokenParts protectedPart payloadPart signaturePart
  return { header, claims, signingInput := (protectedPart ++ "." ++ payloadPart).toUTF8, signature }

/-- Parsing retains the encoded protected header and payload as the signing input. -/
theorem parseToken_signingInput {text : String} {token : Token}
    (success : parseToken text = .ok token) :
    ∃ protectedPart payloadPart signaturePart,
      text.splitOn "." = [protectedPart, payloadPart, signaturePart] ∧
      token.signingInput = (protectedPart ++ "." ++ payloadPart).toUTF8 := by
  unfold parseToken at success
  simp only [bind, Except.bind, pure, Except.pure] at success
  split at success
  · contradiction
  · split at success
    · rename_i protectedPart payloadPart signaturePart parts
      cases parsed : parseTokenParts protectedPart payloadPart signaturePart with
      | error error => simp [parsed] at success
      | ok result =>
        rcases result with ⟨header, claims, signature⟩
        simp only [parsed, Except.ok.injEq] at success
        subst token
        exact ⟨protectedPart, payloadPart, signaturePart, parts, rfl⟩
    · contradiction

end LeanAuth
