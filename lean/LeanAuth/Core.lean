import Lean.Data.Json.Parser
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

private def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList.toArray

def encode (bytes : ByteArray) : String := Id.run do
  let mut output : Array Char := #[]
  let mut acc := 0
  let mut bits := 0
  for byte in bytes.data do
    acc := acc * 256 + byte.toNat
    bits := bits + 8
    while bits ≥ 6 do
      bits := bits - 6
      output := output.push alphabet[(acc / 2^bits) % 64]!
      acc := acc % 2^bits
  if bits > 0 then output := output.push alphabet[(acc * 2^(6-bits)) % 64]!
  return String.ofList output.toList

/-- Unpadded canonical base64url only; reject alternate encodings of trailing bits. -/
def decode (text : String) (maximumBytes : Nat := 65536) : Except Error ByteArray := do
  if text.utf8ByteSize > (maximumBytes * 4 + 2) / 3 then throw .tooLarge
  if text.length % 4 == 1 then throw .malformedToken
  let mut bytes := ByteArray.empty
  let mut acc := 0
  let mut bits := 0
  for char in text.toList do
    let some digit := alphabet.findIdx? (· == char) | throw .malformedToken
    acc := acc * 64 + digit
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      bytes := bytes.push (acc / 2^bits).toUInt8
      acc := acc % 2^bits
  if acc != 0 || bytes.size > maximumBytes then throw .malformedToken
  return bytes

end Base64Url

namespace StrictJson

private abbrev Parser := StateT Nat (Except Error)

private def whitespace (chars : Array Char) : Parser Unit := do
  let mut index ← get
  while index < chars.size && (chars[index]! == ' ' || chars[index]! == '\t' ||
      chars[index]! == '\n' || chars[index]! == '\r') do
    index := index + 1
  set index

private def peek (chars : Array Char) : Parser (Option Char) := do
  whitespace chars
  return chars[← get]?

private def consume (chars : Array Char) (expected : Char) : Parser Unit := do
  if (← peek chars) != some expected then throw .malformedToken
  modify (· + 1)

private def string (chars : Array Char) : Parser String := do
  whitespace chars
  let start ← get
  consume chars '"'
  let mut index ← get
  let mut escaped := false
  let mut finished := false
  while index < chars.size && !finished do
    let char := chars[index]!
    index := index + 1
    if escaped then escaped := false
    else if char == '\\' then escaped := true
    else if char == '"' then finished := true
  unless finished do throw .malformedToken
  set index
  let raw := String.ofList (chars.extract start index).toList
  let parsed ← Lean.Json.parse raw |>.mapError (fun _ => Error.malformedToken)
  parsed.getStr? |>.mapError (fun _ => Error.malformedToken)

private partial def value (chars : Array Char) (depth : Nat) : Parser Unit := do
  if depth > 16 then throw .tooLarge
  match ← peek chars with
  | some '{' =>
      consume chars '{'
      let mut seen : Std.HashSet String := {}
      if (← peek chars) == some '}' then
        consume chars '}'
        return
      let mut finished := false
      while !finished do
        let key ← string chars
        if seen.contains key then throw .malformedToken
        if seen.size ≥ 128 then throw .tooLarge
        seen := seen.insert key
        consume chars ':'
        value chars (depth + 1)
        match ← peek chars with
        | some ',' => consume chars ','
        | some '}' => consume chars '}'; finished := true
        | _ => throw .malformedToken
  | some '[' =>
      consume chars '['
      if (← peek chars) == some ']' then
        consume chars ']'
        return
      let mut count := 0
      let mut finished := false
      while !finished do
        if count ≥ 1024 then throw .tooLarge
        count := count + 1
        value chars (depth + 1)
        match ← peek chars with
        | some ',' => consume chars ','
        | some ']' => consume chars ']'; finished := true
        | _ => throw .malformedToken
  | some '"' => let _ ← string chars; pure ()
  | some _ =>
      let start ← get
      let mut index := start
      while index < chars.size && !(#[',', '}', ']', ' ', '\t', '\r', '\n'].contains chars[index]!) do
        index := index + 1
      if index == start || index - start > 64 then throw .malformedToken
      let raw := String.ofList (chars.extract start index).toList
      if raw.startsWith "-" || (raw.toList.headD ' ').isDigit then
        let exponents := (raw.toLower.splitOn "e").drop 1
        for exponent in exponents do
          let digits := exponent.dropPrefix (fun c : Char => c == '+' || c == '-')
          -- Lean's toNat? also permits underscores, which JSON forbids.
          unless digits.all Char.isDigit do throw .malformedToken
          let some magnitude := digits.toNat? | throw .malformedToken
          if magnitude > 1000 then throw .tooLarge
      set index
  | none => throw .malformedToken

/-- Audit duplicates (including escaped-name aliases), depth and numeric bounds
before the general JSON decoder can collapse keys or allocate huge exponents. -/
def parse (text : String) (maximumBytes : Nat := 65536) : Except Error Lean.Json := do
  if text.utf8ByteSize > maximumBytes then throw .tooLarge
  let chars := text.toList.toArray
  let (_, position) ← (do value chars 0; whitespace chars; get).run 0
  if position != chars.size then throw .malformedToken
  Lean.Json.parse text |>.mapError (fun _ => Error.malformedToken)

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
