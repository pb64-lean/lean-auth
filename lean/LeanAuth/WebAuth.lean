import LeanAuth.Core
import HaclStar.ConstantTime

/-!
Reusable web authentication primitives:
- Standard RFC 4648 Base64 encoding/decoding (canonical padded)
- HTTP Basic authorization header parsing
- `Cookie` header parsing & `Set-Cookie` serialization
- Constant-time CSRF token verification
-/

namespace LeanAuth

namespace Base64

private def alphabet := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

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
  if bits > 0 then
    output := output.push alphabet[(acc * 2^(6 - bits)) % 64]!
  while output.size % 4 != 0 do
    output := output.push '='
  return String.ofList output.toList

/-- Strict canonical padded RFC 4648 Base64 decoder; rejects non-zero trailing bits
and inputs exceeding `maximumBytes`. -/
def decode (text : String) (maximumBytes : Nat := 65536) : Except Error ByteArray := do
  let chars := text.toList.toArray
  if chars.size % 4 != 0 then throw .malformedToken
  if chars.size > ((maximumBytes + 2) / 3) * 4 then throw .tooLarge
  let mut bytes := ByteArray.emptyWithCapacity (chars.size / 4 * 3)
  for index in [:chars.size / 4] do
    let start := index * 4
    let some a := alphabet.findIdx? (· == chars[start]!) | throw .malformedToken
    let some b := alphabet.findIdx? (· == chars[start + 1]!) | throw .malformedToken
    bytes := bytes.push (UInt8.ofNat (a * 4 + b / 16))
    if chars[start + 2]! == '=' then
      unless start + 4 == chars.size && chars[start + 3]! == '=' && b % 16 == 0 do
        throw .malformedToken
    else
      let some c := alphabet.findIdx? (· == chars[start + 2]!) | throw .malformedToken
      bytes := bytes.push (UInt8.ofNat (b % 16 * 16 + c / 4))
      if chars[start + 3]! == '=' then
        unless start + 4 == chars.size && c % 4 == 0 do
          throw .malformedToken
      else
        let some d := alphabet.findIdx? (· == chars[start + 3]!) | throw .malformedToken
        bytes := bytes.push (UInt8.ofNat (c % 4 * 64 + d))
  if bytes.size > maximumBytes then throw .tooLarge
  return bytes

end Base64

namespace BasicAuth

/-- Parse an HTTP `Authorization: Basic <base64>` header into `(username, secret)`.
Splits on the first `:` so secrets containing colons remain intact. -/
def parse (authorization : String) (maximumBytes : Nat := 4096) : Option (String × String) := do
  let trimmed := authorization.trimAscii.toString
  let [scheme, encoded] := trimmed.splitOn " " | none
  guard (scheme.toLower == "basic" && !encoded.isEmpty)
  let bytes ← (Base64.decode encoded maximumBytes).toOption
  let credentials ← String.fromUTF8? bytes
  let parts := credentials.splitOn ":"
  guard (parts.length ≥ 2)
  let username := parts.headD ""
  let secret := String.intercalate ":" (parts.drop 1)
  return (username, secret)

end BasicAuth

namespace Cookie

inductive SameSite where
  | lax
  | strict
  | none
  deriving BEq, DecidableEq, Repr

def SameSite.headerValue : SameSite → String
  | .lax => "Lax"
  | .strict => "Strict"
  | .none => "None"

structure Options where
  path : String := "/"
  maxAge : Option Nat := none
  httpOnly : Bool := true
  secure : Bool := true
  sameSite : SameSite := .lax
  deriving BEq, Repr

/-- Format a `Set-Cookie` header value. -/
def formatSetCookie (name value : String) (opts : Options := {}) : String :=
  let base := s!"{name}={value}; Path={opts.path}"
  let withAge := match opts.maxAge with
    | some age => s!"{base}; Max-Age={age}"
    | none => base
  let withSameSite := s!"{withAge}; SameSite={opts.sameSite.headerValue}"
  let withHttpOnly := if opts.httpOnly then s!"{withSameSite}; HttpOnly" else withSameSite
  if opts.secure then s!"{withHttpOnly}; Secure" else withHttpOnly

/-- Extract the first matching cookie value from a `Cookie` request header. -/
def parseHeader (cookieHeader name : String) : Option String := do
  let pattern := name ++ "="
  (cookieHeader.splitOn ";").findSome? fun entry =>
    let entry := entry.trimAscii.toString
    if entry.startsWith pattern then some (entry.drop pattern.length).toString else none

end Cookie

namespace Csrf

/-- Constant-time comparison of an expected CSRF token against an optional supplied value. -/
def validateToken (expected : String) (supplied : Option String) : Bool :=
  !expected.isEmpty && match supplied with
    | some value => HaclStar.ConstantTime.stringEqual expected value
    | none => false

/-- Validate a fixed-width hex double-submit CSRF cookie against a form/header token. -/
def validateHexToken (expected supplied : String) (hexChars : Nat := 32) : Bool :=
  expected.length == hexChars &&
    expected.toList.all Char.isHexDigit &&
    HaclStar.ConstantTime.stringEqual expected supplied

theorem validateToken_eq_true {expected : String} {supplied : Option String}
    (h : validateToken expected supplied = true) :
    expected.isEmpty = false ∧ supplied = some expected := by
  unfold validateToken at h
  cases supplied with
  | none => simp at h
  | some value =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, congrArg some ((HaclStar.ConstantTime.stringEqual_iff expected value).mp h.2).symm⟩

end Csrf

end LeanAuth
