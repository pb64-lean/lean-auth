import LeanAuth.Core
import HaclStar.ConstantTime
import CommonUtils.Codecs.Base64
import CommonUtils.Codecs.Hex
import CommonUtils.Http.BasicAuth
import CommonUtils.Http.Cookie

/-!
Reusable web authentication primitives:
- Standard RFC 4648 Base64 encoding/decoding (canonical padded)
- HTTP Basic authorization header parsing
- `Cookie` header parsing & `Set-Cookie` serialization
- Constant-time CSRF token verification
-/

namespace LeanAuth

namespace Base64

def encode (bytes : ByteArray) : String :=
  CommonUtils.Codecs.Base64.encodeStd bytes

/-- Decode canonical padded RFC 4648 Base64 up to `maximumBytes`. -/
def decode (text : String) (maximumBytes : Nat := 65536) : Except Error ByteArray := do
  -- Invalid quartet length takes precedence over the size limit.
  if text.length % 4 != 0 then throw .malformedToken
  CommonUtils.Codecs.Base64.decodeBounded .std maximumBytes text |>.mapError fun
    | .tooLarge => .tooLarge
    | _ => .malformedToken

end Base64

namespace BasicAuth

/-- Parse an HTTP `Authorization: Basic <base64>` header into `(username, secret)`.
Splits on the first `:` so secrets containing colons remain intact. -/
def parse (authorization : String) (maximumBytes : Nat := 4096) : Option (String × String) := do
  let trimmed := authorization.trimAscii
  -- Require a single space between the scheme and credentials.
  guard (!(trimmed.drop 6).startsWith ' ')
  CommonUtils.Http.BasicAuth.parse? trimmed.toString maximumBytes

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
  -- Keep SameSite before HttpOnly and Secure.
  let base := CommonUtils.Http.Cookie.renderSetCookie {
    name, value, path? := some opts.path, maxAge? := opts.maxAge.map Int.ofNat
  }
  let withSameSite := s!"{base}; SameSite={opts.sameSite.headerValue}"
  let withHttpOnly := if opts.httpOnly then s!"{withSameSite}; HttpOnly" else withSameSite
  if opts.secure then s!"{withHttpOnly}; Secure" else withHttpOnly

/-- Match `name=` literally and preserve quotes in the first matching value. -/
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
    expected.all (fun c => (CommonUtils.Codecs.Hex.nibbleVal? c).isSome) &&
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
