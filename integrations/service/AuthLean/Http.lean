import AuthLean
import HttpLean

namespace AuthLean.Http

/-- A fixed HTTPS URL configured by the application, never discovered from a JWT.
Custom clients must enforce bounded I/O and disable redirects; `HttpTransport`
constructs that production client. This capability does not own the client. -/
def fetcher (client : HttpLean.Client) (url : String) : Except Error FetchJwks := do
  let uri ← HttpLean.Url.parseInitial url |>.mapError (fun _ => Error.invalidClaims)
  unless uri.scheme == .https do throw .invalidClaims
  if url.utf8ByteSize > 2048 then throw .tooLarge
  return do
    try
      match ← client.send { url, headers := #[("accept", "application/jwk-set+json, application/json")] } with
      | .error _ => return .error .unavailable
      | .ok response =>
          if response.status != 200 || response.body.size > 65536 then return .error .unavailable
          let some text := String.fromUTF8? response.body | return .error .invalidKey
          return .ok text
    catch _ => return .error .unavailable

/-- Injected issuer+subject mapping: no implicit conversion to application IDs. -/
abbrev PrincipalMapper (α : Type) := Identity → IO (Option α)

def authenticate (provider : Provider) (mapper : PrincipalMapper α)
    (headers : HttpLean.Headers) : IO (Except HttpLean.Response α) := do
  match ← provider.authenticateHeaders headers with
  | .error _ => return .error {
      status := 401, headers := #[("www-authenticate", "Bearer")]
      body := "unauthorized".toUTF8 }
  | .ok identity =>
      let principal ← try mapper identity catch _ => pure none
      let some principal := principal | return .error (HttpLean.Server.text 403 "forbidden")
      return .ok principal

/-- Authentication runs before invoking the selected handler or reading its body.
The principal is captured by that exact handler, never stored globally. -/
def handler (provider : Provider) (mapper : PrincipalMapper α)
    (next : α → HttpLean.Server.Handler) : HttpLean.Server.Handler := fun incoming => do
  match ← authenticate provider mapper incoming.headers with
  | .error response => return response
  | .ok principal => next principal incoming

end AuthLean.Http
