import AuthLean
import Grpc.Server

namespace AuthLean.Grpc

/-- Native END_HEADERS authorizer. Mapping and handler selection are trusted,
application-injected and preserve the RPC's statically indexed shape. -/
def authorizer (provider : Provider) (mapper : Identity → IO (Option α))
    (select : (entry : _root_.Grpc.MethodEntry) → α → Option (_root_.Grpc.Handler entry.shape)) :
    _root_.Grpc.RequestHeaderAuthorizer := fun entry headers => do
  if headers.any (fun header => header.nameOctets?.isSome || header.valueOctets?.isSome) then
    return .reject (.error .unauthenticated "unauthorized")
  match ← provider.authenticateHeaders (headers.map fun header => (header.name, header.value)) with
  | .error _ => return .reject (.error .unauthenticated "unauthorized")
  | .ok identity =>
      let mapping : IO (Option α) := try mapper identity catch _ => pure none
      let principal ← mapping
      let some principal := principal | return .reject (.error .permissionDenied "forbidden")
      let some handler := select entry principal | return .reject (.error .permissionDenied "forbidden")
      return .accept handler

end AuthLean.Grpc
