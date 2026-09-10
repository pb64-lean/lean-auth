import LeanAuth.Http
import LeanAuth.Grpc
import Test.Fixtures

open LeanAuth Test.Fixtures

def main : IO Unit := do
  let requests ← Std.Mutex.new (#[] : Array HttpLean.Request)
  let response ← Std.Mutex.new (HttpLean.Response.mk 200 #[] jwks.toUTF8)
  let client : HttpLean.Client := {
    send := fun request => do requests.atomically (modify (·.push request)); return .ok (← response.atomically get)
    stream := fun _ _ => pure (.error .unsupported)
    close := pure () }
  check (!(Http.fetcher client "http://issuer.example/keys").isOk) "HTTPS required"
  let .ok fetch := Http.fetcher client "https://issuer.example/keys" | throw (IO.userError "fetch capability")
  let provider ← Provider.create policy fetch {} (pure 1000)
  let mapper : Identity → IO (Option String) := fun identity =>
    pure (if identity.issuer == policy.issuer && identity.subject == "external-user" then some "orders-admin" else none)
  let headers := #[("Authorization", "Bearer " ++ sign)]
  let .ok principal ← Http.authenticate provider mapper headers | throw (IO.userError "HTTP authentication")
  check (principal == "orders-admin") "trusted explicit principal mapping"
  let seen ← requests.atomically get
  check (seen.size == 1 && seen[0]!.url == "https://issuer.example/keys" && seen[0]!.headers.size == 1) "fixed JWKS request without bearer leakage"
  let .error unauthorized ← Http.authenticate provider mapper (headers ++ headers)
    | throw (IO.userError "duplicate Authorization accepted")
  check (unauthorized.status == 401 && unauthorized.headers.get? "www-authenticate" == some "Bearer") "HTTP redacted challenge"
  let .error forbidden ← Http.authenticate provider (fun _ => pure (none : Option String)) headers
    | throw (IO.userError "mapping rejection accepted")
  check (forbidden.status == 403) "HTTP principal mapping rejection"
  let invoked ← Std.Mutex.new false
  let guarded := Http.handler provider mapper fun principal _ => do
    invoked.atomically (set true)
    pure (HttpLean.Server.text 200 principal)
  let incoming : HttpLean.Server.Incoming := {
    method := "GET", path := #[], target := "/", headers
    body := ← (Std.Http.Body.fromBytes ByteArray.empty).block }
  let accepted ← (Std.Async.ContextAsync.run (guarded incoming)).block
  check (accepted.status == 200 && accepted.body == "orders-admin".toUTF8 && (← invoked.atomically get)) "HTTP captured principal handler"
  invoked.atomically (set false)
  let denied ← (Std.Async.ContextAsync.run (guarded { incoming with headers := #[] })).block
  check (denied.status == 401 && !(← invoked.atomically get)) "unauthorized HTTP handler never invoked"
  let entry : _root_.Grpc.MethodEntry := {
    name := { service := "orders.Service", method := "Get" }
    shape := .unary
    handler := fun _ => pure { data := "unprotected".toUTF8 } }
  let authorizer := LeanAuth.Grpc.authorizer provider mapper fun entry principal =>
    match entry.shape with
    | .unary => some (fun _ => pure { data := principal.toUTF8 })
    | _ => none
  let metadata := headers.map (fun (name, value) => _root_.Http2.Header.of name value)
  let .ok (.accept selected) ← (authorizer entry metadata).run
    | throw (IO.userError "gRPC principal authentication")
  let .ok output ← (selected { method := entry.name, metadata, data := ByteArray.empty }).run
    | throw (IO.userError "gRPC selected handler")
  check (output.data == "orders-admin".toUTF8) "gRPC exact authenticated handler captures principal"
  let .ok (.reject status) ← (authorizer entry (metadata ++ metadata)).run
    | throw (IO.userError "gRPC duplicate authorization accepted")
  check (status.code == .unauthenticated && status.message == some "unauthorized") "gRPC redacted auth status"
  let denying := LeanAuth.Grpc.authorizer provider (fun _ => pure (none : Option String)) (fun entry _ => some entry.handler)
  let .ok (.reject status) ← (denying entry metadata).run | throw (IO.userError "gRPC mapping denial")
  check (status.code == .permissionDenied) "gRPC mapping policy denied"
  response.atomically (set (HttpLean.Response.mk 302 #[("location", "https://attacker/")] ByteArray.empty))
  check (!(← fetch).isOk) "redirect response rejected"
  response.atomically (set (HttpLean.Response.mk 200 #[] ⟨Array.replicate 65537 65⟩))
  check (!(← fetch).isOk) "JWKS response size bound"
  provider.close
  IO.println "LeanAuth HTTP and gRPC integration tests passed"
