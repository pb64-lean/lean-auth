import HaclStar.Random
import LeanAuth.HttpTransport
import Test.Fixtures

open LeanAuth Test.Fixtures Std Std.Async

private def run (rootPath certPath keyPath : String) : IO Unit := do
  let root ← IO.FS.readFile rootPath
  let .ok certificates := TLS13.X509.PEM.decodeCertificates (← IO.FS.readFile certPath)
    | throw (IO.userError "fixture certificate PEM")
  let key ← IO.FS.readBinFile keyPath
  check (key.size == 48) "fixture PKCS8 size"
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  listener.listen 1
  let address ← listener.getSockName
  let port := match address with | .v4 value => value.port | .v6 value => value.port
  let requests ← Std.Mutex.new (0 : Nat)
  let application : HttpLean.Server.Application := { handle := fun incoming => do
    check (incoming.headers.get? "authorization" == none) "credentials leaked to JWKS endpoint"
    requests.atomically (modify (· + 1))
    pure { status := 200, headers := #[("content-type", "application/jwk-set+json")], body := jwks.toUTF8 } }
  let server ← Async.toIO do
    let socket ← listener.accept
    ContextAsync.run <| HttpLean.Transport.serveTlsConnection socket {
      serverRandom := ← HaclStar.Random.bytes 32
      x25519Private := ← HaclStar.Random.sampleX25519Private
      mlkemEntropy := some (← HaclStar.Random.sampleMLKEMCoins)
      certificateChain := certificates, signingKey := .ed25519 (key.extract 16 48) } application
  let managed ← LeanAuth.HttpTransport.create {
    policy, jwksUrl := s!"https://localhost:{port}/jwks", trustAnchorsPEM := some root }
  try
    let now ← LeanAuth.unixSeconds
    let token := sign (claims now (now + 300))
    check ((← managed.provider.authenticate token).isOk) "real HTTPS JWKS verification"
    check ((← managed.provider.authenticate token).isOk) "cached second verification"
    check ((← requests.atomically get) == 1) "one network request"
  finally managed.close
  (Async.ofAsyncTask server).block
  IO.println "LeanAuth managed HTTPS JWKS loopback passed"

def main (arguments : List String) : IO Unit :=
  match arguments with
  | [root, cert, key] => run root cert key
  | _ => throw (IO.userError "expected public test trust root, server certificate and test key paths")
