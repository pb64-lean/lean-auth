import LeanAuth.Http
import HttpLean.Transport

namespace LeanAuth.HttpTransport

structure Config where
  policy : Policy
  jwksUrl : String
  cache : CacheConfig := {}
  timeoutMs : Nat := 5000
  trustAnchorsPEM : Option String := none

structure ManagedProvider where
  provider : Provider
  close : IO Unit

/-- Owned HTTPS JWKS client with normal certificate/hostname verification,
redirects disabled, 64KiB response bound and a finite per-request deadline. -/
def create (config : Config) : IO ManagedProvider := do
  unless config.policy.validate.isOk do throw (IO.userError "invalid authentication policy")
  if config.timeoutMs == 0 || config.timeoutMs > 30000 then
    throw (IO.userError "invalid authentication timeout")
  let .ok uri := HttpLean.Url.parseInitial config.jwksUrl
    | throw (IO.userError "invalid authentication endpoint")
  if uri.scheme != .https || config.jwksUrl.utf8ByteSize > 2048 then
    throw (IO.userError "invalid authentication endpoint")
  let client ← HttpLean.Transport.create {
    client := {
      maximumResponseBytes := 65536, maximumHeaderBytes := 16384
      maximumConnections := 1, maximumIdleConnections := 1
      timeoutMs := config.timeoutMs, redirects := .disabled }
    trustAnchorsPEM := config.trustAnchorsPEM }
  try
    let .ok fetch := Http.fetcher client config.jwksUrl
      | throw (IO.userError "invalid authentication endpoint")
    let provider ← Provider.create config.policy fetch config.cache
    return { provider, close := do provider.close; client.close }
  catch _ =>
    client.close
    throw (IO.userError "authentication initialization failed")

end LeanAuth.HttpTransport
