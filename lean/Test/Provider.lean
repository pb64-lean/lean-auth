import Test.Fixtures

open LeanAuth Test.Fixtures

def main : IO Unit := do
  let wall ← Std.Mutex.new (1000 : Nat)
  let monotonic ← Std.Mutex.new (0 : Nat)
  let calls ← Std.Mutex.new (0 : Nat)
  let document ← Std.Mutex.new (Except.ok jwks : Except Error String)
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let fetch : FetchJwks := do
    let count ← calls.atomically do modify (· + 1); get
    if count == 1 then
      entered.resolve ()
      let _ ← IO.wait release.result?
    document.atomically get
  let cache : CacheConfig := {
    ttlSeconds := 100, minimumRefreshSeconds := 10
    negativeTtlSeconds := 60, maximumNegativeEntries := 2 }
  let provider ← Provider.create policy fetch cache (wall.atomically get) (monotonic.atomically get)
  let owner ← IO.asTask (provider.authenticate sign)
  let _ ← IO.wait entered.result?
  let waiters ← (List.range 20).mapM fun _ => IO.asTask (provider.authenticate sign)
  release.resolve ()
  let .ok result ← IO.wait owner | throw (IO.userError "owner threw")
  check result.isOk "owner authenticated"
  for waiter in waiters do
    let .ok result ← IO.wait waiter | throw (IO.userError "waiter threw")
    check result.isOk "coalesced waiter authenticated"
  check ((← calls.atomically get) == 1) "concurrent refresh coalesced"
  for n in [0:100] do
    check (!(← provider.authenticate (sign claims ("missing-" ++ toString n))).isOk) "unknown kid denied"
  check ((← calls.atomically get) == 1) "unknown kid storm throttled"
  monotonic.atomically (set 10)
  check (!(← provider.authenticate (sign claims "missing")).isOk) "missing after successful refresh"
  check ((← calls.atomically get) == 2) "one permitted refresh"
  monotonic.atomically (set 20)
  check (!(← provider.authenticate (sign claims "missing")).isOk) "negative cache denies"
  check ((← calls.atomically get) == 2) "negative cache prevents refresh"
  document.atomically (set (Except.ok (jwks "rotated") : Except Error String))
  check ((← provider.authenticate (sign claims "rotated")).isOk) "rotation discovered by new kid"
  check ((← calls.atomically get) == 3) "rotation fetched once"
  check (!(← provider.authenticate sign).isOk) "removed key no longer accepted"
  -- Cache expiry uses monotonic time, unaffected by wall-clock changes.
  wall.atomically (set 999)
  check (!(← provider.authenticate (sign claims "rotated")).isOk) "wall clock still enforces claims"
  wall.atomically (set 1000)
  monotonic.atomically (set 120)
  document.atomically (set (Except.error Error.unavailable : Except Error String))
  check (!(← provider.authenticate (sign claims "rotated")).isOk) "expired keys fail closed on network failure"
  check ((← calls.atomically get) == 4) "failure fetched once"
  for _ in [0:20] do discard <| provider.authenticate (sign claims "rotated")
  check ((← calls.atomically get) == 4) "failure backoff bounded"
  provider.close
  check (!(← provider.authenticate (sign claims "rotated")).isOk) "closed admission fenced"
  check ((← calls.atomically get) == 4) "closed provider never fetches"
  let throwing ← Provider.create policy (throw (IO.userError "secret upstream response")) {} (pure 1000) (pure 0)
  check (!(← throwing.authenticate sign).isOk) "fetch exception redacted"
  throwing.close
  IO.println "LeanAuth JWKS concurrency and rotation tests passed"
