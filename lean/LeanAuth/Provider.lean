import LeanAuth.Verify
import Std.Sync.Mutex
import Std.Time

namespace LeanAuth

structure CacheConfig where
  ttlSeconds : Nat := 300
  minimumRefreshSeconds : Nat := 30
  failureBackoffSeconds : Nat := 5
  negativeTtlSeconds : Nat := 60
  maximumNegativeEntries : Nat := 128
  /-- When true, skip unsupported public keys/encryption keys in public OIDC JWKS
  sets while still rejecting private key material and duplicate key IDs. -/
  lenientJwks : Bool := false

/-- Trusted fixed-endpoint fetch capability. The production HTTP adapter owns
body/deadline/redirect bounds; tokens never select or modify the endpoint. -/
abbrev FetchJwks := IO (Except Error String)

private structure CacheState where
  keys : Array VerificationKey := #[]
  expiresAt : Nat := 0
  refreshAfter : Nat := 0
  refreshing : Option (IO.Promise Bool × Nat) := none
  negative : Array (String × Nat) := #[]
  closed : Bool := false

structure Provider where
  private mk ::
  policy : Policy
  private config : CacheConfig
  private fetch : FetchJwks
  private nowSeconds : IO Nat
  private cacheSeconds : IO Nat
  private state : Std.Mutex CacheState

def unixSeconds : IO Nat := do
  return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

def Provider.create (policy : Policy) (fetch : FetchJwks) (config : CacheConfig := {})
    (nowSeconds : IO Nat := unixSeconds)
    (cacheSeconds : IO Nat := do return (← IO.monoMsNow) / 1000) : IO Provider := do
  unless policy.validate.isOk do throw (IO.userError "invalid authentication policy")
  if config.ttlSeconds == 0 || config.ttlSeconds > 3600 ||
      config.minimumRefreshSeconds == 0 || config.minimumRefreshSeconds > config.ttlSeconds ||
      config.failureBackoffSeconds == 0 || config.failureBackoffSeconds > 3600 || config.negativeTtlSeconds > 3600 ||
      config.maximumNegativeEntries > 1024 then
    throw (IO.userError "invalid authentication cache bounds")
  return ⟨policy, config, fetch, nowSeconds, cacheSeconds, ← Std.Mutex.new {}⟩

/-- Number of callers that have joined the current JWKS refresh, excluding its owner. -/
def Provider.waiterCount (provider : Provider) : IO Nat :=
  provider.state.atomically do
    return ((← get).refreshing.map Prod.snd).getD 0

private inductive Decision where
  | ready (keys : Array VerificationKey)
  | wait (signal : IO.Promise Bool)
  | refresh (signal : IO.Promise Bool)
  | reject (error : Error)

private def Provider.decide (provider : Provider) (keyId : String) (now : Nat) : IO Decision :=
  provider.state.atomically do
    let state ← get
    if state.closed then return .reject .unavailable
    if now < state.expiresAt && state.keys.any (·.keyId == keyId) then
      return .ready state.keys
    if state.negative.any (fun (id, expires) => id == keyId && now < expires) then
      return .reject .invalidKey
    if let some (signal, waiters) := state.refreshing then
      set { state with refreshing := some (signal, waiters + 1) }
      return .wait signal
    if now < state.refreshAfter then
      return .reject (if now < state.expiresAt then .invalidKey else .unavailable)
    let signal ← IO.Promise.new
    set { state with refreshing := some (signal, 0), refreshAfter := now + provider.config.minimumRefreshSeconds }
    return .refresh signal

private def Provider.refresh (provider : Provider) (signal : IO.Promise Bool) : IO Bool := do
  let result ← try
      match ← provider.fetch with
      | .error error => pure (.error error)
      | .ok text => pure (if provider.config.lenientJwks then parseJwksFiltered text else parseJwks text)
    catch _ => pure (.error Error.unavailable)
  let finished ← try pure (some (← provider.cacheSeconds)) catch _ => pure none
  let success ← provider.state.atomically do
    let state ← get
    if state.closed || finished.isNone then
      set { state with refreshing := none }
      return false
    let finished := finished.getD 0
    match result with
    | .ok keys =>
        set { state with
          keys
          expiresAt := finished + provider.config.ttlSeconds
          refreshAfter := finished + provider.config.minimumRefreshSeconds
          refreshing := none
          negative := #[] }
        return true
    | .error _ =>
        set { state with
          refreshAfter := max state.refreshAfter (finished + provider.config.failureBackoffSeconds)
          refreshing := none }
        return false
  signal.resolve success
  return success

private def Provider.rememberMissing (provider : Provider) (keyId : String) (now : Nat) : IO Unit :=
  provider.state.atomically do
    let state ← get
    if state.closed then return
    let live := state.negative.filter (fun (id, expires) => id != keyId && now < expires)
    let bounded := live.extract (live.size + 1 - provider.config.maximumNegativeEntries) live.size
    let negative := if provider.config.maximumNegativeEntries == 0 then #[] else
      bounded.push (keyId, now + provider.config.negativeTtlSeconds)
    set { state with negative }

private def Provider.afterRefresh (provider : Provider) (keyId : String) : IO (Except Error (Array VerificationKey)) := do
  let time ← provider.cacheSeconds
  let keys ← provider.state.atomically do
    let state ← get
    if state.closed || time ≥ state.expiresAt then return none
    return some state.keys
  let some keys := keys | return .error .unavailable
  if keys.any (·.keyId == keyId) then return .ok keys
  provider.rememberMissing keyId time
  return .error .invalidKey

/-- Authenticate once against one fixed issuer and a coalesced, bounded cache. -/
def Provider.authenticate (provider : Provider) (credential : String) : IO (Except Error Identity) := do
  try
    let token ← match parseToken credential with
      | .ok token => pure token
      | .error error => return .error error
    unless provider.policy.algorithms.contains token.header.algorithm do return .error .unsupportedAlgorithm
    unless provider.policy.acceptsTokenType token.header.tokenType do return .error .invalidHeader
    let now ← provider.nowSeconds
    if now > 253402300799 then return .error .invalidClaims
    let decision ← provider.decide token.header.keyId (← provider.cacheSeconds)
    let keys ← match decision with
      | .ready keys => pure (.ok keys)
      | .reject error => pure (.error error)
      | .refresh signal =>
          if !(← provider.refresh signal) then pure (.error .unavailable)
          else provider.afterRefresh token.header.keyId
      | .wait signal =>
          if !(← IO.wait signal.result?).getD false then pure (.error .unavailable)
          else provider.afterRefresh token.header.keyId
    match keys with
    | .error error => return .error error
    | .ok keys => return verify provider.policy keys (← provider.nowSeconds) credential
  catch _ => return .error .unavailable

def Provider.authenticateHeaders (provider : Provider) (headers : Array (String × String)) : IO (Except Error Identity) :=
  match bearer headers with
  | .error error => pure (.error error)
  | .ok credential => provider.authenticate credential

/-- Fence new authentication and wait for the exact in-progress refresh owner.
The fetch transport must honor its bounded-call contract. -/
def Provider.close (provider : Provider) : IO Unit := do
  let signal ← provider.state.atomically do
    let state ← get
    set { state with closed := true, keys := #[], negative := #[] }
    return state.refreshing.map Prod.fst
  if let some signal := signal then let _ ← IO.wait signal.result?; pure ()

end LeanAuth
