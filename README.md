# lean-auth

Bounded JWT/JWS verification, OAuth 2.0/OIDC client flows, password hashing, web
auth primitives and service identity adapters for Lean. The core policy, strict
parser, signature verifier and coalesced JWKS cache are independent of
HTTP/gRPC. Bazel uses immutable existing TLS13/HACL* and build-rule archives.

```lean
import LeanAuth

def authenticate (publicJwks credential : String) (now : Nat) := do
  let keys ← LeanAuth.parseJwks publicJwks
  LeanAuth.verify {
    issuer := "https://issuer.example"
    audience := "orders"
    algorithms := #[.ed25519]
  } keys now credential
```

## Supported profile

Compact signed JWTs using RS256 (RSA 2048–8192), ES256 (P-256) and fully-specified
Ed25519. Legacy `EdDSA` requires both an explicitly bound JWK and policy opt-in.
HACL* verifies ECDSA and Ed25519 signatures. `TLS13.X509.RSA.verify` enforces
canonical PKCS#1 v1.5 SHA-256 padding. Original compact signing bytes are preserved.

Both JWKS admission and `verifyJwsSignature` check the public key before use.
P-256 requires a finite point on the curve with in-range coordinates.
Ed25519 requires a canonical encoding that decodes to a curve point and
rejects the identity and all other points of order dividing eight.

Password salts, PKCE verifiers, OAuth state, OIDC nonces and token encryption
salts use the OS CSPRNG through `HaclStar.Random`. Entropy failures propagate
as I/O errors. For policy-valid passwords, missing and malformed hashes run
PBKDF2 at the configured cost and the same full-width constant-time comparison
as valid records. Historical hashes retain their recorded iteration counts,
which can affect timing. Rehash them after successful authentication.

Every policy fixes issuer, audience, algorithms and token purpose (`at+jwt` by
default). `iss`, nonempty `sub`, `aud`, integral `iat` and `exp` are mandatory;
`nbf` is enforced when present. Lifetime and clock skew are bounded. Applications
map verified issuer+subject to their own principal explicitly. JWT verification
implies no `UInt64` coercion, session issuance, JWE, HMAC, token introspection or
authorization policy engine.

The strict profile rejects duplicate JSON keys (including escaped aliases),
unpaired surrogate escapes and noncanonical base64url. It bounds JSON nesting
and numbers. Protected headers allow only `alg`, `kid` and `typ`, excluding
`crit`, `b64`, embedded keys and token-controlled `jku`/`x5u` endpoints.
JWKs must be public-only, have unique nonempty IDs,
compatible key type/curve/algorithm and optional
`use=sig`/`key_ops=[verify]`. A malformed or unusable JWK rejects the entire set;
mixed encryption/signature sets must be filtered by a trusted issuer publisher.

Bounds: token 32KiB, protected header 4KiB, claims 16KiB, JWKS 64KiB/32 keys,
JSON depth 16, 128 object members, 1024 array elements, 64-character numbers,
exponents at most 1000, subject 1024 bytes, key ID 128 bytes. Numeric dates are
bounded through year 9999. Error values retain neither tokens nor peer text.

## Verified contract

`verify_success` proves that successful authentication satisfies issuer,
audience, purpose, subject bounds and numeric-date policy, including optional
`nbf`. It identifies exactly one matching key, an allowed and matching algorithm,
and signature-checker acceptance of the original encoded `header.payload` bytes.
The returned claims are the parsed token's claims. `parseToken_signingInput`
establishes byte preservation. These proofs treat parsing and cryptographic
checkers as computational boundaries; cryptographic security and parser
correctness require separate assurance. `//lean:verification_assurance` checks
the theorem types, axiom closure and compiled-module inventories.

## Cached provider

`Provider.create policy fixedEndpointFetcher cache wallClock monotonicClock`
owns a mutex-protected cache. The first caller owns one refresh; concurrent
callers await that same retained promise. Defaults: 300s freshness, 30s minimum
refresh interval, 5s failure backoff, 60s bounded negative caching (128 entries).
Unknown IDs cannot cause unbounded fetch storms. Successful refresh replaces
the whole set, including removals; failures never extend expired keys. Valid
cached keys remain available during an unrelated refresh. Token dates use wall
time; cache expiry/backoff use monotonic time. No lock is held over I/O or user
callbacks. `close` fences admission and joins the in-flight fetch owner.

Custom fetchers are trusted, fixed-endpoint capabilities and must enforce
bounded calls. The [optional service module](integrations/service/README.md)
supplies an actual managed HTTPS client (certificate/hostname verification,
redirects disabled, 64KiB body and finite timeout), HTTP handler principal
capture and gRPC END_HEADERS authorization before request DATA processing.

## OAuth 2.0 / OpenID Connect client

`LeanAuth.OAuth` (`//:oauth`, also re-exported by `//:lean_auth`) adds a
transport-independent OAuth 2.0 / OIDC client layer:

- **Authorization Code + PKCE (`S256`)**: CSPRNG `state`, `nonce`, and 256-bit
  PKCE verifiers (`Pkce.generate`, `startAuthorization`), open-redirect
  sanitization (`sanitizeReturnTo`), constant-time callback validation
  (`validateCallback`, proven by `validateCallback_success`), and GCP Web Client
  JSON / Google preset support (`ProviderConfig.google`,
  `ProviderConfig.parseGoogleClientJson`).
- **OIDC ID-token verification** uses `verifyIdToken` to combine `LeanAuth.verify`
  (with `typ: "JWT"` or omitted `typ` and optional `parseJwksFiltered` for
  public OIDC JWKS sets) with nonce, audience, authorized-party and optional
  hosted-domain checks. The client ID must occur in `aud`. Every other audience
  must appear in `ProviderConfig.trustedAudiences` (empty by default). Multiple
  audiences require `azp`, which must equal the client ID whenever present.
  `verifyIdToken_success` proves these checks. `//lean:verification_assurance`
  also pins `verifyIdToken_payload`, which ties the verified audience, authorized
  party and hosted domain to the decoded `aud`, `azp` and `hd` fields.
- **Client authentication** uses the same method for code exchange, refresh
  and RFC 7009 revocation. The default `.clientSecretPost` sends credentials
  in the HTTPS form body for providers supporting that method. Select
  `clientAuthMethod := .clientSecretBasic` for HTTP Basic. Custom transports
  must implement `postFormBasic` to use it. An empty secret selects public
  client behavior and sends only the client ID for identification.
  Code exchange and refresh compute `expiresAt?` from the response receipt
  time and `expires_in`. `RefreshManager` coalesces concurrent refreshes per grant.
- **Token encryption at rest** uses a dedicated, uniformly random 32-byte
  master key. `TokenCipher.encrypt` writes `v2.<salt>.<ciphertext-and-tag>`
  with unpadded base64url fields. HKDF-Expand-SHA256 derives a 32-byte key
  using the master key as PRK and the UTF-8 label
  `lean-auth/TokenCipher/v2/ChaCha20-Poly1305` followed by a fresh 32-byte salt
  as info. Each derived key encrypts one message with ChaCha20-Poly1305,
  a 12-byte zero nonce and caller-supplied AAD. `decrypt` also accepts existing
  v1 envelopes. Re-encrypt them on the next write.
- **Managed HTTPS transport (`//:oauth_http`, `LeanAuth.OAuth.Http`)**: wires
  `OAuthClient` and OIDC Discovery (`/.well-known/openid-configuration`) to
  `HttpLean.Transport` (TLS 1.3 via `tls13-lean`, redirects disabled, 64 KiB
  response cap, finite deadlines). Discovery requires an exact issuer match,
  including any trailing slash. A supplied `revocation_endpoint` must be an
  HTTPS URL string. Authorization endpoints may include a query but must
  omit fragments.

## Password hashing and web auth primitives

- **Password hashing (`//:password`, `LeanAuth.Password`)**: versioned
  PBKDF2-HMAC-SHA256 (`pbkdf2-sha256-<iterations>$<salt>$<key>`) backed by
  `HaclStar.Pbkdf2` and constant-time comparison. `Password.verify_eq_true`
  proves that acceptance implies policy satisfaction, valid hash parsing and
  matching derived digest.
- **Web auth helpers (`//:web_auth`, `LeanAuth.WebAuth`)**: canonical padded
  Base64, HTTP Basic Auth parsing, `Cookie` parsing and `Set-Cookie`
  serialization, and constant-time CSRF validation (`Csrf.validateToken_eq_true`).

## Build and test

```sh
bazel build //... --jobs=4
bazel test //... --jobs=4
bazel mod graph --lockfile_mode=error
lake build auth_parser_test
.lake/build/bin/auth_parser_test
```

Bazel and Lake use Lean 4.35.0. Bazel is authoritative for native crypto.
Both Bazel roots pin [`tls13-lean` at `025ec49`](https://github.com/pb64-lean/tls13-lean/commit/025ec49c68e3a6ef5f1745d3e3e52258b44a54c7)
and [`http-lean` at `e3e5da9`](https://github.com/pb64-lean/http-lean/commit/e3e5da90a74cfe741142a93526646bbeaf4916d1).
Lake builds the standalone pure parser. Both Bazel roots and Lake pin
[`lean-common-utils` at `1127e34`](https://github.com/pb64-lean/lean-common-utils/commit/1127e3438dcabe2920224714008a75466d5ea123).
Tests cover actual RSA/OpenSSL, HACL* ES256/Ed25519, adversarial parsing/claims,
concurrent refresh, rotation, backoff and deterministic clocks.

The separately rooted service integration exercises HTTP/gRPC principal mapping
and a real TLS JWKS server on Lean 4.35.0. It builds against this checkout and
pinned upstream archives. See the [service build and test instructions](integrations/service/README.md).

Design references: [JWT best practices (RFC 8725)](https://www.rfc-editor.org/rfc/rfc8725.html),
[JWS (RFC 7515)](https://www.rfc-editor.org/rfc/rfc7515.html),
[JWK (RFC 7517)](https://www.rfc-editor.org/rfc/rfc7517.html),
[fully-specified algorithms (RFC 9864)](https://www.rfc-editor.org/rfc/rfc9864.html).
This implementation is not an independent security audit or a certification;
deployment still requires trusted issuers, protected signing keys, correct
principal mapping, transport access controls and application authorization.
