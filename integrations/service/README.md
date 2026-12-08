# Optional service integration

This Bazel module builds the HTTP and gRPC adapters on Lean 4.35.0 against the
enclosing `lean-auth` checkout. Its module manifest pins `rules_lean`,
`grpc-lean` v0.2.0 (including its protobuf modules), `http2-lean` and
`tls13-lean` to source archives. Git needs read access to the private
`pb64-lean/http-lean` repository to fetch its pinned commit.

From the `lean-auth` repository root, run the adapter tests and the HTTPS JWKS
loopback with the checked-in lockfile. Bazel supplies the loopback's certificates
and test key from the pinned TLS archive.

```sh
cd integrations/service
bazel test //... --lockfile_mode=error
```

Run `bash test.sh` from that directory to check the strict module graph before
running the same tests.

## Targets and imports

- `:http`, `LeanAuth.Http`: `fetcher` for borrowed bounded, no-redirect clients;
  `handler provider mapper (principal → handler)` authenticates before body use.
- `:transport`, `LeanAuth.HttpTransport`: `create` returns an owned provider and
  `close`; fixed HTTPS JWKS URL, 5s default/30s maximum deadline, 64KiB response,
  verified trust roots and no redirects. Close the managed handle, not only its
  provider, to retire the connection pool.
- `:grpc`, `LeanAuth.Grpc`: `authorizer provider mapper select` installs with
  `registry.withRequestHeaderAuthorizer`. `select entry principal` returns the
  exact shape-indexed handler that captures the principal. Rejection happens
  at END_HEADERS before DATA. Unknown/missing tokens receive UNAUTHENTICATED;
  a verified identity denied by mapping/selection receives PERMISSION_DENIED.

Both adapters reject repeated Authorization headers and suppress authentication
details in public responses. Principal mapping is trusted application code;
never derive local IDs by unchecked conversion or hashing an external subject.
The native TLS transport inherits the HTTP library's documented cooperative
DNS/connect cancellation limits; use admission limits and OS/network policy.
