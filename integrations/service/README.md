# Optional service integration

This separately rooted Bazel module uses portable sibling source overrides.
Core lean-auth has no dependency on unpublished HTTP code. Run from the suite:

```sh
bash lean-auth/integrations/service/test.sh
```

The runner prints exact checkout roots, HEADs and dirty status, overrides every
relevant sibling explicitly, checks the strict lock graph, tests all adapters,
and runs a real HTTPS JWKS loopback using the TLS repository's public test
fixtures. This source profile is not a published immutable dependency graph.

Targets/imports:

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
