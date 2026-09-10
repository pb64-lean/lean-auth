# lean-auth

Public Apache-2.0 Lean authentication components. Keep policy and parsers
independent of HTTP or gRPC, and use reviewed existing crypto primitives.
Never expose token strings, key material or unverified claims in diagnostics.
Fail closed on duplicate keys, unknown critical headers, ambiguous credentials,
unsupported algorithms and invalid issuer/audience/time policy. Preserve the
original JWS signing bytes. No network lookup may originate from token headers.

Use bounded parsers and a mutex-protected JWKS cache. Do not hold locks across
network or user callbacks. Tests must cover adversarial inputs, actual signature
verification, refresh storms, rotation, timing boundaries and typed principal
mapping. Bazel is authoritative. Run build/test //..., parser Lake compatibility,
strict lock graph and git diff --check before committing. Optional integration
modules own their build roots and must not alter default dependency semantics.
