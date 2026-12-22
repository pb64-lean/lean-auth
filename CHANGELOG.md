# Changelog

## 0.1.0 (unreleased)

Strict bounded JWT/JWS/JWKS parsers, RS256/ES256/Ed25519 verification, explicit
issuer/audience/purpose/time policy, redacted errors and a mutex-protected
coalesced JWKS provider. Includes an OAuth 2.0/OIDC client layer (PKCE, ID-token
verification, coalesced token refresh, ChaCha20-Poly1305 token encryption and
managed HTTPS transport), PBKDF2-HMAC-SHA256 password hashing, web auth helpers
(Basic Auth, cookies, CSRF) and optional HTTP/gRPC typed principal adapters with
deterministic tests and a TLS loopback consumer.
