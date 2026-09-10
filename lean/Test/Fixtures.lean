import LeanAuth
import HaclStar.Hex
import HaclStar.P256
import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson

namespace Test.Fixtures
open LeanAuth Lean

def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw (IO.userError detail)

def json (fields : List (String × Lean.Json)) : Lean.Json := Lean.Json.mkObj fields

def seed := HaclStar.Hex.decode! "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
def publicKey := HaclStar.Hex.decode! "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"

def jwk (kid : String := "key") (algorithm : String := "Ed25519") : Lean.Json := json [
  ("kty", .str "OKP"), ("crv", .str "Ed25519"), ("kid", .str kid),
  ("alg", .str algorithm), ("use", .str "sig"), ("key_ops", .arr #[.str "verify"]),
  ("x", .str (Base64Url.encode publicKey))]

def jwks (kid : String := "key") : String := (json [("keys", .arr #[jwk kid])]).compress
def policy : Policy := { issuer := "https://issuer.example", audience := "orders", clockSkewSeconds := 0 }
def claims (issued : Nat := 1000) (expires : Nat := 2000) : Lean.Json := json [
  ("iss", .str policy.issuer), ("sub", .str "external-user"), ("aud", .str policy.audience),
  ("iat", toJson issued), ("exp", toJson expires)]

def sign (payload : Lean.Json := claims) (kid : String := "key")
    (algorithm : String := "Ed25519") (typ : String := "at+jwt") : String := Id.run do
  let header := json [("alg", .str algorithm), ("kid", .str kid), ("typ", .str typ)]
  let input := Base64Url.encode header.compress.toUTF8 ++ "." ++ Base64Url.encode payload.compress.toUTF8
  return input ++ "." ++ Base64Url.encode (HaclStar.Signature.ed25519Sign seed input.toUTF8)

def replace (object : Lean.Json) (key : String) (value : Lean.Json) : Lean.Json :=
  json ((object.getObj?.toOption.map (·.toList)).getD [] |>.filter (·.1 != key) |>.concat (key, value))

/-- Public-only independent OpenSSL 3 RSA-2048 fixture; no private key is shipped. -/
def rsaModulus := HaclStar.Hex.decode! "b8503d0521692b125753bdaf0f9a6ae8fd441d147a9a022aa737d04033a2dcb0106b067e9236e0813705ce2e9fee5239ddc905dd2c3df05a545abc54b5c42594ab235dfafac82ca4a81af910337f313176aaa9b3e2e0f753717c56f8c51ac846ee5000f1490dfe96696482903d4ffc9503b0d0c3b6ff0cf3e280c8f5b366047c7cf0ea2b89912f31787628e0fc05e5c4bc86109e5a81177dfd9f23168dfd649d153ca7400fddf8b54ac3dad943e91e3aaace128543c16eeed2ef43198ae2e2f8f77cd5361915646bae24461c482903720b6fd51224d1fed57106ca4c6d1033c062981dbeae799d21889aaf9aa4ab78ef210b889e7b8baed7db8e9ee752aa3a25"
def rsaCredential := "eyJhbGciOiJSUzI1NiIsImtpZCI6InJzYSIsInR5cCI6ImF0K2p3dCJ9.eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwic3ViIjoiZXh0ZXJuYWwtdXNlciIsImF1ZCI6Im9yZGVycyIsImlhdCI6MTAwMCwiZXhwIjoyMDAwfQ.t-8SZm7jKFniYxqzm9Rq2SSCiJUXOBcZhORopxqnpmaKTm18UVfar0C0J3FPOKt25QEj3Ns8QoEVgmJXwAGyBl3ZQLaNEjjslBirWrBXOzEy9YjQ_tVIGfYxipSWxPC7WS4Vg-4ATkcZieyLkyOAXEgOt4HPWnU7ILiBetH2IVQugexjAQ3guph86T_fArJPsFQuP2wsV-SpocsJedz8mp-WrI6rbYiV8GIUB1ZuyEPlOI3RTa8jK9ecdH2k14YDEyS_pobeShWP-QU6DEe1XmbtwTtKSbfQ3v6Dzd6SgEBaP0S-SvraFwzzc3897LlqqxsC5XWDJ1OFy5xCoN5mFg"

end Test.Fixtures
