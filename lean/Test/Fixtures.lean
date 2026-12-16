import LeanAuth
import HaclStar.Hex
import HaclStar.P256
import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson
import Std.Async.DNS
import Std.Async.TCP

namespace Test.Fixtures
open LeanAuth Lean

def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw (IO.userError detail)

/-- The test certificate names localhost. Bind its first address so HTTPS
doesn't depend on fallback after a refused IPv4 or IPv6 connection. -/
def listenLocalhost (backlog : UInt32) : IO (Std.Async.TCP.Socket.Server × UInt16) := do
  let addresses ← (Std.Async.DNS.getAddrInfo "localhost" "0").block
  let listener ← Std.Async.TCP.Socket.Server.mk
  match (addresses[0]? : Option Std.Net.IPAddr) with
  | some (.v4 addr) =>
    check (addr.octets[0] == 127) "expected IPv4 loopback"
    listener.bind (.v4 { addr, port := 0 })
  | some (.v6 addr) =>
    check (addr == .ofParts 0 0 0 0 0 0 0 1) "expected IPv6 loopback"
    listener.bind (.v6 { addr, port := 0 })
  | none => throw (IO.userError "localhost lookup returned no addresses")
  listener.listen backlog
  return (listener, (← listener.getSockName).port)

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

-- OpenSSL RS256 boundary fixtures (public moduli, e = 65537, and compact JWTs).
-- Signed with openssl dgst -sha256 -sign over the same header.payload as rsaCredential.
def rsa4097Modulus := HaclStar.Hex.decode!
  "01aa736efeeda34f65bdad15e774bf828bd5c4e30f2c81b3a6b9a7a5fbe171bad1d166a8327341333aeb5515e8b7ef50\
    75df64b1510584049d3120d2c4e43f0c49d7f71aca982c31e650d5a0e6e72811aaf94b0eb5f8cd23c87cbe0cbc287fea\
    dfcbd39d0993b2f96f8e99743ec34b6cac56c756cd8d81a9b1b1ce3e95967af766d6dd70819def05c90fc8ed0674e197\
    5b6644208aa644bc60d73c81ddeed82117b278c7e465262d2f1520e712927b82d77fa737f216e363dc83b16af2e55eb3\
    162286b5a6ab79dd7deb7301c4e0adaaf2ee9850233cb23c65a6e2507c3d91ff6458079dde4bbc01376ac52052312305\
    3c1cd523c184800cab3826562ac412b5fc30cc5aae55c75d294dea80524e99bb55664f3879d1d9ff4b1ef58d55aab1d0\
    90c21d643d728338176b8ff490136b6034a0155d7372b2d89dcf7d6d88779263bb7c2401fd6799d568024430b14f8ce1\
    b3ad7e0d83f91e6cec12db5d0f0df872858a3652337b8c21c3309dccf3e4921ab0585ed0283ec70fa1e3129c83a69a34\
    348af73cd02315b2c5177b8c68df708328fc107b9b2730f3bb72de44a01a77ad1450a23450094fbb625cc9ec617227cf\
    f1539951baf9bb30d12e10fca1829d2a494d6e776662ebd89e9e817835e0bc690bc83e0d13803a6ce8914fe067a5cf6d\
    e6ef7c3d65fccd119df641661b9fb0dbc6f5de55e1cedfa94baf764bfd1d8f74e7"
def rsa4097Credential :=
  "eyJhbGciOiJSUzI1NiIsImtpZCI6InJzYSIsInR5cCI6ImF0K2p3dCJ9.eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGx\
    lIiwic3ViIjoiZXh0ZXJuYWwtdXNlciIsImF1ZCI6Im9yZGVycyIsImlhdCI6MTAwMCwiZXhwIjoyMDAwfQ.ADs3eT-z4xWY\
    UdU7FjOyXUBye4kp6OEUFNDA6u_3OZlTYflf_FMxixQKOI1ncUtV8pZ1EvC4PzKWSOcfXbDDwFEVYMTcIjZK43ZUqn6iyvzd\
    6pzcWLvzhTJgfj6EVH42q6YG4S-EKahhYmh_Q815bkvYpCm_d6vjPOu0AmmOJY4frec3Vl8456mt607f2OHrzntoOaxy6305\
    2raBfhfTbKAJAIH7BKzvoCtXNhexuBiJ6x4lPSHipt_2TikA2l1MFfP7RvN7R8pkCI4LoZd04vDrCCLPt6LnQRqOei1RSprg\
    ziYpNo_tuivaCYDPdzAfIg-cijs3BnIh4obqw8vxlkI29OF5X-EB4TzQpzuq18m94c6x6m09v5IiENg_kKTXgoHSbUlOWtb5\
    OKt3YRbBTrDe8m3w6OV2C09hNvMhA4FIg2uv_SA1VKac6RhMiEUbMYA0_qn5voj49fHQ9RqjIk2Ng72TfYTApd1VWK-tXsRM\
    JK0nwEx3jGG72sJc95B3LEr97ZmLE89XHwcLIlk8arL598T2p_gcBRqF4FgvY7-KljJHwS-v76gF4xcgUJa1Q-FbVYFGqltl\
    V5RmbzbgzanQRk_HyQKujXNMlF291wsXbSoX5-J0BLvQ8dtHlpxraSuD6OYm5KHvCT3HbVEAZuO2cqQ5s2gdyVpuUcV_TDnL"

def rsa8192Modulus := HaclStar.Hex.decode!
  "cdb106a87a0ba73da532b81a811f2c5372471cda843af16d75124354b6d3f27756e9e14eed071d5d1da4afc0b95dea06\
    21e95e7d72802b31f2efe90044c85dae7b5b71a663540ca724c5bfac6f75ff58a43e6f9a91ace1a5b31ce1af111d94fe\
    7323d5c3c6b9860decb4cff140cb39583da91fb9d3b22e1960d6b4eb0d071397e022f92014aa472fa092364979a974a1\
    715341e1d46919ef35117a0a3ded438599077fdaea76a3d7a0d7140e69b7b377d3bba500c8f529828b332dd996627193\
    2e53287bf36c7f8d72991ccf4dfad02527dc38c75364668aab540e0334c0d4c750a3de2a2414f469ef07ecc1673f457e\
    642c5c7b66b07ee65b95091d5556870eeac2da0b8d1e8118d239920b858931f4db0313e851297b092a8ee8f8fb812fc2\
    779611bd6baaa598b7fff94265faaf8cdac7e97872bde6922740e11054434b71c95f138abe453d55e10a288deecbd777\
    6aa0ff75f19e3093f45c3fdd7b4c1d607255bac135a998a5e0377fed29c085785d809d3c39b0fc3b2d5558e3af75ae98\
    bbed3ebc3d3646440caecc76ba677e47004b551c1eeaca2482be1631db3fe894e5117d30a715a4cdfdbc66af429c3c04\
    5d3d030427a409779285513d46d48ef0cd8ced14ae2546fc9b1385b5bc3af3f47997746b1fa9e7c16fd17abf2396e297\
    a6f1e3f7fad423b60e53c38f2248d7d4c4ea010d380eff5f90edb4c5c38fa97e6e9889dcf9ccd5bb0362aa0d436f3a65\
    920a3e80f0b58ae389297f04702e4010bc3ab3b6240f8806e866b59e9ae5874145190caf1e94b63328155d3294437e91\
    4f5beaeadbc9e8f52146da0400215626829ec3e904aca2a44c00e881d10a053ef0f04a1881c6a1459c26fefc9840d0a4\
    2af949f4cf1df2f5e7b444a8339ad98fb3b606bd8145b1731ceea28b42826f4fb624e046123806961f201fab75291372\
    fcc4d3e634ac51a9fa7c67361d4e2e754b1d8f162031a27f7e9ad9ca5246fb1cd5d00c26ac645675f8d1efb2961dbb81\
    cfdfb5537e848e6f5486b84d22ef7bc02d4d170d41f92e4433860d336bc01aaf282b874855264eeb41154956caff2ed2\
    3e96de0d1ca402beca3adf3c2ff1ac06419a3788c8452cdcf02da291adca8242826e95f27005cbf44d244a76eb7b4c99\
    1a936e9479fdf6d1daa0a248a5c5572d0b79e6d29bf4922ac881d5de2dc974a1a205da7f857f3392675b4a84e7276e5c\
    34bf4924680cd20eef4ada07c09bc64fe3166148d5bdf7b363504e5a5155beb742ad7ee5b9b415b3261b07998b117078\
    958dfb7f1a94bde925126cc83d94e49802d1b6109d548b762b918c6d8834f8c7091693f4b382a73782451482ca88a1bd\
    c1ed59d1505d40b523d108392f9a322d3761a76380e65d60a47190715699bf4d8bb2f63a5afdb2729b2bf9508c7db88d\
    e08e1f138e6f0b0ac8d6e14439b7d2b1"
def rsa8192Credential :=
  "eyJhbGciOiJSUzI1NiIsImtpZCI6InJzYSIsInR5cCI6ImF0K2p3dCJ9.eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGx\
    lIiwic3ViIjoiZXh0ZXJuYWwtdXNlciIsImF1ZCI6Im9yZGVycyIsImlhdCI6MTAwMCwiZXhwIjoyMDAwfQ.QHUMH02isMqJ\
    RmTbbGfvajpB1jf-MvE9aph6kHkwtO59b5tqN9Am3DRPce6JGqZ0NJimbVqU4i0D0zBxqe9bER-153GQ9ViQm7V2cllL6aJm\
    QzWQa2-_IAzOLj1PLgHPxbR-TQrugwMHPI_GMyKFFrlPEJq3OcKNPMQgQJcvwX-werRYVnX0uw1kfFQxKSPKYip8gzuqPLwu\
    QP4-ycECKRC4ZW4dZd0Qx1TLZLk_hGcbU7gNlnDSOnkiSu-TJ_XKg7aDBbK7PJVwUu1pNIPPYjEUZKiYBKiNtExvBNuFN-Tx\
    7rx1RjMkHn4HUej92WRADu85f6BKc_jXlsapZv7ftF-fV7_jiM-5Pcv3zJYgVOONyHcNJTHgDwXfQzfAb1z2qbKnbR9D1U7b\
    wnBh183JoJbpyEySlnKqMhOxNl1KzAb4YQzHs-IYDkbJxKuwJ1oUO3f1Zp_oIVda91KFNynYv87zNaDqpQ-KKaZNpP75x5Yb\
    cviXor9AIXNGkc8sRfzGDyDmGHAyB8n4nm27ejHaSygot5Fk7xMfJZXa3SDtZqo91GQMFqKCKLEhaM8WzhPT-_HPpYKAMf7S\
    qVapYOACbeA-hFVllfMfUT1XPbBeCUWb0jHCLQumurEn53OnmF59Jjz0Pp06uuhD4ZryeDg4Jq3WmzrX5-g1tyF96igWg8Pw\
    yCJ8kLOKIJ1SphQinPQdVs9uyEk6mocTOwzPnZQZeeA8PGo_c35kndbsOj7vHVnD16isv9HiqWwJV1H609bLl1l3Mw3558_a\
    z3323R8ERTq03I_165mcUoJvSkVemU1T1HPJIg61FFVlZ6vLb19ZPHgckFv93jy6kBzayM6h7Gvy8maMUPyzM80IWz9StXHW\
    vjCYbMGtGnKY_uupn22oOvoPBY-XUvAAWE9ocjEKruqq4dpCjuiYwLQZ0Z_ofovKVl7VSYVfZB7ZAilPuHXFLcGkDRErF_26\
    zzL5UeFV9gVH1GNlX4Mh11vLwNH3NacEWiiUUyCLoO_yuHLHKIr568y6p3WQCWeSLt1e8rJVj5OneIoPlbFLAECJ6fcH8aMl\
    1dLOmbWYCyqumH_860_UakUQF78rglln93KEapW90dzYc02lDkZ_wLl785sKSKidYGFnzZfoqoZ300pZQXACo-DASRVx7Egd\
    VPNmo_Ww8Yc0RrIX1W4tEG99tCoLvwuuclmArr-Dz8oDiy7v6KQxc6-vYXJMGNi51YkSYSvmH9fHcKHkSMdQIETC2FLl7Fb_\
    XdGMqkqYOXnC7qehjZOeDLpdUI0EZVAuV1UKITJoTW-qv47XBvJei1VKW3nYM3-sOnJcEvf2AAGqAdSUzQ_YtRA4uhkeAg3K\
    Myl6g8d7bA"

end Test.Fixtures
