import Ledger.Leaves
import Ledger.Sha256
import Ledger.Render
/-! `ledger --selftest`: every kind A leaf against its Lean definition, plus known-answer tests.
The build fails if this fails. -/
namespace Ledger.Selftest

def hx (s : String) : ByteArray := (parseHex s.toUTF8 0 (s.length / 2)).getD .empty

/-- xorshift64* for reproducible pseudo-random inputs. -/
def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s >>> 12); let s := s ^^^ (s <<< 25); s ^^^ (s >>> 27)

def bytes (s : UInt64) (n : Nat) : ByteArray × UInt64 := Id.run do
  let mut s := s
  let mut o := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    s := next s
    o := o.push ((s * 0x2545F4914F6CDD1D) >>> 56).toUInt8
  return (o, s)

def check (name : String) (ok : Bool) : IO Bool := do
  if !ok then IO.eprintln s!"selftest FAIL: {name}"
  return ok

def run : IO UInt32 := do
  let mut ok := true
  -- Known answers: FIPS 197 C.1, GCM test case 4 (McGrew–Viega), SHA-256 "abc", RFC 4231 HMAC case 2
  ok := ok && (← check "aes fips197" (Gcm.encryptBlock (Gcm.expandKey (hx "000102030405060708090a0b0c0d0e0f"))
     (hx "00112233445566778899aabbccddeeff") == hx "69c4e0d86a7b0430d8cdb78070b4c55a"))
  let gk := hx "feffe9928665731c6d6a8f9467308308"; let gn := hx "cafebabefacedbaddecaf888"
  let ga := hx "feedfacedeadbeeffeedfacedeadbeefabaddad2"
  let gp := hx "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"
  ok := ok && (← check "gcm tc4" (Gcm.sealRef gk gn ga gp == hx "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47"))
  ok := ok && (← check "sha256 abc" (Sha256.hash "abc".toUTF8 == hx "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"))
  ok := ok && (← check "hmac rfc4231-2" (Sha256.hmac "Jefe".toUTF8 "what do ya want for nothing?".toUTF8 ==
     hx "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"))
  ok := ok && (← check "crc32c 123456789" (crc32cRef "123456789".toUTF8 0 9 0 == 0xE3069283))
  -- Differential: GCM leaf (OpenSSL) vs Lean reference on random packets, valid and corrupted.
  let mut s : UInt64 := 0x9E3779B97F4A7C15
  let mut n := 0
  for i in [0:300] do
    let (key, s1) := bytes s 16; let (nonce, s2) := bytes s1 12
    let (srno, s3) := bytes s2 8; let (pt, s4) := bytes s3 264
    s := s4
    let aad := (ByteArray.mk #[1]) ++ srno
    let mut pkt := aad ++ nonce ++ Gcm.sealRef key nonce aad pt
    if i % 3 == 1 then pkt := pkt.set! (21 + (i * 7) % 280) (pkt.get! (21 + (i * 7) % 280) ^^^ 1)
    if i % 3 == 2 then pkt := pkt.set! (i % 9) (pkt.get! (i % 9) ^^^ 0x40)
    let keys := (ByteArray.mk #[0, 0, 0]) ++ key
    let c := gcmOpenPkt keys 3 pkt 0
    let r := gcmOpenPktRef keys 3 pkt 0
    if c != r || (i % 3 == 0 && c != pt) || (i % 3 != 0 && c.size != 0) then
      ok := ok && (← check s!"gcm differential {i}" false)
    n := n + 1
  -- Differential: CRC32C leaf vs reference
  for i in [0:2000] do
    let (b, s1) := bytes s (i % 300)
    s := s1
    let off := if b.size > 0 then i % b.size else 0
    let len := b.size - off
    if crc32c b off.toUSize len.toUSize (i.toUInt32 * 7919) != crc32cRef b off.toUSize len.toUSize (i.toUInt32 * 7919) then
      ok := ok && (← check s!"crc32c differential {i}" false)
  -- Render: the scale check always reproduces the bits it accepted (C3 tested on random floats)
  for i in [0:20000] do
    s := next s
    let u := (s >>> 32).toUInt32
    let u := if i % 2 == 0 then (Float.toFloat32 (Float.ofInt ((s % 20000).toNat) / 100.0)).toBits else u
    match Render.findScale u 2 with
    | some (e, k) => if Render.decodeVal e k != u then ok := ok && (← check s!"scale {u}" false)
    | none => pure ()
  if ok then IO.println s!"selftest ok ({n} gcm packets, 2000 crc, 20000 render)"
  return if ok then 0 else 1

end Ledger.Selftest
