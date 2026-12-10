import Ledger.Leaves
import Ledger.Sha256
import Ledger.Render
import Ledger.Codec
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

/-- Codec roundtrip on a generated stream. `kind` 0: 2-decimal random walk, 1: random float bits,
    2: specials and timestamp jumps, 3: 1-decimal walk with occasional rescales.
    Returns (ok, record bytes, readings, encode ns, decode ns). -/
def codecRun (kind : Nat) (n : Nat) (seed : UInt64) : IO (Bool × Nat × Nat × Nat × Nat) := do
  let mut s := seed
  let mut vals : Array Float := Array.replicate 64 50.0
  let mut st := Codec.emptyState
  let mut stream := ByteArray.empty
  let mut plains := ByteArray.empty
  let mut ts : Int64 := 1794728950
  let mut prev : Int64 := 0
  let mut encNs := 0
  for i in [0:n] do
    s := next s
    let step : Int64 := if kind == 2 && i % 7 == 3 then (s % 100000).toInt64 + 1 else if kind == 2 && i % 11 == 5 then 3 else 1
    ts := ts + step
    let mut pt := push64 (ByteArray.emptyWithCapacity 264) ts.toUInt64
    for c in [0:64] do
      s := next s
      let r := (s >>> 11).toFloat / 9007199254740992.0
      let u : UInt32 :=
        if kind == 1 then (s >>> 20).toUInt32
        else if kind == 2 && (i + c) % 13 == 0 then
          #[0x7fc00000, 0x80000000, 0x7f800000, 0xff800000, 1, 0x80000001, 0x00800000, 0x7f7fffff][(i + c) % 8]!
        else
          let v := vals[c]! + r - 0.5
          let scale := if kind == 3 then (if i % 50 == 0 then 1000.0 else 10.0) else 100.0
          (Float.toFloat32 ((v * scale).round / scale)).toBits
      if kind != 1 then vals := vals.set! c (vals[c]! + r - 0.5)
      pt := push32 pt u
    plains := plains ++ pt
    let t0 ← IO.monoNanosNow
    let (rec, st') := Codec.encodeRecord st 0 pt 0 prev
    let t1 ← IO.monoNanosNow
    encNs := encNs + (t1 - t0)
    st := st'; prev := ts
    stream := stream ++ rec
  -- decode the whole stream
  let t0 ← IO.monoNanosNow
  let mut dst := Codec.emptyState
  let mut pos := 0
  let mut dprev : Int64 := 0
  let mut out := ByteArray.empty
  let mut ok := true
  for _ in [0:n] do
    match Codec.decodeRecord stream pos dst 0 dprev out with
    | some (p, d', o', t) => pos := p; dst := d'; out := o'; dprev := t
    | none => ok := false
  let t1 ← IO.monoNanosNow
  if pos != 8 * stream.size then ok := false
  -- compare bits
  for i in [0:n] do
    if rd64 out (Codec.decSize * i) != rd64 plains (264 * i) then ok := false
    for c in [0:64] do
      let e := out.get! (Codec.decSize * i + 8 + 5*c)
      let v := rd32 out (Codec.decSize * i + 9 + 5*c)
      if Codec.colBits e v != rd32 plains (264 * i + 8 + 4*c) then ok := false
  if dst != st then ok := false   -- decoder ends in the encoder's state
  return (ok, stream.size, n, encNs, t1 - t0)

def codecAll : IO Bool := do
  let mut ok := true
  for kind in [0, 1, 2, 3] do
    let (good, bytes, n, enc, dec) ← codecRun kind 3000 (0x1234 + kind.toUInt64)
    IO.println s!"codec kind {kind}: {if good then "ok" else "FAIL"}  {(bytes.toFloat / n.toFloat)} B/reading, encode {enc / n} ns, decode {dec / n} ns"
    ok := ok && good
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
  ok := ok && (← codecAll)
  if ok then IO.println s!"selftest ok ({n} gcm packets, 2000 crc, 20000 render)"
  return if ok then 0 else 1

end Ledger.Selftest
