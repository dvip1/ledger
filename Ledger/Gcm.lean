import Ledger.Bytes
/-! Reference AES-128 (FIPS 197) and GCM (NIST SP 800-38D, 96-bit IV) in pure Lean.

This is the *specification* that the OpenSSL leaf `lg_gcm_open` is tested against (NIST vectors +
random differential self-test, `ledger --selftest`). It is slow (bitwise GF(2^128) multiply) and
never runs on the request path. -/
namespace Ledger.Gcm

/-- Multiply by x in GF(2^8) with the AES polynomial x^8+x^4+x^3+x+1. -/
def xtime (a : UInt8) : UInt8 := (a <<< 1) ^^^ (if a &&& 0x80 != 0 then 0x1b else 0)

/-- GF(2^8) multiplication (Russian peasant, 8 steps). -/
def gmul (a b : UInt8) : UInt8 := Id.run do
  let mut p : UInt8 := 0
  let mut a := a
  let mut b := b
  for _ in [0:8] do
    if b &&& 1 != 0 then p := p ^^^ a
    a := xtime a
    b := b >>> 1
  return p

/-- Multiplicative inverse in GF(2^8) (a^254), with inv 0 = 0. -/
def ginv (a : UInt8) : UInt8 := Id.run do
  let mut r : UInt8 := 1
  for _ in [0:254] do r := gmul r a
  return if a == 0 then 0 else r

def rotl8 (x : UInt8) (n : UInt8) : UInt8 := (x <<< n) ||| (x >>> (8 - n))

/-- FIPS 197 §5.1.1: S-box = affine transform of the inverse. -/
def sboxFn (a : UInt8) : UInt8 :=
  let b := ginv a
  b ^^^ rotl8 b 1 ^^^ rotl8 b 2 ^^^ rotl8 b 3 ^^^ rotl8 b 4 ^^^ 0x63

def sbox : ByteArray := Id.run do
  let mut t := ByteArray.emptyWithCapacity 256
  for i in [0:256] do t := t.push (sboxFn i.toUInt8)
  return t

@[inline] def sub (a : UInt8) : UInt8 := sbox.get! a.toNat

/-- Key expansion: 176 bytes of round keys (FIPS 197 §5.2). -/
def expandKey (key : ByteArray) : ByteArray := Id.run do
  let mut w := key.extract 0 16
  let mut rcon : UInt8 := 1
  for i in [4:44] do
    let p := 4 * (i - 1)
    let mut t0 := w.get! p; let mut t1 := w.get! (p+1)
    let mut t2 := w.get! (p+2); let mut t3 := w.get! (p+3)
    if i % 4 == 0 then
      let (a0, a1, a2, a3) := (sub t1, sub t2, sub t3, sub t0)
      t0 := a0 ^^^ rcon; t1 := a1; t2 := a2; t3 := a3
      rcon := xtime rcon
    let q := 4 * (i - 4)
    w := w.push (w.get! q ^^^ t0)
    w := w.push (w.get! (q+1) ^^^ t1)
    w := w.push (w.get! (q+2) ^^^ t2)
    w := w.push (w.get! (q+3) ^^^ t3)
  return w

def addRoundKey (s : ByteArray) (rk : ByteArray) (r : Nat) : ByteArray := Id.run do
  let mut s := s
  for i in [0:16] do s := s.set! i (s.get! i ^^^ rk.get! (16*r + i))
  return s

def subBytes (s : ByteArray) : ByteArray := Id.run do
  let mut s := s
  for i in [0:16] do s := s.set! i (sub (s.get! i))
  return s

/-- State is column-major: byte `4c + r` is row r, column c. Row r rotates left by r. -/
def shiftRows (s : ByteArray) : ByteArray := Id.run do
  let mut o := s
  for c in [0:4] do
    for r in [0:4] do
      o := o.set! (4*c + r) (s.get! (4*((c + r) % 4) + r))
  return o

def mixColumns (s : ByteArray) : ByteArray := Id.run do
  let mut o := s
  for c in [0:4] do
    let a0 := s.get! (4*c); let a1 := s.get! (4*c+1); let a2 := s.get! (4*c+2); let a3 := s.get! (4*c+3)
    o := o.set! (4*c)   (gmul a0 2 ^^^ gmul a1 3 ^^^ a2 ^^^ a3)
    o := o.set! (4*c+1) (a0 ^^^ gmul a1 2 ^^^ gmul a2 3 ^^^ a3)
    o := o.set! (4*c+2) (a0 ^^^ a1 ^^^ gmul a2 2 ^^^ gmul a3 3)
    o := o.set! (4*c+3) (gmul a0 3 ^^^ a1 ^^^ a2 ^^^ gmul a3 2)
  return o

/-- AES-128 block encryption with expanded key `rk`. -/
def encryptBlock (rk : ByteArray) (blk : ByteArray) : ByteArray := Id.run do
  let mut s := addRoundKey (blk.extract 0 16) rk 0
  for r in [1:10] do
    s := addRoundKey (mixColumns (shiftRows (subBytes s))) rk r
  return addRoundKey (shiftRows (subBytes s)) rk 10

/-! GF(2^128) for GHASH. A block is (hi, lo), big-endian halves. -/
structure Blk where
  hi : UInt64
  lo : UInt64
  deriving BEq, Inhabited

def be64 (b : ByteArray) (o : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [0:8] do v := (v <<< 8) ||| (b.get! (o+i)).toUInt64
  return v

def blkOf (b : ByteArray) (o : Nat) : Blk := ⟨be64 b o, be64 b (o+8)⟩

def pushBe64 (b : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut b := b
  for i in [0:8] do b := b.push (v >>> (56 - 8*i).toUInt64).toUInt8
  return b

def blkBytes (x : Blk) : ByteArray := pushBe64 (pushBe64 (.emptyWithCapacity 16) x.hi) x.lo

def xorB (x y : Blk) : Blk := ⟨x.hi ^^^ y.hi, x.lo ^^^ y.lo⟩

/-- SP 800-38D Algorithm 1. -/
def gfmul (x y : Blk) : Blk := Id.run do
  let mut z : Blk := ⟨0, 0⟩
  let mut v := y
  for i in [0:128] do
    let bit := if i < 64 then (x.hi >>> (63 - i).toUInt64) &&& 1 else (x.lo >>> (127 - i).toUInt64) &&& 1
    if bit == 1 then z := xorB z v
    let lsb := v.lo &&& 1
    v := ⟨v.hi >>> 1, (v.lo >>> 1) ||| (v.hi <<< 63)⟩
    if lsb == 1 then v := ⟨v.hi ^^^ 0xE100000000000000, v.lo⟩
  return z

/-- GHASH over `data` zero-padded to 16-byte blocks, continuing from `y`. -/
def ghashPad (h : Blk) (y : Blk) (data : ByteArray) : Blk := Id.run do
  let mut y := y
  let n := (data.size + 15) / 16
  for i in [0:n] do
    let mut blk := ByteArray.emptyWithCapacity 16
    for j in [0:16] do
      blk := blk.push (if 16*i + j < data.size then data.get! (16*i + j) else 0)
    y := gfmul (xorB y (blkOf blk 0)) h
  return y

/-- 32-bit increment of the counter block's last 4 bytes. -/
def ctrBlock (nonce : ByteArray) (ctr : UInt32) : ByteArray :=
  let b := nonce.extract 0 12
  (((b.push (ctr >>> 24).toUInt8).push (ctr >>> 16).toUInt8).push (ctr >>> 8).toUInt8).push ctr.toUInt8

/-- CTR keystream XOR starting at counter 2 (GCTR with inc32(J0)). -/
def gctr (rk nonce data : ByteArray) : ByteArray := Id.run do
  let mut o := ByteArray.emptyWithCapacity data.size
  let n := (data.size + 15) / 16
  for i in [0:n] do
    let ks := encryptBlock rk (ctrBlock nonce (i + 2).toUInt32)
    for j in [0:16] do
      if 16*i + j < data.size then o := o.push (data.get! (16*i + j) ^^^ ks.get! j)
  return o

def tagOf (rk nonce aad ct : ByteArray) : ByteArray :=
  let h := blkOf (encryptBlock rk (ByteArray.mk (Array.replicate 16 0))) 0
  let y := ghashPad h ⟨0, 0⟩ aad
  let y := ghashPad h y ct
  let lens : Blk := ⟨(aad.size * 8).toUInt64, (ct.size * 8).toUInt64⟩
  let s := gfmul (xorB y lens) h
  let ek := encryptBlock rk (ctrBlock nonce 1)
  let sb := blkBytes s
  ByteArray.mk ((List.range 16).map (fun j => sb.get! j ^^^ ek.get! j)).toArray

/-- Seal: ciphertext ‖ 16-byte tag. -/
def sealRef (key nonce aad pt : ByteArray) : ByteArray :=
  let rk := expandKey key
  let ct := gctr rk nonce pt
  ct ++ tagOf rk nonce aad ct

/-- Open `ctTag` (ciphertext ‖ tag). `none` if the tag does not verify. -/
def openRef (key nonce aad ctTag : ByteArray) : Option ByteArray :=
  if ctTag.size < 16 || key.size != 16 || nonce.size != 12 then none else
  let rk := expandKey key
  let ct := ctTag.extract 0 (ctTag.size - 16)
  let tag := ctTag.extract (ctTag.size - 16) ctTag.size
  if tagOf rk nonce aad ct == tag then some (gctr rk nonce ct) else none

end Ledger.Gcm
