import Ledger.Gcm
/-! C leaves. Kind A (`@[extern]` on a Lean definition): the kernel and the proofs see the Lean
body, the binary runs the C in `c/leaves.c`, and `ledger --selftest` compares the two.
Kind B (`opaque`): trusted effects with no Lean body. -/
namespace Ledger

/-- GCM-open the 301-byte packet at `b[off, off+301)` with the 16-byte key at `keys[koff..]`.
    AAD = packet bytes 0..9, nonce = 9..21, ciphertext‖tag = 21..301. Returns the 264-byte
    plaintext, or an empty array if the tag does not verify. -/
def gcmOpenPktRef (keys : ByteArray) (koff : USize) (b : ByteArray) (off : USize) : ByteArray :=
  let k := keys.extract koff.toNat (koff.toNat + 16)
  let o := off.toNat
  match Gcm.openRef k (b.extract (o+9) (o+21)) (b.extract o (o+9)) (b.extract (o+21) (o+301)) with
  | some p => p
  | none => .empty

@[extern "lg_gcm_open_pkt"]
def gcmOpenPkt (keys : @& ByteArray) (koff : USize) (b : @& ByteArray) (off : USize) : ByteArray :=
  gcmOpenPktRef keys koff b off

/-- CRC-32C (Castagnoli, reflected 0x82F63B78) of `b[off, off+len)`, continuing from `crc`. -/
def crc32cRef (b : ByteArray) (off len : USize) (crc : UInt32) : UInt32 := Id.run do
  let mut c := ~~~crc
  for i in [off.toNat:off.toNat + len.toNat] do
    c := c ^^^ (b.get! i).toUInt32
    for _ in [0:8] do
      c := if c &&& 1 != 0 then (c >>> 1) ^^^ 0x82F63B78 else c >>> 1
  return ~~~c

@[extern "lg_crc32c"]
def crc32c (b : @& ByteArray) (off len : USize) (crc : UInt32) : UInt32 := crc32cRef b off len crc

/-- scrypt(N=2^14, r=8, p=1) → 32 bytes (OpenSSL `EVP_PBE_scrypt`). Kind B: trusted. -/
@[extern "lg_scrypt"]
opaque scrypt (pw salt : @& ByteArray) : ByteArray

/-- Fill from getrandom. -/
@[extern "lg_random"]
opaque randomBytes (n : USize) : IO ByteArray

/-- pread from pages.dat (kind B shim in c/uring.c). -/
@[extern "lg_pages_pread"]
opaque pagesPread (off len : UInt64) : IO ByteArray

/-- truncate(2) (kind B shim). -/
@[extern "lg_truncate"]
opaque truncateFile (path : @& String) (len : UInt64) : IO Unit

/-- Wall clock, Unix seconds (kind B shim). -/
@[extern "lg_unix_now"]
opaque unixNow : BaseIO UInt64

end Ledger
