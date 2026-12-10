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

/-- Eight reflected CRC32C (Castagnoli) shift steps. -/
def crcShift (c : UInt32) : Nat → UInt32
  | 0 => c
  | k+1 => crcShift (if c &&& 1 != 0 then (c >>> 1) ^^^ 0x82F63B78 else c >>> 1) k

/-- Fold bytes `b[i, i+n)` into the running (inverted) CRC. -/
def crcLoop (b : ByteArray) (i : Nat) (c : UInt32) : (n : Nat) → UInt32
  | 0 => c
  | n+1 => crcLoop b (i+1) (crcShift (c ^^^ (b.get! i).toUInt32) 8) n

/-- CRC32C of `b[off, off+len)` continuing from `crc` (reference for the SSE4.2 leaf). -/
def crc32cRef (b : ByteArray) (off len : USize) (crc : UInt32) : UInt32 :=
  ~~~(crcLoop b off.toNat (~~~crc) len.toNat)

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
