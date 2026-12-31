module

public import Init.Data.BitVec.Lemmas

@[expose] public section
namespace SnappyAsm.Spec

theorem byte_zeroExtend (b : UInt8) : BitVec.ofNat 64 b.toNat = b.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- Three-byte unsigned little-endian interpretation, without sign extension. -/
def readU24 (a b c : UInt8) : BitVec 64 :=
  (c.toBitVec ++ b.toBitVec ++ a.toBitVec).zeroExtend 64

def byteAt (v : BitVec 64) (shift : Nat) : UInt8 :=
  ⟨(v >>> shift).extractLsb' 0 8⟩

/-- Out-of-range inputs are rejected rather than truncated. -/
def writeU24 (v : BitVec 64) : Option (List UInt8) :=
  if v.toNat < 2 ^ 24 then some [byteAt v 0, byteAt v 8, byteAt v 16] else none

theorem readU24_bound (a b c : UInt8) : (readU24 a b c).toNat < 2 ^ 24 := by
  simpa only [readU24, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 64)] using
    (c.toBitVec ++ b.toBitVec ++ a.toBitVec).isLt

theorem u24_roundtrip (v : BitVec 64) (h : v.toNat < 2 ^ 24) :
    readU24 (byteAt v 0) (byteAt v 8) (byteAt v 16) = v := by
  have pieces : readU24 (byteAt v 0) (byteAt v 8) (byteAt v 16) =
      (v.setWidth 24).setWidth 64 := by
    unfold readU24 byteAt
    apply congrArg (BitVec.setWidth 64)
    dsimp only
    ext i hi
    rw [BitVec.getElem_append]
    by_cases h8 : i < 8
    · simp [h8]
    · simp only [h8, ↓reduceDIte]
      rw [BitVec.getElem_append]
      by_cases h16 : i < 16
      · simp [show i - 8 < 8 by omega,
          show 8 + (i - 8) = i by omega]
      · simp [show ¬i - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
  rw [pieces]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt v.isLt]

/-- Reflected CRC-32C (Castagnoli), with the least significant bit processed first. -/
def crcBit (crc : BitVec 32) : BitVec 32 :=
  if crc &&& 1#32 = 0 then crc >>> 1 else (crc >>> 1) ^^^ 0x82f63b78#32

def crcBits : Nat → BitVec 32 → BitVec 32
  | 0, crc => crc
  | n + 1, crc => crcBits n (crcBit crc)

def crcByte (crc : BitVec 32) (b : UInt8) : BitVec 32 :=
  crcBits 8 (crc ^^^ b.toBitVec.zeroExtend 32)

def crcBytes : BitVec 32 → List UInt8 → BitVec 32
  | crc, [] => crc
  | crc, b :: rest => crcBytes (crcByte crc b) rest

/-- Snappy's mask rotates the finalized CRC right by 15 and adds modulo 2^32. -/
def maskCrc (crc : BitVec 32) : BitVec 32 :=
  ((crc >>> 15) ||| (crc <<< 17)) + 0xa282ead8#32

def maskedCrc32c (bytes : List UInt8) : BitVec 32 :=
  maskCrc (crcBytes 0xffffffff#32 bytes ^^^ 0xffffffff#32)

end SnappyAsm.Spec
