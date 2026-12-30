module

public import SnappyAsm.Spec.CrcLinear

@[expose] public section
namespace SnappyAsm.Spec

def crcContributions : List UInt8 → BitVec 32
  | [] => 0#32
  | byte :: rest =>
    crcBits (8 * (rest.length + 1)) (byte.toBitVec.zeroExtend 32) ^^^ crcContributions rest

theorem crcBytes_form (c : BitVec 32) (bytes : List UInt8) :
    crcBytes c bytes = crcBits (8 * bytes.length) c ^^^ crcContributions bytes := by
  induction bytes generalizing c with
  | nil => simp [crcBytes, crcBits, crcContributions]
  | cons byte rest ih =>
    simp only [crcBytes, ih, crcByte_form, crcBits_xor, crcContributions, List.length_cons]
    rw [← crcBits_add, ← crcBits_add]
    rw [show 8 + 8 * rest.length = 8 * (rest.length + 1) by omega, BitVec.xor_assoc]

theorem crcBytes_append (c : BitVec 32) (a b : List UInt8) :
    crcBytes c (a ++ b) = crcBytes (crcBytes c a) b := by
  induction a generalizing c with
  | nil => rfl
  | cons x xs ih => simpa only [List.cons_append, crcBytes] using ih (crcByte c x)

theorem crcTableEntry_byte (slice : Nat) (byte : UInt8) :
    crcTableEntry slice byte.toNat = crcBits (8 * (slice + 1)) (byte.toBitVec.zeroExtend 32) := by
  unfold crcTableEntry
  rw [Nat.mod_eq_of_lt byte.toNat_lt]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

theorem crcAdvance_split (n : Nat) (c : BitVec 32) :
    crcBits (8 * (n + 1)) c =
      crcBits (8 * (n + 1)) ((c.setWidth 8).zeroExtend 32) ^^^ crcBits (8 * n) (c >>> 8) := by
  rw [show 8 * (n + 1) = 8 + 8 * n by omega, crcBits_add, crcBits_byte, crcBits_xor,
    ← crcBits_add]

end SnappyAsm.Spec
