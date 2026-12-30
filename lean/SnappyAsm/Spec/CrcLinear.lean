module

public import SnappyAsm.Spec.CrcTable

@[expose] public section
namespace SnappyAsm.Spec

theorem crcBit_form (c : BitVec 32) :
    crcBit c = (c >>> 1) ^^^ (if c.getLsbD 0 then 0x82f63b78#32 else 0#32) := by
  simp only [crcBit, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases c.getLsbD 0 <;> simp

theorem crcBit_xor (a b : BitVec 32) : crcBit (a ^^^ b) = crcBit a ^^^ crcBit b := by
  rw [crcBit_form, crcBit_form, crcBit_form]
  simp only [BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;>
    simp [BitVec.xor_assoc, BitVec.xor_comm]
  · ac_rfl
  · rw [← BitVec.xor_assoc, BitVec.xor_comm 2197175160#32 (b >>> 1), BitVec.xor_assoc]
    simp

theorem crcBits_xor (n : Nat) (a b : BitVec 32) :
    crcBits n (a ^^^ b) = crcBits n a ^^^ crcBits n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [crcBits, crcBit_xor, ih]

theorem crcBits_add (m n : Nat) (c : BitVec 32) :
    crcBits (m + n) c = crcBits n (crcBits m c) := by
  induction m generalizing c with
  | zero => simp [crcBits]
  | succ m ih => simpa only [Nat.succ_add, crcBits] using ih (crcBit c)

theorem crcBits_zero (n : Nat) : crcBits n 0#32 = 0#32 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [crcBits, crcBit] using ih

theorem crcByte_form (c : BitVec 32) (b : UInt8) :
    crcByte c b = crcBits 8 c ^^^ crcBits 8 (b.toBitVec.zeroExtend 32) :=
  crcBits_xor 8 c _

theorem crcBits_zero_prefix (n : Nat) (c : BitVec 32)
    (hz : ∀ i, i < n → c.getLsbD i = false) : crcBits n c = c >>> n := by
  induction n generalizing c with
  | zero => simp [crcBits]
  | succ n ih =>
    have hbit : crcBit c = c >>> 1 := by
      rw [crcBit_form, hz 0 (by omega)]; simp
    rw [crcBits, hbit, ih]
    · rw [← BitVec.shiftRight_add, Nat.add_comm 1 n]
    · intro i hi
      simpa only [BitVec.getLsbD_ushiftRight] using hz (1 + i) (by omega)

theorem crcBits_shiftLeft (n : Nat) (c : BitVec 32) :
    crcBits n (c <<< n) = (c <<< n) >>> n := by
  apply crcBits_zero_prefix
  intro i hi
  simp [BitVec.getLsbD_shiftLeft, hi]

theorem shift_roundtrip (c : BitVec 32) (n : Nat) :
    ((c >>> n) <<< n) >>> n = c >>> n := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h : n + i < 32
  · simp [h, show ¬n + i < n by omega]
  · simp [h, BitVec.getLsbD_of_ge c (n + i) (by omega)]

theorem low_byte_split (c : BitVec 32) :
    c = (c.setWidth 8).zeroExtend 32 ^^^ ((c >>> 8) <<< 8) := by
  ext i hi
  by_cases h : i < 8
  · simp [h, hi]
  · simp [h, hi, show 8 + (i - 8) = i by omega]

theorem crcBits_byte (c : BitVec 32) :
    crcBits 8 c = crcBits 8 ((c.setWidth 8).zeroExtend 32) ^^^ (c >>> 8) := by
  calc
    crcBits 8 c = crcBits 8 ((c.setWidth 8).zeroExtend 32 ^^^ ((c >>> 8) <<< 8)) :=
      congrArg (crcBits 8) (low_byte_split c)
    _ = _ := by rw [crcBits_xor, crcBits_shiftLeft, shift_roundtrip]

end SnappyAsm.Spec
