module

public import SnappyAsm.Spec.CrcSlices

@[expose] public section
namespace SnappyAsm.Spec

def lowByte (word : BitVec 64) : UInt8 := UInt8.ofNat word.toNat
def wordBytes (word : BitVec 64) : List UInt8 := Nat.toBytes 8 word.toNat

theorem int_ofBytes_nat (bytes : List UInt8) :
    Int.ofBytes bytes = (Nat.ofBytes bytes : Int) := by
  induction bytes with
  | nil => rfl
  | cons b bs ih => simp only [Int.ofBytes_cons, Nat.ofBytes_cons, ih,
      Int.natCast_add, Int.natCast_mul]; rfl

theorem wordBytes_length (word : BitVec 64) : (wordBytes word).length = 8 :=
  Nat.toBytes_length 8 _

theorem wordBytes_read (word : BitVec 64) : UInt64.ofBytes (wordBytes word) = ⟨word⟩ := by
  unfold UInt64.ofBytes wordBytes
  rw [int_ofBytes_nat, Nat.ofBytes_toBytes, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.take, Nat.mod_eq_of_lt word.isLt]

theorem wordBytes_toBytes (word : BitVec 64) : wordBytes word = (UInt64.ofBitVec word).toBytes := by
  have h := UInt64.toBytes_ofBytes (wordBytes word) (by simp [wordBytes_length])
  rw [wordBytes_read, List.take_of_length_le (by simp [wordBytes_length])] at h
  exact h.symm

theorem wordBytes_from_input (bytes : List UInt8) (h : 8 ≤ bytes.length) :
    wordBytes (UInt64.ofBytes bytes).toBitVec = bytes.take 8 := by
  rw [wordBytes_toBytes]
  exact UInt64.toBytes_ofBytes bytes h

theorem bytes_cons (n : Nat) (word : BitVec 64) :
    Nat.toBytes (n + 1) word.toNat = lowByte word :: Nat.toBytes n (word >>> 8).toNat := by
  simp only [Nat.toBytes, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, lowByte, Nat.take]
  congr 1
  apply UInt8.toNat_inj.mp
  simp

def wordSlice : Nat → Nat → BitVec 64 → BitVec 32
  | _, 0, _ => 0#32
  | offset, count + 1, word =>
    crcTableEntry (offset + count) (lowByte word).toNat ^^^
      wordSlice offset count (word >>> 8)

theorem wordSlice_contributions (n : Nat) (word : BitVec 64) :
    wordSlice 0 n word = crcContributions (Nat.toBytes n word.toNat) := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih =>
    rw [wordSlice, bytes_cons, crcContributions, Nat.toBytes_length, ih]
    simp only [Nat.zero_add, crcTableEntry_byte]

theorem crcTableEntry_low (slice : Nat) (word : BitVec 64) :
    crcTableEntry slice (lowByte word).toNat =
      crcBits (8 * (slice + 1)) ((word.setWidth 8).zeroExtend 32) := by
  rw [crcTableEntry_byte]
  rfl

theorem wordSlice_zero (offset count : Nat) : wordSlice offset count 0#64 = 0#32 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [wordSlice, crcTableEntry_low, crcBits_zero, ih]

theorem wordSlice_xor (offset count : Nat) (a b : BitVec 64) :
    wordSlice offset count (a ^^^ b) = wordSlice offset count a ^^^ wordSlice offset count b := by
  induction count generalizing a b with
  | zero => simp [wordSlice]
  | succ count ih =>
    simp only [wordSlice, crcTableEntry_low, BitVec.setWidth_xor,
      BitVec.zeroExtend_eq_setWidth, BitVec.ushiftRight_xor_distrib, crcBits_xor, ih]
    ac_rfl

theorem wordSlice_offset (offset count : Nat) (word : BitVec 64) :
    wordSlice offset count word = crcBits (8 * offset) (wordSlice 0 count word) := by
  induction count generalizing word with
  | zero => simp [wordSlice, crcBits_zero]
  | succ count ih =>
    simp only [wordSlice, crcTableEntry_low, crcBits_xor, ih, Nat.zero_add, ← crcBits_add]
    congr 2
    omega

theorem wordSlice_seed (offset count : Nat) (c : BitVec 32)
    (hz : c >>> (8 * count) = 0#32) :
    wordSlice offset count (c.zeroExtend 64) = crcBits (8 * (offset + count)) c := by
  induction count generalizing c with
  | zero =>
    have hc : c = 0#32 := by simpa using hz
    simp [wordSlice, hc, crcBits_zero]
  | succ count ih =>
    have hz' : (c >>> 8) >>> (8 * count) = 0#32 := by
      rw [← BitVec.shiftRight_add, show 8 + 8 * count = 8 * (count + 1) by omega]
      exact hz
    rw [wordSlice, crcTableEntry_low]
    have hshift : c.zeroExtend 64 >>> 8 = (c >>> 8).zeroExtend 64 :=
      (BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)).symm
    rw [hshift, ih _ hz', show offset + (count + 1) = (offset + count) + 1 by omega,
      crcAdvance_split (offset + count) c]
    simp

theorem contributions_append (a b : List UInt8) :
    crcContributions (a ++ b) =
      crcBits (8 * b.length) (crcContributions a) ^^^ crcContributions b := by
  simpa only [crcBytes_form, crcBits_zero, BitVec.zero_xor] using crcBytes_append 0#32 a b

/-- The mathematical result of the two independent eight-byte accumulators. -/
def slicing16 (c : BitVec 32) (a b : BitVec 64) : BitVec 32 :=
  wordSlice 8 8 (a ^^^ c.zeroExtend 64) ^^^ wordSlice 0 8 b

theorem slicing16_correct (c : BitVec 32) (a b : BitVec 64) :
    slicing16 c a b = crcBytes c (wordBytes a ++ wordBytes b) := by
  rw [slicing16, wordSlice_xor, wordSlice_seed 8 8 c (by
      ext i hi
      simp [BitVec.getLsbD_of_ge c (64 + i) (by omega)]),
    wordSlice_offset 8 8 a, wordSlice_contributions, wordSlice_contributions,
    crcBytes_form, contributions_append]
  simp only [wordBytes, Nat.toBytes_length, List.length_append]
  ac_rfl

end SnappyAsm.Spec
