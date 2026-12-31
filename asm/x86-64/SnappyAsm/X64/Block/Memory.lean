import SnappyAsm.X64.Frame.ByteMemory
import SnappyAsm.Spec.Block.Bounds

namespace SnappyAsm.X64.Block

open Kraken.X64
open Std.ExtHashMap

/-- An arbitrary byte slice, not an aligned quadword index. -/
def SliceRest (B : List UInt8) (p : BitVec 64) (start count : Nat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((B.take start).At p) ⋆
    (Eq ((B.drop (start + count)).At (p + .ofNat 64 start + .ofNat 64 count)) ⋆ R)

def replaceSlice (B bytes : List UInt8) (start : Nat) : List UInt8 :=
  B.take start ++ (bytes ++ B.drop (start + bytes.length))

theorem slice_length (B : List UInt8) (start count : Nat)
    (room : start + count ≤ B.length) : ((B.drop start).take count).length = count := by
  simp only [List.length_take, List.length_drop]
  omega

theorem replaceSlice_length (B bytes : List UInt8) (start : Nat)
    (room : start + bytes.length ≤ B.length) :
    (replaceSlice B bytes start).length = B.length := by
  simp only [replaceSlice, List.length_append, List.length_take, List.length_drop]
  omega

theorem slice_split (B bytes : List UInt8) (p : BitVec 64) (start : Nat)
    (room : start + bytes.length ≤ B.length) (bound : B.length ≤ 2 ^ 64) :
    Eq ((replaceSlice B bytes start).At p) = Eq ((B.take start).At p) ⋆
      (Eq (bytes.At (p + .ofNat 64 start)) ⋆
        Eq ((B.drop (start + bytes.length)).At
          (p + .ofNat 64 start + .ofNat 64 bytes.length))) := by
  have headLength : (B.take start).length = start := by simp only [List.length_take]; omega
  unfold replaceSlice
  rw [Mem.At_append_sep _ _ _ (by
      simp only [List.length_append, List.length_take, List.length_drop]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_drop]; omega), headLength]

theorem slice_sep {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (start count : Nat) (hm : m =⋆ Eq (B.At p) ⋆ R)
    (room : start + count ≤ B.length) (bound : B.length ≤ 2 ^ 64) :
    m =⋆ Eq (((B.drop start).take count).At (p + .ofNat 64 start)) ⋆
      SliceRest B p start count R := by
  have len := slice_length B start count room
  have same : replaceSlice B ((B.drop start).take count) start = B := by
    rw [replaceSlice, len, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have split := slice_split B ((B.drop start).take count) p start (by omega) bound
  rw [same, len] at split
  rw [split] at hm
  simp only [sep_assoc] at hm
  rw [sep_comm_l (Eq ((B.take start).At p))] at hm
  exact hm

theorem slice_join {B bytes : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (start count : Nat) (len : bytes.length = count)
    (hm : m =⋆ Eq (bytes.At (p + .ofNat 64 start)) ⋆ SliceRest B p start count R)
    (room : start + count ≤ B.length) (bound : B.length ≤ 2 ^ 64) :
    m =⋆ Eq ((replaceSlice B bytes start).At p) ⋆ R := by
  rw [slice_split B bytes p start (by omega) bound, len]
  simp only [sep_assoc]
  rw [sep_comm_l (Eq ((B.take start).At p))]
  exact hm

theorem word_bytes (bytes : List UInt8) (len : bytes.length = 8) :
    Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes bytes)).toInt = bytes := by
  rw [BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 8 bytes len

theorem dword_bytes (bytes : List UInt8) (len : bytes.length = 4) :
    Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes bytes)).toInt = bytes := by
  rw [BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 4 bytes len

theorem half_bytes (bytes : List UInt8) (len : bytes.length = 2) :
    Int.toBytes 2 (BitVec.ofInt 16 (Int.ofBytes bytes)).toInt = bytes := by
  rw [BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 2 bytes len

end SnappyAsm.X64.Block
