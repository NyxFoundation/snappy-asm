import SnappyAsm.X64.Block.CopyState
import SnappyAsm.Spec.Block.CopyPeriod

namespace SnappyAsm.X64.Block

open Kraken.X64
open Std.ExtHashMap

/-- Backreference paths preserve the input cursor as well as the body state. -/
def backSaved (s : MachineData) : MachineData :=
  {s with
    regs := {s.regs with rax := 0, rcx := 0, r8 := 0, r11 := 0}
    status := .mk false false false false false false
    dmem := ∅}

theorem address_sub (p : BitVec 64) (start count : Nat) (ordered : count ≤ start) :
    p + .ofNat 64 start - .ofNat 64 count = p + .ofNat 64 (start - count) := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel ordered]

theorem prefix_slice (head tail : List UInt8) (start count : Nat)
    (room : start + count ≤ head.length) :
    ((head ++ tail).drop start).take count = (head.drop start).take count := by
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

end SnappyAsm.X64.Block
