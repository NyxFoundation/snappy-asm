import SnappyAsm.X64.Block.BackrefTail

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem backref_one (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (small : count < 2)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefCopyPost s head tail q R offset count valid)
      ⟨s, (exe).addrOf 386⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jz_step 417 rfl rfl hz ?_ ?_
  · intro zero
    change s.regs.r11.toBitVec = 0#64 at zero
    have empty : count = 0 := by
      have h := congrArg BitVec.toNat remaining
      rw [zero] at h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show count < 2 ^ 64 by omega)] at h
      omega
    subst count
    refine Eventually.done _ ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
    · simpa only [copyBack, List.drop_zero] using hm
    · simpa only [Nat.add_zero] using output
    · exact UInt64.toBitVec_inj.mp zero
  · intro nonzero
    have one : count = 1 := by
      by_cases h : count = 0
      · subst count
        exact False.elim (nonzero remaining)
      · omega
    subst count
    cases tail with
    | nil => simp at room
    | cons old tail =>
      refine move_step rfl rfl ?_
      refine sub_step rfl rfl ?_
      intro f1
      refine load_byte_step (head.length - offset) rfl hm
        (by simp only [List.length_append, List.length_cons]; omega)
        (by simp only [List.length_append, List.length_cons] at *; omega) ?_ ?_
      · change s.regs.r8.toBitVec - s.regs.rcx.toBitVec + 0#64 = _
        rw [BitVec.add_zero, output, distance, address_sub q _ _ valid.2]
      rw [List.getElem_append_left (by omega)]
      refine store_byte_step head.length head[head.length - offset] rfl hm (by simp)
        (by simp only [List.length_append, List.length_cons] at *; omega)
        (by simpa only [Reg64s.set64, Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using output)
        (loaded_low_byte _ _) ?_
      intro m stored
      rw [replaceSlice_append head (old :: tail) _ (by simp)] at stored
      simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
        List.append_assoc, List.singleton_append] at stored
      refine inc_step rfl rfl ?_
      intro f2
      refine const_step rfl rfl ?_
      refine jump_step 417 rfl rfl ?_
      dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
      refine Eventually.done _ ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
      · simpa only [copyBack, List.drop_succ_cons, List.drop_zero,
          List.append_assoc, List.singleton_append] using stored
      · rw [output, BitVec.add_assoc, ← BitVec.ofNat_add]

end
end SnappyAsm.X64.Block
