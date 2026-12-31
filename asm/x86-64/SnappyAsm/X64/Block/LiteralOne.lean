import SnappyAsm.X64.Block.LiteralTail

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_one (count : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat) (small : count < 2)
    (inRoom : offset + count ≤ B.length) (outRoom : count ≤ tail.length)
    (inBound : B.length < 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (LiteralCopyPost s B head tail p q R offset count)
      ⟨s, (exe).addrOf 377⟩ := by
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
    refine Eventually.done _ ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa only [List.take_zero, List.drop_zero, List.append_nil] using hm
    · simpa only [Nat.add_zero] using input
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
    | nil => simp at outRoom
    | cons old tail =>
      refine load_byte_step offset rfl hm (by omega) (by omega)
        (by simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using input) ?_
      refine store_byte_step head.length B[offset] rfl (swap hm)
        (by simp) (by simp only [List.length_append, List.length_cons] at *; omega)
        (by simpa only [Reg64s.set64, Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using output)
        (loaded_low_byte _ _) ?_
      intro m stored
      rw [replaceSlice_append head (old :: tail) [B[offset]] (by simp)] at stored
      simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
        List.append_assoc, List.singleton_append] at stored
      refine inc_step rfl rfl ?_
      intro f1
      refine inc_step rfl rfl ?_
      intro f2
      refine const_step rfl rfl ?_
      refine jump_step 417 rfl rfl ?_
      dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
      refine Eventually.done _ ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
      · simpa only [List.drop_eq_getElem_cons (by omega : offset < B.length),
          List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.append_assoc, List.singleton_append] using swap stored
      · rw [input, BitVec.add_assoc, ← BitVec.ofNat_add]
      · rw [output, BitVec.add_assoc, ← BitVec.ofNat_add]

end
end SnappyAsm.X64.Block
