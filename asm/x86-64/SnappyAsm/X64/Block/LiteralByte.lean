import SnappyAsm.X64.Block.CopyState
import SnappyAsm.X64.Block.LiteralGuard

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_byte (s : MachineData) (B head tail : List UInt8) (old : UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (room : offset < B.length) (inBound : B.length ≤ 2 ^ 64)
    (outBound : head.length + tail.length + 1 ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ old :: tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      copySaved st.data = copySaved s ∧ st.pc = (exe).addrOf 136 ∧
      (st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ B[offset] :: tail).At q) ⋆ R)) ∧
      st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 1#64 ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 1#64 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 1#64)
      ⟨s, (exe).addrOf 139⟩ := by
  refine load_byte_step offset rfl hm room inBound
    (by simpa only [Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using input) ?_
  refine store_byte_step head.length B[offset] rfl (swap hm)
    (by simp) (by simp only [List.length_append, List.length_cons]; omega)
    (by simpa only [Reg64s.set64, Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using output)
    (loaded_low_byte _ _) ?_
  intro m stored
  have changed : replaceSlice (head ++ old :: tail) [B[offset]] head.length =
      head ++ B[offset] :: tail := by
    rw [replaceSlice_append head (old :: tail) [B[offset]] (by simp)]
    simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
      List.append_assoc, List.singleton_append]
  rw [changed] at stored
  refine inc_step rfl rfl ?_
  intro f1
  refine inc_step rfl rfl ?_
  intro f2
  refine dec_step rfl rfl ?_
  intro f3 hz
  refine jump_step 136 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  exact Eventually.done _ ⟨rfl, rfl, swap stored, rfl, rfl, rfl⟩

theorem literal_tail_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r11 = 0 then 417 else 139))
      ⟨s, (exe).addrOf 136⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jz_step 417 rfl rfl hz ?_ ?_
  · intro zero
    have zero' : s.regs.r11 = 0 := UInt64.toBitVec_inj.mp zero
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left zero']⟩
  · intro nonzero
    have nonzero' : s.regs.r11 ≠ 0 := fun h => nonzero (congrArg UInt64.toBitVec h)
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right nonzero']⟩

end
end SnappyAsm.X64.Block
