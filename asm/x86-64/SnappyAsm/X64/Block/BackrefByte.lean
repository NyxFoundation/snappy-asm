import SnappyAsm.X64.Block.BackrefState
import SnappyAsm.X64.Block.CopyGuard

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem backref_byte (s : MachineData) (head tail : List UInt8) (old : UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length)
    (bound : head.length + tail.length + 1 ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq ((head ++ old :: tail).At q) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      backSaved st.data = backSaved s ∧ st.pc = (exe).addrOf 248 ∧
      (st.data.dmem =⋆ Eq ((head ++ head[head.length - offset] :: tail).At q) ⋆ R) ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 1#64 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 1#64 ∧
      st.data.regs.rcx = s.regs.rcx)
      ⟨s, (exe).addrOf 251⟩ := by
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f1
  refine load_byte_step (head.length - offset) rfl hm
    (by simp only [List.length_append, List.length_cons]; omega)
    (by simp only [List.length_append, List.length_cons]; omega) ?_ ?_
  · change s.regs.r8.toBitVec - s.regs.rcx.toBitVec + 0#64 = _
    rw [BitVec.add_zero, output, distance, address_sub q _ _ valid.2]
  rw [List.getElem_append_left (by omega)]
  refine store_byte_step head.length head[head.length - offset] rfl hm (by simp)
    (by simp only [List.length_append, List.length_cons]; omega)
    (by simpa only [Reg64s.set64, Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using output)
    (loaded_low_byte _ _) ?_
  intro m stored
  rw [replaceSlice_append head (old :: tail) _ (by simp)] at stored
  simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
    List.append_assoc, List.singleton_append] at stored
  refine inc_step rfl rfl ?_
  intro f2
  refine dec_step rfl rfl ?_
  intro f3 hz
  refine jump_step 248 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  exact Eventually.done _ ⟨rfl, rfl, stored, rfl, rfl, rfl⟩

theorem backref_tail_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r11 = 0 then 417 else 251))
      ⟨s, (exe).addrOf 248⟩ := by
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
