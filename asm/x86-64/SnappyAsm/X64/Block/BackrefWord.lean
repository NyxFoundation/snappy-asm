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

theorem backref_word (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (wide : 8 ≤ offset) (room : 8 ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      backSaved st.data = backSaved s ∧ st.pc = (exe).addrOf 238 ∧
      (st.data.dmem =⋆ Eq ((copyBack 8 head offset valid ++ tail.drop 8).At q) ⋆ R) ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 8#64 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 8#64 ∧
      st.data.regs.rcx = s.regs.rcx)
      ⟨s, (exe).addrOf 241⟩ := by
  have sourceRoom : head.length - offset + 8 ≤ head.length := by omega
  have chunk := slice_length head (head.length - offset) 8 sourceRoom
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f1
  refine load_word_step (head.length - offset) rfl hm
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using bound) ?_ ?_
  · change s.regs.r8.toBitVec - s.regs.rcx.toBitVec + 0#64 = _
    rw [BitVec.add_zero, output, distance, address_sub q _ _ valid.2]
  rw [prefix_slice head tail _ _ sourceRoom]
  refine store_word_step head.length ((head.drop (head.length - offset)).take 8) rfl hm
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using bound) chunk
    (by simpa only [Reg64s.set64, Reg64s.get64, Int64.toBitVec_zero, BitVec.add_zero] using output)
    rfl ?_
  intro m stored
  rw [replaceSlice_append head tail _ (by rw [chunk]; exact room), chunk,
    ← copyBack_chunk 8 head offset valid wide] at stored
  refine add_const_step rfl rfl ?_
  intro f2
  refine sub_const_step rfl ?_
  intro f3
  refine jump_step 238 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  exact Eventually.done _ ⟨rfl, rfl, stored, rfl, rfl, rfl⟩

theorem backref_word_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r11.toNat < 16 then 324 else 241))
      ⟨s, (exe).addrOf 238⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jb_step 324 rfl rfl hc ?_ ?_
  · intro small
    change s.regs.r11.toNat < 16 at small
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left small]⟩
  · intro big
    change ¬ s.regs.r11.toNat < 16 at big
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right big]⟩

end
end SnappyAsm.X64.Block
