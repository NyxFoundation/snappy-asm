import SnappyAsm.X64.Block.LiteralTail

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_word (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (room : offset + 8 ≤ B.length) (outRoom : 8 ≤ tail.length)
    (inBound : B.length ≤ 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      copySaved st.data = copySaved s ∧ st.pc = (exe).addrOf 127 ∧
      (st.data.dmem =⋆ Eq (B.At p) ⋆
        (Eq ((head ++ (B.drop offset).take 8 ++ tail.drop 8).At q) ⋆ R)) ∧
      st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 8#64 ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 8#64 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 8#64)
      ⟨s, (exe).addrOf 130⟩ := by
  refine load_word_step offset rfl hm room inBound
    (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using input) ?_
  refine store_word_step head.length ((B.drop offset).take 8) rfl (swap hm)
    (by simp only [List.length_append]; omega)
    (by simpa only [List.length_append] using outBound) (slice_length B offset 8 room)
    (by change s.regs.r8.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using output)
    rfl ?_
  intro m stored
  rw [replaceSlice_append head tail _ (by rw [slice_length B offset 8 room]; exact outRoom),
    slice_length B offset 8 room] at stored
  refine add_const_step rfl rfl ?_
  intro f1
  refine add_const_step rfl rfl ?_
  intro f2
  refine sub_const_step rfl ?_
  intro f3
  refine jump_step 127 rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  exact Eventually.done _ ⟨rfl, rfl, swap stored, rfl, rfl, rfl⟩

theorem literal_word_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r11.toNat < 16 then 302 else 130))
      ⟨s, (exe).addrOf 127⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jb_step 302 rfl rfl hc ?_ ?_
  · intro small
    change s.regs.r11.toNat < 16 at small
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left small]⟩
  · intro big
    change ¬ s.regs.r11.toNat < 16 at big
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right big]⟩

end
end SnappyAsm.X64.Block
