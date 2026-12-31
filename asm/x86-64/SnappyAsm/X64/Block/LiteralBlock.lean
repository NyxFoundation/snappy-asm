import SnappyAsm.X64.Block.LiteralUnrolled

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_block_advance (s : MachineData) :
    Eventually (step1 exe) (fun st =>
      copySaved st.data = copySaved s ∧ st.data.dmem = s.dmem ∧ st.pc = (exe).addrOf 104 ∧
      st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 128#64 ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 128#64 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 128#64)
      ⟨s, (exe).addrOf 123⟩ := by
  refine add_const_step rfl rfl ?_
  intro f1
  refine add_const_step rfl rfl ?_
  intro f2
  refine sub_const_step rfl ?_
  intro f3
  refine jump_step 104 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem literal_block (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (room : offset + 128 ≤ B.length) (outRoom : 128 ≤ tail.length)
    (inBound : B.length ≤ 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      copySaved st.data = copySaved s ∧ st.pc = (exe).addrOf 104 ∧
      (st.data.dmem =⋆ Eq (B.At p) ⋆
        (Eq ((head ++ (B.drop offset).take 128 ++ tail.drop 128).At q) ⋆ R)) ∧
      st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 128#64 ∧
      st.data.regs.r8.toBitVec = s.regs.r8.toBitVec + 128#64 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 128#64)
      ⟨s, (exe).addrOf 107⟩ := by
  refine eventually_trans _ _ _ _
    (literal_unrolled 8 0 (by decide) s B head tail p q R offset room outRoom inBound outBound
      (by change s.regs.rsi.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using input)
      (by change s.regs.r8.toBitVec + 0#64 = _; simpa only [BitVec.add_zero] using output) hm) ?_
  rintro ⟨u, pc⟩ ⟨saved, target, memory⟩
  change pc = (exe).addrOf 123 at target
  subst pc
  have si : u.regs.rsi.toBitVec = s.regs.rsi.toBitVec :=
    congrArg (fun v => v.regs.rsi.toBitVec) saved
  have out : u.regs.r8.toBitVec = s.regs.r8.toBitVec :=
    congrArg (fun v => v.regs.r8.toBitVec) saved
  have rem : u.regs.r11.toBitVec = s.regs.r11.toBitVec :=
    congrArg (fun v => v.regs.r11.toBitVec) saved
  have keep := congrArg copySaved saved
  change copySaved u = copySaved s at keep
  refine eventually_weaken _ _ _ _ ?_ (literal_block_advance u)
  rintro st ⟨saved', mem, pc, si', out', rem'⟩
  exact ⟨saved'.trans keep, pc, by rw [mem]; exact memory,
    by rw [si', si], by rw [out', out], by rw [rem', rem]⟩

theorem literal_block_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r11.toNat < 128 then 127 else 107))
      ⟨s, (exe).addrOf 104⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jb_step 127 rfl rfl hc ?_ ?_
  · intro small
    change s.regs.r11.toNat < 128 at small
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left small]⟩
  · intro big
    change ¬ s.regs.r11.toNat < 128 at big
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right big]⟩

end
end SnappyAsm.X64.Block
