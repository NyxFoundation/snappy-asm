import SnappyAsm.X64.Block.ShortPeriod
import SnappyAsm.X64.Block.BackrefPost

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem short_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.r11.toNat < 8 then 248 else 192))
      ⟨s, (exe).addrOf 189⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jb_step 248 rfl rfl hc ?_ ?_
  · intro small
    change s.regs.r11.toNat < 8 at small
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left small]⟩
  · intro big
    change ¬ s.regs.r11.toNat < 8 at big
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right big]⟩

theorem short_widen (s : MachineData) (offset : Nat) (short : 0 < offset ∧ offset < 8)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset) :
    Eventually (step1 exe) (fun st =>
      backSaved st.data = backSaved s ∧ st.data.dmem = s.dmem ∧ st.pc = (exe).addrOf 238 ∧
      st.data.regs.r8 = s.regs.r8 ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec - 8#64 ∧
      ∃ next, 8 ≤ next ∧ next < 8 + offset ∧ offset ∣ next ∧
        st.data.regs.rcx.toBitVec = .ofNat 64 next)
      ⟨s, (exe).addrOf 232⟩ := by
  refine sub_const_step rfl ?_
  intro f
  refine move_step rfl rfl ?_
  refine eventually_weaken _ _ _ _ ?_
    (period_loop _ offset offset short.2 short (Nat.dvd_refl offset) distance distance)
  rintro st ⟨saved, pc, result⟩
  have keep := congrArg backSaved saved
  have mem := congrArg MachineData.dmem saved
  have out := congrArg (fun v => v.regs.r8) saved
  have rem := congrArg (fun v => v.regs.r11.toBitVec) saved
  exact ⟨keep, mem, pc, out, rem, result⟩

end
end SnappyAsm.X64.Block
