import SnappyAsm.X64.Block.CopyOne

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def copyAvailableState (s : MachineData) (f : StatusFlags) : MachineData :=
  {s with regs := {s.regs with rax := ⟨s.regs.r8.toBitVec - s.regs.r9.toBitVec⟩}, status := f}

def copyAcceptedState (s : MachineData) (f : StatusFlags) : MachineData :=
  {(copyAvailableState s f) with regs := {(copyAvailableState s f).regs with
    r10 := ⟨s.regs.r10.toBitVec - s.regs.r11.toBitVec⟩}}

def copyTarget (offset : UInt64) : Nat :=
  if offset = 1 then 258 else if offset.toNat < 8 then 189 else 238

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem copy_offset_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st.data = {s with status := f} ∧
      st.pc = (exe).addrOf (if s.regs.rcx = 0 then 291 else 177))
      ⟨s, (exe).addrOf 174⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jz_step 291 rfl rfl hz ?_ ?_
  · intro zero
    have zero' : s.regs.rcx = 0 := UInt64.toBitVec_inj.mp zero
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_left zero']⟩
  · intro nonzero
    have nonzero' : s.regs.rcx ≠ 0 := fun h => nonzero (congrArg UInt64.toBitVec h)
    exact Eventually.done _ ⟨f, rfl, by rw [ite_eq_right nonzero']⟩

/-- Offset and declared-output bounds are checked before any backreference write. -/
theorem copy_bounds_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      if (s.regs.r8.toBitVec - s.regs.r9.toBitVec).toNat < s.regs.rcx.toNat ∨
          s.regs.r10.toNat < s.regs.r11.toNat then
        st = ⟨copyAvailableState s f, (exe).addrOf 291⟩
      else st = ⟨copyAcceptedState s f, (exe).addrOf 184⟩)
      ⟨s, (exe).addrOf 177⟩ := by
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f1
  refine cmp_step rfl rfl rfl ?_
  intro f2 hz hc
  refine jb_step 291 rfl rfl hc ?_ ?_
  · intro tooFar
    change (s.regs.r8.toBitVec - s.regs.r9.toBitVec).toNat < s.regs.rcx.toNat at tooFar
    exact Eventually.done _ ⟨f2, by rw [ite_eq_left (Or.inl tooFar)]; rfl⟩
  · intro within
    change ¬ (s.regs.r8.toBitVec - s.regs.r9.toBitVec).toNat < s.regs.rcx.toNat at within
    refine cmp_step rfl rfl rfl ?_
    intro f3 hz hc
    refine jb_step 291 rfl rfl hc ?_ ?_
    · intro tooLong
      change s.regs.r10.toNat < s.regs.r11.toNat at tooLong
      exact Eventually.done _ ⟨f3, by rw [ite_eq_left (Or.inr tooLong)]; rfl⟩
    · intro fits
      change ¬ s.regs.r10.toNat < s.regs.r11.toNat at fits
      refine sub_step rfl rfl ?_
      intro f4
      exact Eventually.done _ ⟨f4, by
        rw [ite_eq_right (fun bad => bad.elim within fits)]; rfl⟩

theorem copy_select (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st = ⟨{s with status := f}, (exe).addrOf (copyTarget s.regs.rcx)⟩)
      ⟨s, (exe).addrOf 184⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f1 hz hc
  refine jz_step 258 rfl rfl hz ?_ ?_
  · intro one
    have one' : s.regs.rcx = 1 := UInt64.toBitVec_inj.mp one
    exact Eventually.done _ ⟨f1, by simp only [copyTarget, one', ↓reduceIte]⟩
  · intro notone
    have notone' : s.regs.rcx ≠ 1 := fun h => notone (congrArg UInt64.toBitVec h)
    refine cmp_const_step rfl rfl rfl ?_
    intro f2 hz hc
    refine jb_step 189 rfl rfl hc ?_ ?_
    · intro small
      change s.regs.rcx.toNat < 8 at small
      exact Eventually.done _ ⟨f2, by simp only [copyTarget, notone', small, ↓reduceIte]⟩
    · intro big
      change ¬ s.regs.rcx.toNat < 8 at big
      refine jump_step 238 rfl rfl ?_
      exact Eventually.done _ ⟨f2, by simp only [copyTarget, notone', big, ↓reduceIte]⟩

end
end SnappyAsm.X64.Block
