import SnappyAsm.X64.Block.Dispatch

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def literalExtendedState (s : MachineData) (f : StatusFlags) : MachineData :=
  { s with
    regs := { s.regs with
      r11 := ⟨s.regs.r11.toBitVec - 59#64⟩
      rax := ⟨s.regs.rdx.toBitVec - s.regs.rsi.toBitVec⟩ }
    status := f }

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem literal_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      if s.regs.r11.toNat < 60 then st = ⟨{s with status := f}, (exe).addrOf 95⟩
      else st = ⟨literalExtendedState s f, (exe).addrOf
        (if (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat <
            (s.regs.r11.toBitVec - 59#64).toNat then 410 else 72)⟩)
      ⟨s, (exe).addrOf 64⟩ := by
  refine label_step rfl ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f hz hc
  refine jb_step 95 rfl rfl hc ?_ ?_
  · intro small
    change s.regs.r11.toNat < 60 at small
    exact Eventually.done _ ⟨f, by rw [ite_eq_left small]⟩
  · intro extended
    change ¬ s.regs.r11.toNat < 60 at extended
    refine sub_const_step rfl ?_
    intro f1
    refine move_step rfl rfl ?_
    refine sub_step rfl rfl ?_
    intro f2
    refine cmp_step rfl rfl rfl ?_
    intro f3 hz hc
    refine jb_step 410 rfl rfl hc ?_ ?_
    · intro short
      change (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat <
        (s.regs.r11.toBitVec - 59#64).toNat at short
      exact Eventually.done _ ⟨f3, by rw [ite_eq_right extended, ite_eq_left short]; rfl⟩
    · intro room
      change ¬ (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat <
        (s.regs.r11.toBitVec - 59#64).toNat at room
      exact Eventually.done _ ⟨f3, by rw [ite_eq_right extended, ite_eq_right room]; rfl⟩

def literalTarget (width : UInt64) : Nat :=
  if width = 1 then 81 else if width = 2 then 85 else if width = 3 then 89 else 78

theorem literal_select (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      st = ⟨{s with status := f}, (exe).addrOf (literalTarget s.regs.r11)⟩)
      ⟨s, (exe).addrOf 72⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f1 hz hc
  refine jz_step 81 rfl rfl hz ?_ ?_
  · intro one
    have one' : s.regs.r11 = 1 := UInt64.toBitVec_inj.mp one
    exact Eventually.done _ ⟨f1, by simp [literalTarget, one']⟩
  · intro notone
    have notone' : s.regs.r11 ≠ 1 := fun h => notone (congrArg UInt64.toBitVec h)
    refine cmp_const_step rfl rfl rfl ?_
    intro f2 hz hc
    refine jz_step 85 rfl rfl hz ?_ ?_
    · intro two
      have two' : s.regs.r11 = 2 := UInt64.toBitVec_inj.mp two
      exact Eventually.done _ ⟨f2, by simp [literalTarget, two']⟩
    · intro nottwo
      have nottwo' : s.regs.r11 ≠ 2 := fun h => nottwo (congrArg UInt64.toBitVec h)
      refine cmp_const_step rfl rfl rfl ?_
      intro f3 hz hc
      refine jz_step 89 rfl rfl hz ?_ ?_
      · intro three
        have three' : s.regs.r11 = 3 := UInt64.toBitVec_inj.mp three
        exact Eventually.done _ ⟨f3,
          by simp [literalTarget, three']⟩
      · intro notthree
        have notthree' : s.regs.r11 ≠ 3 := fun h => notthree (congrArg UInt64.toBitVec h)
        exact Eventually.done _ ⟨f3,
          by simp only [literalTarget, notone', nottwo', notthree', ↓reduceIte]⟩

end
end SnappyAsm.X64.Block
