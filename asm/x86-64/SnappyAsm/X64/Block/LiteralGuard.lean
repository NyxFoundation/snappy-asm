import SnappyAsm.X64.Block.LiteralFields

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def literalReadyState (s : MachineData) (f : StatusFlags) : MachineData :=
  {s with regs := {s.regs with r11 := ⟨s.regs.r11.toBitVec + 1#64⟩}, status := f}

def literalPayloadState (s : MachineData) (f : StatusFlags) : MachineData :=
  {(literalReadyState s f) with
    regs := {(literalReadyState s f).regs with
      rax := ⟨s.regs.rdx.toBitVec - s.regs.rsi.toBitVec⟩}}

def literalAcceptedState (s : MachineData) (f : StatusFlags) : MachineData :=
  {(literalPayloadState s f) with
    regs := {(literalPayloadState s f).regs with
      r10 := ⟨s.regs.r10.toBitVec - (s.regs.r11.toBitVec + 1#64)⟩}}

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Both bounds are checked before the literal's first write. -/
theorem literal_payload_guard (s : MachineData) :
    Eventually (step1 exe) (fun st => ∃ f,
      if s.regs.r10.toNat < (s.regs.r11.toBitVec + 1#64).toNat then
        st = ⟨literalReadyState s f, (exe).addrOf 410⟩
      else if (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat <
          (s.regs.r11.toBitVec + 1#64).toNat then
        st = ⟨literalPayloadState s f, (exe).addrOf 410⟩
      else st = ⟨literalAcceptedState s f, (exe).addrOf 104⟩)
      ⟨s, (exe).addrOf 95⟩ := by
  refine label_step rfl ?_
  refine inc_step rfl rfl ?_
  intro f1
  refine cmp_step rfl rfl rfl ?_
  intro f2 hz hc
  refine jb_step 410 rfl rfl hc ?_ ?_
  · intro short
    change s.regs.r10.toNat < (s.regs.r11.toBitVec + 1#64).toNat at short
    exact Eventually.done _ ⟨f2, by rw [ite_eq_left short]; rfl⟩
  · intro outputFits
    change ¬ s.regs.r10.toNat < (s.regs.r11.toBitVec + 1#64).toNat at outputFits
    refine move_step rfl rfl ?_
    refine sub_step rfl rfl ?_
    intro f3
    refine cmp_step rfl rfl rfl ?_
    intro f4 hz hc
    refine jb_step 410 rfl rfl hc ?_ ?_
    · intro short
      change (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat <
        (s.regs.r11.toBitVec + 1#64).toNat at short
      exact Eventually.done _ ⟨f4, by rw [ite_eq_right outputFits, ite_eq_left short]; rfl⟩
    · intro inputFits
      change ¬ (s.regs.rdx.toBitVec - s.regs.rsi.toBitVec).toNat <
        (s.regs.r11.toBitVec + 1#64).toNat at inputFits
      refine sub_step rfl rfl ?_
      intro f5
      exact Eventually.done _ ⟨f5,
        by rw [ite_eq_right outputFits, ite_eq_right inputFits]; rfl⟩

end
end SnappyAsm.X64.Block
