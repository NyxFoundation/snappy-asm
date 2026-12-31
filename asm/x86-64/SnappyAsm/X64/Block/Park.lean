import SnappyAsm.X64.Block.BodyState
import SnappyAsm.X64.Block.FastSteps
import SnappyAsm.X64.Block.Abi

/-! # The five callee-saved registers the fast path uses

They wait in XMM1 to XMM5 while a block is decoded, and come back on the way out. -/

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open Frame.CrcFold (getX setX getX_setX_self getX_setX_ne)
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The value of a register held in a vector register. -/
def held (s : MachineData) (r : RegMm) : BitVec 64 := (getX s.zmms r).extractLsb' 0 64

/-- The registers `g` have the five values held in the vector registers of `s`. -/
structure Unparked (s : MachineData) (g : Reg64s) : Prop where
  rbx : g.rbx.toBitVec = held s .mm1
  r12 : g.r12.toBitVec = held s .mm2
  r13 : g.r13.toBitVec = held s .mm3
  r14 : g.r14.toBitVec = held s .mm4
  r15 : g.r15.toBitVec = held s .mm5

theorem held_of_body {s t : MachineData} (saved : bodySaved t = bodySaved s) (r : RegMm)
    (other : r ≠ .mm0) : held t r = held s r := by
  have zmms := congrArg MachineData.zmms saved
  change {t.zmms with zmm0 := zmmZero} = {s.zmms with zmm0 := zmmZero} at zmms
  have clear (z : RegZmms) : getX {z with zmm0 := zmmZero} r = getX z r := by
    delta getX
    cases r <;> first | rfl | exact absurd rfl other
  rw [held, held, ← clear t.zmms, zmms, clear]

theorem Unparked.of_body {s t : MachineData} {g : Reg64s} (saved : bodySaved t = bodySaved s)
    (h : Unparked t g) : Unparked s g :=
  ⟨h.rbx.trans (held_of_body saved _ (by decide)), h.r12.trans (held_of_body saved _ (by decide)),
    h.r13.trans (held_of_body saved _ (by decide)), h.r14.trans (held_of_body saved _ (by decide)),
    h.r15.trans (held_of_body saved _ (by decide))⟩

/-- The body keeps everything but its scratch; with the five registers back, that is what the
System V convention asks for. -/
theorem abiSaved_of_unparked {s t : MachineData} (saved : bodySaved t = bodySaved s)
    (before : Unparked s s.regs) (after : Unparked s t.regs) : abiSaved t = abiSaved s := by
  let put (m : MachineData) (g : Reg64s) : MachineData :=
    abiSaved {m with regs := {m.regs with
      rbx := g.rbx, r12 := g.r12, r13 := g.r13, r14 := g.r14, r15 := g.r15}}
  change put (bodySaved t) t.regs = put (bodySaved s) s.regs
  have rbx := UInt64.toBitVec_inj.mp (after.rbx.trans before.rbx.symm)
  have r12 := UInt64.toBitVec_inj.mp (after.r12.trans before.r12.symm)
  have r13 := UInt64.toBitVec_inj.mp (after.r13.trans before.r13.symm)
  have r14 := UInt64.toBitVec_inj.mp (after.r14.trans before.r14.symm)
  have r15 := UInt64.toBitVec_inj.mp (after.r15.trans before.r15.symm)
  simp only [put, saved, rbx, r12, r13, r14, r15]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem park_exec (s : MachineData) :
    Eventually (step1 exe) (fun st => st.pc = (exe).addrOf 43 ∧
      st.data.regs = s.regs ∧ st.data.dmem = s.dmem ∧ abiSaved st.data = abiSaved s ∧
      Unparked st.data st.data.regs) ⟨s, (exe).addrOf 396⟩ := by
  refine label_step rfl ?_
  refine Frame.CrcFold.movq_in_step rfl ?_
  refine Frame.CrcFold.movq_in_step rfl ?_
  refine Frame.CrcFold.movq_in_step rfl ?_
  refine Frame.CrcFold.movq_in_step rfl ?_
  refine Frame.CrcFold.movq_in_step rfl ?_
  refine jump_whole 43 rfl rfl ?_
  have low (v : BitVec 64) : (v.setWidth 128).extractLsb' 0 64 = v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
    have := v.isLt
    omega
  refine Eventually.done _ ⟨rfl, rfl, rfl, ?_, ?_⟩
  · delta setX; rfl
  · constructor <;>
      simp only [held, ne_eq, reduceCtorEq, not_false_eq_true, getX_setX_ne, getX_setX_self, low] <;>
      rfl

/-- What the way out leaves: only the five registers change, and they are the caller's. -/
def UnparkPost (s : MachineData) (st : MachineState) : Prop :=
  bodySaved st.data = bodySaved s ∧ Unparked s st.data.regs ∧ st.data.dmem = s.dmem ∧
  st.data.regs.r8 = s.regs.r8 ∧ st.data.regs.r9 = s.regs.r9 ∧ st.data.regs.r10 = s.regs.r10

theorem unpark_end (s : MachineData) :
    Eventually (step1 exe) (fun st => st.pc = (exe).addrOf 283 ∧ UnparkPost s st)
      ⟨s, (exe).addrOf 403⟩ := by
  refine label_step rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine jump_whole 283 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem unpark_malformed (s : MachineData) :
    Eventually (step1 exe) (fun st => st.pc = (exe).addrOf 291 ∧ UnparkPost s st)
      ⟨s, (exe).addrOf 410⟩ := by
  refine label_step rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine Frame.CrcFold.movq_out_step rfl rfl ?_
  refine jump_whole 291 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

end
end SnappyAsm.X64.Block
