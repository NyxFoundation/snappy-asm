import SnappyAsm.X64.Block.TagParse
import SnappyAsm.X64.Block.LiteralBlocks
import SnappyAsm.X64.Block.Backref
import SnappyAsm.Spec.Block.ValueBounds

namespace SnappyAsm.X64.Block

open Kraken.X64
open Std.ExtHashMap

/-- State retained across each tag, including the end and output-base registers and the vector
registers that hold the caller's RBX and R12 to R15. Those five and XMM0 are scratch. -/
def bodySaved (s : MachineData) : MachineData :=
  {s with
    regs := {s.regs with
      rax := 0, rbx := 0, rcx := 0, rsi := 0, r8 := 0, r10 := 0, r11 := 0, r12 := 0, r13 := 0,
      r14 := 0, r15 := 0}
    status := .mk false false false false false false
    zmms := {s.zmms with zmm0 := zmmZero}
    dmem := ∅}

structure BodyRegisters (s : MachineData) (p q : BitVec 64)
    (inputSize outputSize declared offset : Nat) : Prop where
  cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset
  finish : s.regs.rdx.toBitVec = p + .ofNat 64 inputSize
  output : s.regs.r8.toBitVec = q + .ofNat 64 outputSize
  base : s.regs.r9.toBitVec = q
  remaining : s.regs.r10.toBitVec = .ofNat 64 (declared - outputSize)

theorem BodyRegisters.with_flags {s : MachineData} {p q : BitVec 64}
    {inputSize outputSize declared offset : Nat}
    (h : BodyRegisters s p q inputSize outputSize declared offset) (f : StatusFlags) :
    BodyRegisters {s with status := f} p q inputSize outputSize declared offset :=
  ⟨h.cursor, h.finish, h.output, h.base, h.remaining⟩

theorem BodyRegisters.after_parse {s t : MachineData} {p q : BitVec 64}
    {inputSize outputSize declared offset next : Nat}
    (h : BodyRegisters s p q inputSize outputSize declared offset)
    (saved : Length.varintSaved t = Length.varintSaved s)
    (cursor : t.regs.rsi.toBitVec = p + .ofNat 64 next) :
    BodyRegisters t p q inputSize outputSize declared next :=
  ⟨cursor, (congrArg (fun v => v.regs.rdx.toBitVec) saved).trans h.finish,
    (congrArg (fun v => v.regs.r8.toBitVec) saved).trans h.output,
    (congrArg (fun v => v.regs.r9.toBitVec) saved).trans h.base,
    (congrArg (fun v => v.regs.r10.toBitVec) saved).trans h.remaining⟩

theorem bodySaved_of_varint {s t : MachineData}
    (saved : Length.varintSaved t = Length.varintSaved s) : bodySaved t = bodySaved s := by
  have h := congrArg bodySaved saved
  exact h

theorem bodySaved_of_copy {s t : MachineData}
    (saved : copySaved t = copySaved s) : bodySaved t = bodySaved s := by
  have h := congrArg bodySaved saved
  exact h

theorem bodySaved_of_back {s t : MachineData}
    (saved : backSaved t = backSaved s) : bodySaved t = bodySaved s := by
  have h := congrArg bodySaved saved
  exact h

end SnappyAsm.X64.Block
