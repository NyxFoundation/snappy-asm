import SnappyAsm.X64.Common.Machine.Bits
import SnappyAsm.X64.Frame.ByteMemory

namespace SnappyAsm.X64.Frame

open Kraken.X64

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- All caller-clobbered registers used by the leaves are erased for comparison.
Memory has a separate ownership postcondition; everything else is preserved. -/
def saved (s : MachineData) : MachineData :=
  { s with
    regs := { s.regs with
      rax := 0, rcx := 0, rdx := 0, rsi := 0, r8 := 0, r9 := 0, r10 := 0, r11 := 0 }
    status := .mk false false false false false false
    dmem := ∅ }

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem xor_step {a b : Reg64}
    (hd : P[i]? = some (ins (.xor (.reg (.low a .W64)) (.reg (.low b .W64)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a ^^^ g.get64 b)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low, ← get_low] at h
  intro af
  exact h _

theorem and_step {a b : Reg64}
    (hd : P[i]? = some (ins (.and (.reg (.low a .W64)) (.reg (.low b .W64)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a &&& g.get64 b)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low, ← get_low] at h
  intro af
  exact h _

theorem neg_step {a : Reg64}
    (hd : P[i]? = some (ins (.neg (.reg (.low a .W64)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (-g.get64 a)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low] at h
  exact h _

end
end SnappyAsm.X64.Frame
