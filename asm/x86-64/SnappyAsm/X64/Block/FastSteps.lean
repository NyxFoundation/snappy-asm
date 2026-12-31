import SnappyAsm.X64.Block.VectorMemory
import SnappyAsm.X64.Block.RepeatBits
import SnappyAsm.X64.Frame.CrcFold.VectorSteps

/-! # The instructions only the fast path uses, one rule each -/

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The address of `d(%a,%b)`. -/
theorem sum_eq (g b a : BitVec 64) (d : Int64) (h : g + b + d.toBitVec = a) :
    (BitVec.ofInt 64 ((g.extractLsb' 0 64).toInt + (b.extractLsb' 0 64).toInt *
      ((1 : Nat) : Int) + d.toInt)).zeroExtend 64 = a := by
  rw [← h]
  simp [BitVec.ofInt_add]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- `leaq d(%a,%b), %r`. -/
theorem lea_sum_step {r a b : Reg64} {d : Int64}
    (code : P[i]? = some (ins (.lea (.low r .W64) (sumOf a b d))))
    {v : BitVec 64} (value : g.get64 a + g.get64 b + d.toBitVec = v)
    (next : Runs ⟨stateOf s (g.set64 r v) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst value
  refine step_at code ?_
  rw [← sum_eq _ _ _ d rfl] at next
  exact next

/-- `cmove %a, %r`, when the zero flag says whether `c` holds. -/
theorem cmovz_step {r a : Reg64} {c : Prop} [Decidable c]
    (code : P[i]? = some (ins (.cmovcc .z (.low r .W64) (.reg (.low a .W64)))))
    (zero : f.zf = decide c)
    (next : Runs ⟨stateOf s (g.set64 r (if c then g.get64 a else g.get64 r)) f m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  rw [← get_low, ← get_low] at next
  have same : (if CondCode.z.interp f = true then g.get (.low a .W64) else g.get (.low r .W64)) =
      (if c then g.get (.low a .W64) else g.get (.low r .W64)) := by
    simp only [CondCode.interp, zero, decide_eq_true_eq]
  rw [← same] at next
  exact next

theorem shr16_step {a : Reg64}
    (code : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 16)))))
    (next : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a >>> 16)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at code ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  simpa [Kraken.Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using next _

/-- `jmp l`, from a state that is not written with its parts. -/
theorem jump_whole {l : String} (k : Nat)
    (code : P[i]? = some (ins (.jmp (.rel (.sub (.label l) .after_current_instruction)))))
    (target : P.findIdx? (·.isLabel l) = some k) (next : Runs ⟨s, (exe).addrOf k⟩) :
    Runs ⟨s, (exe).addrOf i⟩ :=
  jump_step (s := s) (g := s.regs) (f := s.status) (m := s.dmem) k code target next

/-- `imulq %b, %a`. -/
theorem imul_step {a b : Reg64}
    (code : P[i]? = some (ins (.imul none (.reg (.low a .W64)) (.reg (.low b .W64)))))
    {v : BitVec 64} (value : g.get64 a * g.get64 b = v)
    (next : ∀ f', Runs ⟨stateOf s (g.set64 a v) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst value
  rw [← get_low, ← get_low] at next
  refine step_at code ?_
  intro sf zf af pf
  exact next _

end
end SnappyAsm.X64.Block
