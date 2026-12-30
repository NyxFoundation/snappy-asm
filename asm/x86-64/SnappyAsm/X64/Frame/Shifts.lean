import SnappyAsm.X64.Frame.Machine

namespace SnappyAsm.X64.Frame
open Kraken (WellFormedLayout)

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem shr1_step {a : Reg64}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 1)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a >>> 1)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

theorem shr8_step {a : Reg64}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 8)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a >>> 8)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

theorem shr15_step {a : Reg64}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 15)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a >>> 15)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

theorem shl8_step {a : Reg64}
    (hd : P[i]? = some (ins (.shl (.reg (.low a .W64)) (.imm8 (.int64 8)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a <<< 8)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

theorem shl16_step {a : Reg64}
    (hd : P[i]? = some (ins (.shl (.reg (.low a .W64)) (.imm8 (.int64 16)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a <<< 16)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

theorem shl17_step {a : Reg64}
    (hd : P[i]? = some (ins (.shl (.reg (.low a .W64)) (.imm8 (.int64 17)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a <<< 17)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  intro af of
  simpa [Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

end
end SnappyAsm.X64.Frame
