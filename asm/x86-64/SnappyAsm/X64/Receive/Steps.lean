import SnappyAsm.X64.Receive.Program
import SnappyAsm.X64.Block.MemorySteps
import SnappyAsm.X64.Frame.CrcFold.Correctness

/-! # Calls and the stack, one rule each -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Std.ExtHashMap

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64} {R : Mem 64 → Prop}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- `pushq %r`: the eight bytes below the stack pointer have to be owned. -/
theorem push_step {r : Reg64} (hd : P[i]? = some (ins (.push (.reg (.low r .W64)))))
    (hm : m =⋆ Owned 8 (g.get64 .rsp - 8#64) ⋆ R)
    (h : ∀ m', (m' =⋆ Eq ((Int.toBytes 8 (g.get64 r).toInt).At (g.get64 .rsp - 8#64)) ⋆ R) →
      Runs ⟨stateOf s (g.set64 .rsp (g.get64 .rsp - 8#64)) f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  obtain ⟨bs, len, hm⟩ := Owned.elim hm
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    Kraken.Effects.All]
  change (MachineData.store (w := .W64)
    (stateOf s (g.set64 .rsp (g.get64 .rsp - 8#64)) f m) (g.get64 .rsp - 8#64)
    (g.get (.low r .W64)) _).All _
  rw [get_low, store_sep (stateOf s _ f m) _ .W64 _ _ bs R hm len, Kraken.Effects.All_require_write_access]
  exact h _ (Mem.storeInt_sep _ 8 _ _ m ⟨hm, len⟩ _)

/-- `popq %r`. -/
theorem pop_step {r : Reg64} {v : BitVec 64}
    (hd : P[i]? = some (ins (.pop (.reg (.low r .W64)))))
    (hm : m =⋆ Eq ((Int.toBytes 8 v.toInt).At (g.get64 .rsp)) ⋆ R)
    (h : Runs ⟨stateOf s ((g.set64 .rsp (g.get64 .rsp + 8#64)).set64 r v) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  change (MachineData.load (stateOf s g f m) (g.get64 .rsp) .W64 _).All _
  rw [load_sep (stateOf s g f m) _ .W64 _ _ _ hm (Int.toBytes_length _ _),
    Kraken.Effects.All_require_read_access]
  have e : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 v.toInt)) = v :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  show Runs ⟨stateOf s ((g.set64 .rsp (g.get64 .rsp + 8#64)).set64 r (BitVec.ofInt 64 _)) f m, _⟩
  rw [e]
  exact h

/-- `call l`: the address after it is on the stack. -/
theorem call_step {l : String} (k : Nat) (hd : P[i]? = some (call l))
    (hk : P.findIdx? (·.isLabel l) = some k)
    (hm : m =⋆ Owned 8 (g.get64 .rsp - 8#64) ⋆ R)
    (h : ∀ m', (m' =⋆ RetCell ((exe).addrOf (i + 1)) (g.get64 .rsp - 8#64) ⋆ R) →
      Runs ⟨stateOf s (g.set64 .rsp (g.get64 .rsp - 8#64)) f m', (exe).addrOf k⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  obtain ⟨bs, len, hm⟩ := Owned.elim hm
  refine step_at hd ?_
  rw [← Labels.label!_of_label? (label?_eq_some_addrOf hk)] at h
  letI := (exe).labels
  show Kraken.Effects.All _ (MachineData.store
    (stateOf s (g.set64 .rsp (g.get64 .rsp - 8#64)) f m) (g.get64 .rsp - 8#64) (w := .W64)
    ((exe).addrOf (i + 1)).toBitVec
    (fun s => .done ⟨s, Int64.ofBitVec (Int64.toBitVec ((exe).addrOf (i + 1) +
      (Labels.label! l - (exe).addrOf (i + 1))))⟩))
  rw [Int64.ofBitVec_toBitVec, Int64.add_sub_cancel_left,
    store_sep (stateOf s _ f m) _ .W64 _ _ bs R hm len, Kraken.Effects.All_require_write_access]
  exact h _ (Mem.storeInt_sep _ 8 _ _ m ⟨hm, len⟩ _)

/-- `movzbq %al, %r`. -/
theorem movzx_al_step {r : Reg64}
    (hd : P[i]? = some (ins (.movzx (w' := .W8) (.reg (.low r .W64)) (.reg .al))))
    (h : Runs ⟨stateOf s (g.set64 r (((g.get64 .rax).setWidth 8).zeroExtend 64)) f m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  have e : g.get .al = (g.get64 .rax).setWidth 8 := by
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, BitVec.extractLsb']
  show Runs ⟨stateOf s (g.set64 r ((g.get .al).zeroExtend 64)) f m, _⟩
  rw [e]
  exact h
end

/-! ## A called program inside a longer one -/

/-- A run of a part, at its own addresses, is a run of the whole. -/
theorem lift_part (pre part post : Program) [l : WellFormedLayout (pre ++ (part ++ post))]
    (closed : part.LabelClosed) (rest : (part ++ post).LabelClosed)
    (Q : MachineState → Prop) (init : MachineState)
    (h : letI := (l.drop pre).take part
      Eventually (step1 (Kraken.Program.toExecutable part)) Q init) :
    Eventually (step1 (Kraken.Program.toExecutable (pre ++ (part ++ post)))) Q init :=
  letI := l.drop pre
  Eventually.append_right pre (part ++ post) rest Q init
    (Eventually.append_left part post closed Q init h)

/-- The whole starts where its first part does, and a later part where the parts before it end. -/
theorem first_address (part post : Program) [l : WellFormedLayout (part ++ post)] :
    (Kraken.Program.toExecutable (part ++ post)).addrOf 0 =
      (letI := l.take part; (Kraken.Program.toExecutable part).addrOf 0) := by
  rw [Kraken.Executable.addrOf_zero, Kraken.Executable.addrOf_zero]
  rfl

theorem part_address (pre part post : Program) [l : WellFormedLayout (pre ++ (part ++ post))] :
    (Kraken.Program.toExecutable (pre ++ (part ++ post))).addrOf pre.length =
      (letI := (l.drop pre).take part; (Kraken.Program.toExecutable part).addrOf 0) := by
  letI := l.drop pre
  rw [← first_address part post]
  exact (Kraken.Program.addrOf_drop pre (part ++ post) 0 (l := l.toLayout)).symm

end SnappyAsm.X64.Receive
