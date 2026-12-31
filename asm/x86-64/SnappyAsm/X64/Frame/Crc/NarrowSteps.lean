import SnappyAsm.X64.Frame.Crc.TableMemory

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec

theorem get_low32 (g : Reg64s) (r : Reg64) : g.get (r32 r) = (g.get64 r).setWidth 32 := by
  simp [Reg64s.get, Reg.base, Reg.offset, r32, BitVec.take, BitVec.drop]
  rfl

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem xor32_step {a b : Reg64}
    (hd : P[i]? = some (ins32 (.xor (.reg (r32 a)) (.reg (r32 b)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a
      (((g.get64 a).setWidth 32 ^^^ (g.get64 b).setWidth 32).zeroExtend 64)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low32, ← get_low32] at h
  intro af
  exact h _

theorem movzx32_step {a b : Reg64}
    (hd : P[i]? = some (ins32 (.movzx (w' := .W8) (.reg (r32 a)) (.reg (.low b .W8)))))
    (h : Runs ⟨stateOf s (g.set64 a (((g.get64 b).setWidth 8).zeroExtend 64)) f m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  dsimp [ins32, Directive.interp, Instr.interp, Operation.interp,
    RegOrMem.interp, Reg.interp, MachineData.set, MachineData.setReg, Reg64s.set,
    r32, Kraken.Effects.All, Kraken.require_access]
  change Runs ⟨stateOf s (g.set64 a
    (((g.get (.low b .W8)).setWidth 32).setWidth 64)) f m,
      (exe).addrOf (i + 1)⟩
  simpa [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take,
    BitVec.zeroExtend_eq_setWidth, BitVec.extractLsb'] using h

theorem xor_table_step {r indexReg : Reg64} {p : BitVec 64} {R : Mem 64 → Prop}
    (slice index : Nat) (hs : slice < 16) (hi : index < 256)
    (hd : P[i]? = some (ins32 (.xor (.reg (r32 r)) (.mem (indexAt indexReg slice)))))
    (hm : m =⋆ Eq (crcTableBytes.At p) ⋆ R)
    (ha : g.get64 .r8 + g.get64 indexReg * 4#64 + (Int64.ofNat (slice * 1024)).toBitVec =
      p + BitVec.ofNat 64 (4 * (256 * slice + index)))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 r
      (((g.get64 r).setWidth 32 ^^^ crcTableEntry slice index).zeroExtend 64)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  dsimp [ins32, Directive.interp, Instr.interp, Operation.interp,
    Operand.interp, RegOrMem.interp, r32, Kraken.Effects.All]
  refine all_table_load (s := stateOf s g f m) slice index hs hi hm (index4_eq _ _ _ _ ha) ?_
  intro af
  rw [← get_low32] at h
  exact h _

end
end SnappyAsm.X64.Frame.Crc
