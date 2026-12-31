import SnappyAsm.X64.Frame.Crc.NarrowSteps

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout Labels label! label?_eq_some_addrOf)

theorem rip_address (next target : Int64) :
    (BitVec.ofInt 64 (next.toInt + 0 + (target - next).toInt)).zeroExtend 64 =
      target.toBitVec := by
  simp only [Int.add_zero, BitVec.ofInt_add, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  simp only [Int64.toInt, BitVec.ofInt_toInt]
  rw [Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

theorem lea_rip_step {r : Reg64} {label : String} (k : Nat)
    (hd : P[i]? = some (ins (.lea (.low r .W64)
      ⟨some .rip, none, .sub (.label label) .after_current_instruction⟩)))
    (hk : P.findIdx? (·.isLabel label) = some k)
    (h : Runs ⟨stateOf s (g.set64 r ((exe).addrOf k).toBitVec) f m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  letI := (exe).labels
  rw [← Labels.label!_of_label? (label?_eq_some_addrOf hk),
    ← rip_address ((exe).addrOf (i + 1)) (label! label)] at h
  exact h

end
end SnappyAsm.X64.Frame.Crc
