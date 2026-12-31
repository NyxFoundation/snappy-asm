import SnappyAsm.X64.Frame.Crc.Program
import SnappyAsm.X64.Frame.Shifts
import SnappyAsm.Spec.Frame

namespace SnappyAsm.X64.Frame.Crc
open Kraken (WellFormedLayout)
open SnappyAsm.Spec

/-- Only the accumulator, scratch register and arithmetic flags may change. -/
def bitSaved (s : MachineData) : MachineData :=
  { s with regs := { s.regs with rax := 0, r10 := 0 }
           status := .mk false false false false false false }

theorem bit_arithmetic (c : BitVec 32) :
    ((c.zeroExtend 64 >>> 1) ^^^ ((-(c.zeroExtend 64 &&& 1#64)) &&& 0x82f63b78#64)) =
      (crcBit c).zeroExtend 64 := by
  simp only [crcBit, BitVec.and_one_eq_setWidth_ofBool_getLsbD,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  cases c.getLsbD 0 <;> simp [BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64)]

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

theorem bit_exec (i : Nat) (code : ∀ j, j < 6 → P[i + j]? = bitCode[j]?)
    (s : MachineData) (c : BitVec 32) (hc : s.regs.r10.toBitVec = c.zeroExtend 64)
    (hp : s.regs.r9.toBitVec = 0x82f63b78#64) :
    Eventually (step1 exe)
      (fun st => bitSaved st.data = bitSaved s ∧ st.pc = (exe).addrOf (i + 6) ∧
        st.data.regs.r10.toBitVec = (crcBit c).zeroExtend 64)
      ⟨s, (exe).addrOf i⟩ := by
  refine move_step (code 0 (by decide)) hc ?_
  refine and_const_step (code 1 (by decide)) ?_
  intro f1
  refine neg_step (by simpa [Nat.add_assoc, bitCode] using code 2 (by decide)) ?_
  intro f2
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine and_step (by simpa [Nat.add_assoc, bitCode] using code 3 (by decide)) ?_
  intro f3
  refine shr1_step (by simpa [Nat.add_assoc, bitCode] using code 4 (by decide)) ?_
  intro f4
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine xor_step (by simpa [Nat.add_assoc, bitCode] using code 5 (by decide)) ?_
  intro f5
  refine Eventually.done _ ⟨rfl, by simp only [Nat.add_assoc], ?_⟩
  change (s.regs.r10.toBitVec >>> 1) ^^^
    ((-(c.zeroExtend 64 &&& 1#64)) &&& s.regs.r9.toBitVec) = _
  rw [hc, hp, bit_arithmetic]

end
end SnappyAsm.X64.Frame.Crc
