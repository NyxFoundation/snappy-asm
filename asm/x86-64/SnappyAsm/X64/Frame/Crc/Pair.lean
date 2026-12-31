import SnappyAsm.X64.Frame.Crc.TableState

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec

set_option maxHeartbeats 1000000

theorem pair_code (j : Nat) (hj : j < 8) (k : Nat) (hk : k < 4) :
    tableProgram[9 + 6 * j + k]? = (pairCode j)[k]? := by
  have h : ∀ j : Fin 8, ∀ k : Fin 4,
      tableProgram[9 + 6 * j.val + k.val]? = (pairCode j.val)[k.val]? := by decide
  exact h ⟨j, hj⟩ ⟨k, hk⟩

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem pair4_exec (j : Nat) (hj : j < 8) (s : MachineData) (p : BitVec 64)
    (R : Mem 64 → Prop) (hm : s.dmem =⋆ Eq (crcTableBytes.At p) ⋆ R)
    (hp : s.regs.r8.toBitVec = p) :
    Eventually (step1 exe)
      (fun st => workSaved st.data = workSaved s ∧ st.pc = (exe).addrOf (13 + 6 * j) ∧
        st.data.regs.rax = s.regs.rax ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r10.toBitVec = ((s.regs.r10.toBitVec.setWidth 32 ^^^
          crcTableEntry (15 - j) (lowByte s.regs.rax.toBitVec).toNat).zeroExtend 64) ∧
        st.data.regs.r9.toBitVec = ((s.regs.r9.toBitVec.setWidth 32 ^^^
          crcTableEntry (7 - j) (lowByte s.regs.rdx.toBitVec).toNat).zeroExtend 64))
      ⟨s, (exe).addrOf (9 + 6 * j)⟩ := by
  refine movzx32_step (pair_code j hj 0 (by decide)) ?_
  refine xor_table_step (15 - j) (lowByte s.regs.rax.toBitVec).toNat (by omega)
    (UInt8.toNat_lt _) (pair_code j hj 1 (by decide)) hm ?_ ?_
  · change s.regs.r8.toBitVec + _ + _ = _
    rw [hp]
    exact byte_index_address _ _ _
  intro f1
  refine movzx32_step (by simpa [Nat.add_assoc, pairCode] using pair_code j hj 2 (by decide)) ?_
  refine xor_table_step (7 - j) (lowByte s.regs.rdx.toBitVec).toNat (by omega)
    (UInt8.toNat_lt _) (by simpa [Nat.add_assoc, pairCode] using pair_code j hj 3 (by decide)) hm ?_ ?_
  · change s.regs.r8.toBitVec + _ + _ = _
    rw [hp]
    exact byte_index_address _ _ _
  intro f2
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  exact congrArg (exe).addrOf (by omega)

theorem shift_pair_exec (j : Nat) (hj : j < 7) (s : MachineData) :
    Eventually (step1 exe)
      (fun st => workSaved st.data = workSaved s ∧ st.pc = (exe).addrOf (15 + 6 * j) ∧
        st.data.regs.rax.toBitVec = s.regs.rax.toBitVec >>> 8 ∧
        st.data.regs.rdx.toBitVec = s.regs.rdx.toBitVec >>> 8 ∧
        st.data.regs.r10 = s.regs.r10 ∧ st.data.regs.r9 = s.regs.r9)
      ⟨s, (exe).addrOf (13 + 6 * j)⟩ := by
  have code : ∀ j : Fin 7,
      tableProgram[13 + 6 * j.val]? = some (ins (.shr (.reg .rax) (.imm8 (.int64 8)))) ∧
      tableProgram[14 + 6 * j.val]? = some (ins (.shr (.reg .rdx) (.imm8 (.int64 8)))) := by decide
  refine shr8_step (code ⟨j, hj⟩).1 ?_
  intro f1
  refine shr8_step (by
    rw [show 13 + 6 * j + 1 = 14 + 6 * j by omega]
    exact (code ⟨j, hj⟩).2) ?_
  intro f2
  refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  exact congrArg (exe).addrOf (by omega)

end
end SnappyAsm.X64.Frame.Crc
