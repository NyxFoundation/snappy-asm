import SnappyAsm.X64.Frame.U24.WriteBytes
import SnappyAsm.X64.Frame.Return

open SnappyAsm.Spec

namespace SnappyAsm.X64.Frame.U24

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

section
variable [WellFormedLayout writeProgram]
local notation "exe" => Kraken.Program.toExecutable writeProgram

theorem write_initialize (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧
        st.pc = (exe).addrOf (if (qwordAt C 10).toNat < 2 ^ 24 then 7 else 15) ∧
        st.data.regs.rax.toBitVec = qwordAt C 10 ∧
        st.data.regs.rdx.toBitVec = qwordAt C 11 ∧
        st.data.regs.r10 = 0 ∧ st.data.regs.r11 = 0)
      ⟨s, (exe).addrOf 0⟩ := by
  refine label_step rfl ?_
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  dsimp only [stateOf, Reg64s.get64, Reg64s.set64]
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hc
  refine jae_step 15 rfl rfl hc ?_ ?_
  · intro hv
    change ¬ (qwordAt C 10).toNat < 2 ^ 24 at hv
    exact Eventually.done _ ⟨rfl, rfl, by simp [hv], rfl, rfl, rfl, rfl⟩
  · intro hv
    change (qwordAt C 10).toNat < 2 ^ 24 at hv
    exact Eventually.done _ ⟨rfl, rfl, by simp [hv], rfl, rfl, rfl, rfl⟩

def writeOutput (v : BitVec 64) (old : List UInt8) : List UInt8 :=
  (writeU24 v).getD old

def writeStatus (v : BitVec 64) : BitVec 64 := if v.toNat < 2 ^ 24 then 0 else 1
def writeCount (v : BitVec 64) : BitVec 64 := if v.toNat < 2 ^ 24 then 3 else 0

theorem write_success (s : MachineData) (hz : s.regs.r11 = 0) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧
        st.pc = (exe).addrOf 18 ∧ st.data.regs.rax = 0 ∧
        st.data.regs.r10 = 3 ∧ st.data.regs.r11 = 0)
      ⟨s, (exe).addrOf 12⟩ := by
  refine const_step rfl rfl ?_
  refine const_step rfl rfl ?_
  refine jump_step 17 rfl rfl ?_
  refine label_step rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, hz⟩

theorem write_overflow (s : MachineData) (hc : s.regs.r10 = 0) (hz : s.regs.r11 = 0) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧
        st.pc = (exe).addrOf 18 ∧ st.data.regs.rax = 1 ∧
        st.data.regs.r10 = 0 ∧ st.data.regs.r11 = 0)
      ⟨s, (exe).addrOf 15⟩ := by
  refine label_step rfl ?_
  refine const_step rfl rfl ?_
  refine label_step rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, hc, hz⟩

end
end SnappyAsm.X64.Frame.U24
