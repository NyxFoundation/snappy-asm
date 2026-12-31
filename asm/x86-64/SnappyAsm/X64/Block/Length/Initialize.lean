import SnappyAsm.X64.Block.Length.Frame

namespace SnappyAsm.X64.Block.Length

open Kraken.X64

open Kraken (WellFormedLayout)

section
variable {P : Program} [WellFormedLayout P] [CoreLayout P]
local notation "exe" => Kraken.Program.toExecutable P

theorem initialize_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.pc = (exe).addrOf 5 ∧
        st.data.regs.rsi.toBitVec = qwordAt C 10 ∧
        st.data.regs.rdx.toBitVec = qwordAt C 10 + qwordAt C 11 ∧
        st.data.regs.r8.toBitVec = qwordAt C 10)
      ⟨s, (exe).addrOf 0⟩ := by
  obtain ⟨name, entry⟩ := CoreLayout.entry (P := P)
  refine label_step entry ?_
  refine load_step 10 (CoreLayout.code _ (by decide) (by decide)) hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) ?_
  refine load_step 11 (CoreLayout.code _ (by decide) (by decide)) hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine move_step (CoreLayout.code _ (by decide) (by decide)) rfl ?_
  refine add_step (CoreLayout.code _ (by decide) (by decide)) rfl ?_
  intro f
  exact Eventually.done _ ⟨rfl, rfl, rfl, BitVec.add_comm _ _, rfl⟩

end
end SnappyAsm.X64.Block.Length
