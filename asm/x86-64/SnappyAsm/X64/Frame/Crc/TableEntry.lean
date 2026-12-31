import SnappyAsm.X64.Frame.Crc.Finish

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec

set_option maxRecDepth 4096

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem initialize_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧ st.pc = (exe).addrOf 5 ∧
        st.data.regs.rsi.toBitVec = qwordAt C 10 ∧ st.data.regs.r11.toBitVec = qwordAt C 11 ∧
        st.data.regs.r10.toBitVec = (0xffffffff#32).zeroExtend 64 ∧
        st.data.regs.r8.toBitVec = ((exe).addrOf 91).toBitVec) ⟨s, (exe).addrOf 0⟩ := by
  refine label_step rfl ?_
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  refine lea_rip_step 91 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem select_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => ∃ f, st.data = { s with status := f } ∧
        st.pc = (exe).addrOf (loopStart s.regs.r11.toNat)) ⟨s, (exe).addrOf 5⟩ := by
  refine cmp_const_step rfl rfl rfl ?_
  intro f _ hcf
  refine jb_step 64 rfl rfl hcf ?_ ?_
  · intro hlt
    change s.regs.r11.toNat < 16 at hlt
    exact Eventually.done _ ⟨f, rfl, by simp only [loopStart, hlt, ↓reduceIte]⟩
  · intro hge
    change ¬ s.regs.r11.toNat < 16 at hge
    exact Eventually.done _ ⟨f, rfl, by simp only [loopStart, hge, ↓reduceIte]⟩

theorem reload_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧ st.pc = (exe).addrOf 77 ∧
        st.data.regs.r10 = s.regs.r10 ∧ st.data.regs.r11.toBitVec = qwordAt C 11)
      ⟨s, (exe).addrOf 75⟩ := by
  refine label_step rfl ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

end
end SnappyAsm.X64.Frame.Crc
