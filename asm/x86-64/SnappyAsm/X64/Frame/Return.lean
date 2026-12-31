import SnappyAsm.X64.Frame.Machine
import SnappyAsm.X64.Common.Context

namespace SnappyAsm.X64.Frame

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

def returnCode : Program :=
  [ins (.mov (.mem (at_ .rdi 80)) (.reg .rax)),
   ins (.mov (.mem (at_ .rdi 88)) (.reg .r10)),
   ins (.mov (.mem (at_ .rdi 96)) (.reg .r11)), ins .ret]

theorem context_preserved (C : List UInt8) (a b c : BitVec 64) (j : Nat)
    (hC : C.length = 256) (h10 : j ≠ 10) (h11 : j ≠ 11) (h12 : j ≠ 12) :
    qwordAt (writeResults C a b c) j = qwordAt C j := by
  have l1 := length_setQword (B := C) (j := 10) a (by omega)
  have l2 := length_setQword (B := setQword C 10 a) (j := 11) b (by omega)
  unfold writeResults
  rw [qwordAt_setQword_ne _ (by rw [l2, l1, hC]; decide) (by omega),
    qwordAt_setQword_ne _ (by rw [l1, hC]; decide) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega)]

theorem ret_saved {s t u : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (h : saved t = saved s) (hr : SysV.Ret 0 R ra t u) : SysV.Ret 0 R ra s u := by
  have hsp : t.regs.rsp = s.regs.rsp := congrArg (fun v => v.regs.rsp) h
  obtain ⟨rsp, df, ⟨b, p, r12, r13, r14, r15⟩, mem⟩ := hr
  refine ⟨?_, df, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hsp] using rsp
  · exact b.trans (congrArg (fun v => v.regs.rbx) h)
  · exact p.trans (congrArg (fun v => v.regs.rbp) h)
  · exact r12.trans (congrArg (fun v => v.regs.r12) h)
  · exact r13.trans (congrArg (fun v => v.regs.r13) h)
  · exact r14.trans (congrArg (fun v => v.regs.r14) h)
  · exact r15.trans (congrArg (fun v => v.regs.r15) h)
  · simpa only [hsp] using mem

theorem call_after {s t : MachineData} {P Q : Mem 64 → Prop} {ra : Int64}
    (h : saved t = saved s) (hc : SysV.Call 0 P ra s)
    (hm : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Q) : SysV.Call 0 Q ra t := by
  have hsp : t.regs.rsp = s.regs.rsp := congrArg (fun v => v.regs.rsp) h
  have hdf := congrArg MachineData.df h
  change t.df = s.df at hdf
  refine ⟨?_, hdf.trans hc.2.1, ?_⟩
  · simpa only [EntryAligned, hsp] using hc.1
  · simpa only [Reserve, Owned.zero, emp_sep, hsp] using hm

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

/-- Shared four-instruction publication and SysV return, for any leaf program. -/
theorem return_exec (i : Nat) (code : ∀ j, j < 4 → P[i + j]? = returnCode[j]?)
    (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hc : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((writeResults C s.regs.rax.toBitVec s.regs.r10.toBitVec
          s.regs.r11.toBitVec).At p) ⋆ R) ra s st.data ∧ st.data.regs.rax = s.regs.rax)
      ⟨s, (exe).addrOf i⟩ := by
  obtain ⟨_, hdf, hm⟩ := hc
  simp only [Owned.zero, emp_sep] at hm
  have hmC := swap hm
  have l1 := length_setQword (B := C) (j := 10) s.regs.rax.toBitVec (by omega)
  have l2 := length_setQword (B := setQword C 10 s.regs.rax.toBitVec) (j := 11)
    s.regs.r10.toBitVec (by omega)
  refine store_step (v := s.regs.rax.toBitVec) 10 (code 0 (by decide)) hmC
    (by omega) (by omega) (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) rfl ?_
  intro m1 hm1
  refine store_step (v := s.regs.r10.toBitVec) 11 (code 1 (by decide)) hm1
    (by omega) (by omega) (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) rfl ?_
  intro m2 hm2
  refine store_step (v := s.regs.r11.toBitVec) 12
    (by simpa [Nat.add_assoc, returnCode] using code 2 (by decide)) hm2 (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 96#64 = p + 96#64; rw [hdi]) rfl ?_
  intro m3 hm3
  refine ret_step (by simpa [Nat.add_assoc, returnCode] using code 3 (by decide)) (swap hm3) ?_
  refine ⟨rfl, ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, rfl⟩
  simp only [Owned.zero, emp_sep]
  exact Owned.intro (swap hm3) (Int.toBytes_length _ _)

end
end SnappyAsm.X64.Frame
