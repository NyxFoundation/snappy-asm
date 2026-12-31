import SnappyAsm.X64.Frame.U24.Read
import SnappyAsm.X64.Frame.U24.Write

open SnappyAsm.Spec

namespace SnappyAsm.X64.Frame.U24

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

section
variable [WellFormedLayout writeProgram]
local notation "exe" => Kraken.Program.toExecutable writeProgram

theorem write_dispatch (s : MachineData) (v : BitVec 64) (a b c : UInt8)
    (p : BitVec 64) (R : Mem 64 → Prop)
    (hm : s.dmem =⋆ Eq ([a, b, c].At p) ⋆ R)
    (hdx : s.regs.rdx.toBitVec = p) (hax : s.regs.rax.toBitVec = v)
    (hc : s.regs.r10 = 0) (hz : s.regs.r11 = 0) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.pc = (exe).addrOf 18 ∧
        (st.data.dmem =⋆ Eq ((writeOutput v [a, b, c]).At p) ⋆ R) ∧
        st.data.regs.rax.toBitVec = writeStatus v ∧
        st.data.regs.r10.toBitVec = writeCount v ∧ st.data.regs.r11 = 0)
      ⟨s, (exe).addrOf (if v.toNat < 2 ^ 24 then 7 else 15)⟩ := by
  by_cases hv : v.toNat < 2 ^ 24
  · rw [ite_eq_left hv]
    refine eventually_trans _ _ _ _ (write_bytes s v a b c p R hm hdx hax) ?_
    rintro ⟨t, pc⟩ ⟨hk, rfl, hout, hr⟩
    refine eventually_weaken _ _ _ _ ?_ (write_success t (hr.trans hz))
    rintro st ⟨hkeep, hmem, hpc, ha, hn, hz'⟩
    refine ⟨hkeep.trans hk, hpc, ?_, ?_, ?_, hz'⟩
    · simpa only [writeOutput, writeU24, hv, ↓reduceIte, Option.getD_some, hmem] using hout
    · simp only [writeStatus, hv, ↓reduceIte, ha]; rfl
    · simp only [writeCount, hv, ↓reduceIte, hn]; rfl
  · rw [ite_eq_right hv]
    refine eventually_weaken _ _ _ _ ?_ (write_overflow s hc hz)
    rintro st ⟨hk, hmem, hpc, ha, hn, hz'⟩
    refine ⟨hk, hpc, ?_, ?_, ?_, hz'⟩
    · simpa only [writeOutput, writeU24, hv, ↓reduceIte, Option.getD_none, hmem] using hm
    · simp only [writeStatus, hv, ↓reduceIte, ha]; rfl
    · simp only [writeCount, hv, ↓reduceIte, hn]; rfl

theorem write_finish (initial s : MachineData) (C : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (v : BitVec 64) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hc : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (hk : saved s = saved initial) (ha : s.regs.rax.toBitVec = writeStatus v)
    (hn : s.regs.r10.toBitVec = writeCount v) (hz : s.regs.r11 = 0) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((writeResults C (writeStatus v) (writeCount v) 0#64).At p) ⋆ R)
        ra initial st.data ∧ st.data.regs.rax.toBitVec = writeStatus v)
      ⟨s, (exe).addrOf 18⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (return_exec 18 (by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl) s C p ra R hC hdi hc)
  rintro st ⟨hpc, hr, hax⟩
  refine ⟨hpc, ?_, (congrArg UInt64.toBitVec hax).trans ha⟩
  simpa only [ha, hn, hz, show (0 : UInt64).toBitVec = 0#64 from rfl] using ret_saved hk hr

/-- Total refinement on every u64 value: exact three-byte write below 2^24,
otherwise explicit overflow with untouched output; context/frame and SysV saved. -/
theorem writeU24_spec (C : List UInt8) (a b c : UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆
        (Eq ([a, b, c].At (qwordAt C 11)) ⋆ R)) ra s ∧ s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C (writeStatus (qwordAt C 10))
          (writeCount (qwordAt C 10)) 0#64).At p) ⋆
          (Eq ((writeOutput (qwordAt C 10) [a, b, c]).At (qwordAt C 11)) ⋆ R))
        ra s t ∧ t.regs.rax.toBitVec = writeStatus (qwordAt C 10)) := by
  rintro s ⟨hc, hdi⟩
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (write_initialize s C p _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨ht, htmem, rfl, hax, hdx, hn, hz⟩
  have hb := hm
  rw [sep_comm_l (Eq (C.At p)), sep_comm_l (RetCell ra s.regs.rsp.toBitVec)] at hb
  rw [← htmem] at hb
  refine eventually_trans _ _ _ _
    (write_dispatch t (qwordAt C 10) a b c (qwordAt C 11) _ hb hdx hax hn hz) ?_
  rintro ⟨u, pc⟩ ⟨hu, rfl, hout, ha, hn', hz'⟩
  have hk := hu.trans ht
  have hmret := swap hout
  rw [sep_comm_l (Eq ((writeOutput (qwordAt C 10) [a, b, c]).At (qwordAt C 11)))] at hmret
  have hcall := call_after hk hc hmret
  have hdi' : u.regs.rdi.toBitVec = p :=
    (congrArg (fun v => v.regs.rdi.toBitVec) hk).trans hdi
  exact write_finish s u C p ra _ (qwordAt C 10) hC hdi' hcall hk ha hn' hz'

end
end SnappyAsm.X64.Frame.U24
