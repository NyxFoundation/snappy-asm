import SnappyAsm.X64.Frame.CrcFold.Part
import SnappyAsm.X64.Frame.Crc.Finish

/-! # The folding programs compute the masked checksum

Both are one program with a parameter, so there is one proof for them. -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

theorem ret_kept {s t u : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (h : Kept t s) (hr : SysV.Ret 0 R ra t u) : SysV.Ret 0 R ra s u := by
  have rsp : t.regs.rsp = s.regs.rsp := h.field Reg64s.rsp
  have rbx : t.regs.rbx = s.regs.rbx := h.field Reg64s.rbx
  have rbp : t.regs.rbp = s.regs.rbp := h.field Reg64s.rbp
  have r12 : t.regs.r12 = s.regs.r12 := h.field Reg64s.r12
  have r13 : t.regs.r13 = s.regs.r13 := h.field Reg64s.r13
  have r14 : t.regs.r14 = s.regs.r14 := h.field Reg64s.r14
  have r15 : t.regs.r15 = s.regs.r15 := h.field Reg64s.r15
  simpa only [SysV.Ret, SavedRegs, rsp, rbx, rbp, r12, r13, r14, r15] using hr

theorem call_kept {s t : MachineData} {P Q : Mem 64 → Prop} {ra : Int64}
    (h : Kept t s) (hc : SysV.Call 0 P ra s)
    (hm : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Q) : SysV.Call 0 Q ra t := by
  have rsp : t.regs.rsp = s.regs.rsp := h.field Reg64s.rsp
  refine ⟨?_, h.df.trans hc.2.1, ?_⟩
  · simpa only [EntryAligned, rsp] using hc.1
  · simpa only [Reserve, Owned.zero, emp_sep, rsp] using hm

section
variable {copy : Bool} [WellFormedLayout (program copy)]
local notation "exe" => Kraken.Program.toExecutable (program copy)

/-- Both programs at once; `O` is the output before the call and only matters when copying. -/
theorem program_exec (C B O : List UInt8) (r : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat)
    (hO : copy = true → O.length = B.length) (s : MachineData)
    (hc : SysV.Call 0 (Eq (C.At r) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ Output copy O (qwordAt C 12) R)) ra s)
    (hdi : s.regs.rdi.toBitVec = r) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At r) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ Output copy B (qwordAt C 12) R)) ra s st.data ∧
        st.data.regs.rax = 0) ⟨s, (exe).addrOf 0⟩ := by
  have size : B.length < 2 ^ 64 := by rw [hB]; exact BitVec.isLt _
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  have hm1 : s.dmem =⋆ Eq (C.At r) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆
      (Eq (B.At (qwordAt C 10)) ⋆ Output copy O (qwordAt C 12) R)) := swap hm
  have hm2 : s.dmem =⋆ Eq (B.At (qwordAt C 10)) ⋆ Output copy O (qwordAt C 12)
      (Eq (C.At r) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ R)) := by
    rw [output_frame, output_frame, sep_comm_l, sep_comm_l (Eq (B.At _))]
    exact hm1
  refine eventually_trans _ _ _ _ (head_exec s C r _ hC hdi hm1) ?_
  rintro ⟨t, pc⟩ ⟨rfl, ht, mem, cur, r10⟩
  dsimp only at ht mem cur r10
  rw [← hB] at cur ⊢
  refine eventually_trans _ _ _ _ (lanes_exec t B O _ _ _ _ hO size (by rw [mem]; exact hm2) cur r10) ?_
  have rest (u : MachineData) (n : Nat) (few : B.length - n < 16) (whole : n = 0 ∨ 8 ≤ n)
      (done : Done copy u t B O (qwordAt C 10) (qwordAt C 12)
        (Eq (C.At r) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ R)) 0xffffffff#32 n) :
      Eventually (step1 exe)
        (fun st => st.pc = ra ∧ SysV.Ret 0
          (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At r) ⋆
            (Eq (B.At (qwordAt C 10)) ⋆ Output copy B (qwordAt C 12) R)) ra s st.data ∧
          st.data.regs.rax = 0) ⟨u, (exe).addrOf (wordAt copy)⟩ := by
    refine eventually_trans _ _ _ _ (word_exec t u B O _ _ _ _ hO size n few whole done) ?_
    rintro ⟨v, pc⟩ ⟨rfl, n', few', whole', done'⟩
    have rdiT : t.regs.rdi.toBitVec = r := (congrArg UInt64.toBitVec (ht.field Reg64s.rdi)).trans hdi
    refine eventually_trans _ _ _ _ (part_exec t v C B O r _ _ _ _ hC hB rdiT hO size n' few' whole' done') ?_
    rintro ⟨w, pc⟩ ⟨rfl, hw, memW, crc⟩
    dsimp only at hw memW crc
    refine label_step (finish_here copy).head ?_
    have kept := hw.trans ht
    refine eventually_weaken _ _ _ _ ?_ (Crc.publish_exec _ (finish_here copy).tail w C _ r ra
      (Eq (B.At (qwordAt C 10)) ⋆ Output copy B (qwordAt C 12) R) hC
      ((congrArg UInt64.toBitVec (kept.field Reg64s.rdi)).trans hdi) (call_kept kept hc ?_) crc)
    · rintro st ⟨hpc, hr, hax⟩
      exact ⟨hpc, ret_kept kept hr, hax⟩
    · rw [output_frame, output_frame] at memW
      refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P w.dmem) ?_) memW
      ac_rfl
  rintro ⟨u, pc⟩ (⟨rfl, n, lane⟩ | ⟨short, rfl, done⟩)
  · refine eventually_trans _ _ _ _ (single_exec t u B O _ _ _ _ hO size n lane) ?_
    rintro ⟨v, pc⟩ ⟨rfl, n', some, few, done⟩
    exact rest v n' few (.inr (by omega)) done
  · exact rest u 0 (by omega) (.inl rfl) done

end

section
variable [WellFormedLayout (program false)]
local notation "exe" => Kraken.Program.toExecutable (program false)

/-- The checksum entry: every input, the same result as the table program, and nothing in memory
changed but the three result words. It owns no table. -/
theorem maskedCrc32c_spec (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ R)) ra s t ∧ t.regs.rax = 0) := by
  rintro s ⟨hc, hdi⟩
  exact program_exec (copy := false) C B [] p ra R hC hB nofun s hc hdi

end

section
variable [WellFormedLayout (program true)]
local notation "exe" => Kraken.Program.toExecutable (program true)

/-- The copying entry also leaves the input bytes in an output of the same length, which must be
separate from the input. -/
theorem copyCrc32c_spec (C B output : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat)
    (hO : output.length = (qwordAt C 11).toNat) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (output.At (qwordAt C 12)) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ (Eq (B.At (qwordAt C 12)) ⋆ R))) ra s t ∧ t.regs.rax = 0) := by
  rintro s ⟨hc, hdi⟩
  exact program_exec (copy := true) C B output p ra R hC hB (fun _ => hO.trans hB.symm) s hc hdi

end
end SnappyAsm.X64.Frame.CrcFold
