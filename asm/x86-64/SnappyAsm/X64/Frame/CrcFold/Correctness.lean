import SnappyAsm.X64.Frame.CrcFold.Fold
import SnappyAsm.X64.Frame.Crc.Correctness

/-! # The folding programs compute the masked checksum

The folding part runs in its own code. The table program, whose theorem holds from any register
value, continues over the bytes that are left. -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

theorem Kept.field {t s : MachineData} (h : Kept t s) {α : Type} (f : Reg64s → α) :
    f (scratch t.regs) = f (scratch s.regs) := congrArg f h.regs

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

theorem tail_here : Here (foldProgram true) (doneAt true + 1) copyTail :=
  Here.of_eq (by decide +kernel)

section
variable {copy : Bool} [WellFormedLayout (foldProgram copy)]
local notation "exe" => Kraken.Program.toExecutable (foldProgram copy)

/-- The folding part and, when copying, the last bytes of the copy. -/
theorem part_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy O q R)
    (cursor : Cursor copy s.regs p q B.length 0) (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (foldProgram copy).length ∧ Kept st.data s ∧
        ∃ n, n ≤ B.length ∧ st.data.regs.rsi.toBitVec = p + .ofNat 64 n ∧
          st.data.regs.r11.toBitVec = .ofNat 64 (B.length - n) ∧
          (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy B q R) ∧
          st.data.regs.r10.toBitVec = (crcBytes c (B.take n)).zeroExtend 64)
      ⟨s, (exe).addrOf (if B.length < 128 then doneAt copy else bodyAt copy)⟩ := by
  refine eventually_trans _ _ _ _ (fold_part_exec s B O p q R c hO hB hm cursor hc) ?_
  rintro ⟨t, pc⟩ ⟨rfl, ht, n, hn, -, cur, mem, crc⟩
  dsimp only at ht cur mem crc
  cases copy with
  | false => exact Eventually.done _ ⟨rfl, ht, n, hn, cur.input, cur.remaining, mem, crc⟩
  | true =>
    refine eventually_weaken _ _ _ _ ?_ (copyTail_exec _ tail_here (by decide +kernel)
      (by decide +kernel) (by decide +kernel) t B O p q R (hO rfl) hB n hn cur mem)
    rintro st ⟨hpc, hk, rsi, r10, r11, mem⟩
    exact ⟨hpc, hk.trans ht, n, hn, (congrArg UInt64.toBitVec rsi).trans cur.input,
      (congrArg UInt64.toBitVec r11).trans cur.remaining, mem,
      (congrArg UInt64.toBitVec r10).trans crc⟩

end

theorem fold_closed (copy : Bool) : (foldProgram copy).LabelClosed := by
  cases copy <;> decide +kernel

theorem table_closed : Crc.tableProgram.LabelClosed := by decide

theorem output_frame (copy : Bool) (O : List UInt8) (q : BitVec 64) (X R : Mem 64 → Prop) :
    Output copy O q (X ⋆ R) = X ⋆ Output copy O q R := by
  cases copy
  · rfl
  · exact sep_comm_l _ _ _

theorem split_at (B : List UInt8) (p : BitVec 64) (n : Nat) (hn : n ≤ B.length)
    (hB : B.length < 2 ^ 64) :
    Eq (B.At p) = Eq ((B.take n).At p) ⋆ Eq ((B.drop n).At (p + .ofNat 64 n)) := by
  have h := Mem.At_append_sep (B.take n) (B.drop n) p (by simp; omega)
  rwa [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at h

def tableAt (copy : Bool) : Nat := if copy then 284 else 244

theorem tableAt_eq (copy : Bool) : tableAt copy = (foldProgram copy).length + 87 := by
  cases copy <;> decide +kernel

/-- The first part starts where the whole program does, and the second where the first ends. -/
theorem part_starts (a b : Program) [l : Kraken.Layout (a ++ b)] :
    (Kraken.Program.toExecutable (a ++ b)).addrOf 0 =
        (letI := l.take a; Kraken.Program.toExecutable a).addrOf 0 ∧
      (letI := l.take a; Kraken.Program.toExecutable a).addrOf a.length =
        (letI := l.drop a; Kraken.Program.toExecutable b).addrOf 0 := by
  constructor
  · rw [Kraken.Executable.addrOf_zero, Kraken.Executable.addrOf_zero]
    rfl
  · rw [Kraken.Program.addrOf_take_length a b, Kraken.Executable.addrOf_zero]
    rfl

section
variable {copy : Bool} [layout : WellFormedLayout (program copy)]
local notation "exe" => Kraken.Program.toExecutable (program copy)

/-- Both programs at once; `O` is the output before the call and only matters when copying. -/
theorem program_exec (C B O : List UInt8) (r : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat)
    (hO : copy = true → O.length = B.length) (s : MachineData)
    (hc : SysV.Call 0 (Eq (C.At r) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ Output copy O (qwordAt C 12)
      (Eq (crcTableBytes.At ((exe).addrOf (tableAt copy)).toBitVec) ⋆ R))) ra s)
    (hdi : s.regs.rdi.toBitVec = r) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At r) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ Output copy B (qwordAt C 12)
            (Eq (crcTableBytes.At ((exe).addrOf (tableAt copy)).toBitVec) ⋆ R))) ra s st.data ∧
        st.data.regs.rax = 0) ⟨s, (exe).addrOf 0⟩ := by
  letI whole : WellFormedLayout (foldProgram copy ++ Crc.tableProgram) := layout
  letI first : WellFormedLayout (foldProgram copy) := whole.take (foldProgram copy)
  letI second : WellFormedLayout Crc.tableProgram := whole.drop (foldProgram copy)
  have address (i : Nat) := Kraken.Program.addrOf_drop (foldProgram copy) Crc.tableProgram i
    (l := whole.toLayout)
  have place : (exe).addrOf (tableAt copy) = (Kraken.Program.toExecutable Crc.tableProgram).addrOf 87 :=
    (congrArg (exe).addrOf (tableAt_eq copy)).trans (address 87).symm
  have start : (exe).addrOf 0 = (Kraken.Program.toExecutable (foldProgram copy)).addrOf 0 :=
    (part_starts (foldProgram copy) Crc.tableProgram (l := whole.toLayout)).1
  have middle : (Kraken.Program.toExecutable (foldProgram copy)).addrOf (foldProgram copy).length =
      (Kraken.Program.toExecutable Crc.tableProgram).addrOf 0 :=
    (part_starts (foldProgram copy) Crc.tableProgram (l := whole.toLayout)).2
  rw [place] at hc ⊢
  generalize htable : Eq (crcTableBytes.At
    ((Kraken.Program.toExecutable Crc.tableProgram).addrOf 87).toBitVec) = T at hc ⊢
  have size : B.length < 2 ^ 64 := by rw [hB]; exact BitVec.isLt _
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  have hm1 : s.dmem =⋆ Eq (C.At r) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆
      (Eq (B.At (qwordAt C 10)) ⋆ Output copy O (qwordAt C 12) (T ⋆ R))) := swap hm
  have hm2 : s.dmem =⋆ Eq (B.At (qwordAt C 10)) ⋆ Output copy O (qwordAt C 12)
      (RetCell ra s.regs.rsp.toBitVec ⋆ (Eq (C.At r) ⋆ (T ⋆ R))) := by
    rw [output_frame, output_frame, sep_comm_l, sep_comm_l (Eq (B.At _))]
    exact hm
  rw [start]
  refine eventually_trans _ _ _ _ (Eventually.append_left (foldProgram copy) Crc.tableProgram
    (fold_closed copy) (fun st => st.pc =
        (Kraken.Program.toExecutable (foldProgram copy)).addrOf (foldProgram copy).length ∧
      Kept st.data s ∧ ∃ n, n ≤ B.length ∧
        st.data.regs.rsi.toBitVec = qwordAt C 10 + .ofNat 64 n ∧
        st.data.regs.r11.toBitVec = .ofNat 64 (B.length - n) ∧
        (st.data.dmem =⋆ Eq (B.At (qwordAt C 10)) ⋆ Output copy B (qwordAt C 12)
          (RetCell ra s.regs.rsp.toBitVec ⋆ (Eq (C.At r) ⋆ (T ⋆ R)))) ∧
        st.data.regs.r10.toBitVec = (crcBytes 0xffffffff#32 (B.take n)).zeroExtend 64) _ ?_) ?_
  · refine eventually_trans _ _ _ _ (head_exec s C r _ hC hdi hm1) ?_
    rintro ⟨t, pc⟩ ⟨rfl, ht, mem, cur, r10⟩
    dsimp only at ht mem cur r10
    rw [← hB] at cur ⊢
    refine eventually_weaken _ _ _ _ ?_ (part_exec t B O _ _ _ _ hO size (by rw [mem]; exact hm2)
      cur r10)
    rintro st ⟨hpc, hk, rest⟩
    exact ⟨hpc, hk.trans ht, rest⟩
  rintro ⟨t, pc⟩ ⟨rfl, ht, n, hn, rsi, r11, mem, r10⟩
  dsimp only at ht rsi r11 mem r10
  rw [middle]
  refine Eventually.append_right (foldProgram copy) Crc.tableProgram table_closed _ _ ?_
  have rdi : t.regs.rdi.toBitVec = r := (congrArg UInt64.toBitVec (ht.field Reg64s.rdi)).trans hdi
  have call : SysV.Call 0 (Eq (C.At r) ⋆ (Eq ((B.drop n).At (qwordAt C 10 + .ofNat 64 n)) ⋆ (T ⋆
      (Eq ((B.take n).At (qwordAt C 10)) ⋆ Output copy B (qwordAt C 12) R)))) ra t := by
    refine call_kept ht hc ?_
    rw [output_frame, output_frame, output_frame, split_at B _ n hn size] at mem
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P t.dmem) ?_) mem
    ac_rfl
  subst htable
  refine eventually_weaken _ _ _ _ ?_ (Crc.table_exec t C (B.drop n) r _ _ ra _ hC
    (by simp; omega) call rdi rsi (by rw [r11, List.length_drop]) r10)
  rintro st ⟨hpc, hr, hax⟩
  refine ⟨hpc, ret_kept ht ?_, hax⟩
  rw [← crcBytes_append, List.take_append_drop] at hr
  change SysV.Ret 0 (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At r) ⋆ _)
    ra t st.data at hr
  rw [output_frame, split_at B _ n hn size]
  refine Eq.mp (congrArg (fun P : Mem 64 → Prop => SysV.Ret 0 P ra t st.data) ?_) hr
  ac_rfl

end

section
variable [WellFormedLayout (program false)]
local notation "exe" => Kraken.Program.toExecutable (program false)

/-- The checksum entry: every input, the same result as the table program, and nothing else in
memory changed but the three result words. -/
theorem maskedCrc32c_spec (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (crcTableBytes.At ((exe).addrOf 244).toBitVec) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆
            (Eq (crcTableBytes.At ((exe).addrOf 244).toBitVec) ⋆ R))) ra s t ∧ t.regs.rax = 0) := by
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
        (Eq (output.At (qwordAt C 12)) ⋆
          (Eq (crcTableBytes.At ((exe).addrOf 284).toBitVec) ⋆ R)))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆ (Eq (B.At (qwordAt C 12)) ⋆
            (Eq (crcTableBytes.At ((exe).addrOf 284).toBitVec) ⋆ R)))) ra s t ∧ t.regs.rax = 0) := by
  rintro s ⟨hc, hdi⟩
  exact program_exec (copy := true) C B output p ra R hC hB (fun _ => hO.trans hB.symm) s hc hdi

end
end SnappyAsm.X64.Frame.CrcFold
