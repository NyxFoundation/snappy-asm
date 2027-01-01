import SnappyAsm.X64.Receive.Header
import SnappyAsm.X64.Block.Correctness

/-! # The programs the step calls

Their theorems are about them alone. Here they hold for the whole program, entered where they are in
it, and a `call` with its return is one rule. -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap
open Frame

abbrev sumsAndDecoder : Program := CrcFold.program false ++ (CrcFold.program true ++ Block.program)

theorem copy_closed : (CrcFold.program true ++ Block.program).LabelClosed :=
  append_closed (checksum_closed true) decoder_closed
theorem rest_closed : sumsAndDecoder.LabelClosed := append_closed (checksum_closed false) copy_closed

theorem sum_length : (CrcFold.program false).length = 298 := by decide +kernel
theorem copy_length : (CrcFold.program true).length = 327 := by decide +kernel

/-- What a called program does, entered at `entry` of the executable. -/
def Does (e : Kraken.X64.Executable) (entry : Int64) (context : BitVec 64) (before : Mem 64 → Prop)
    (after : MachineData → (Mem 64 → Prop) → Prop) : Prop :=
  ∀ (ra : Int64) (u : MachineData), SysV.Call 0 before ra u → u.regs.rdi.toBitVec = context →
    Eventually (step1 e) (fun st => st.pc = ra ∧ ∃ F, after st.data F ∧ SysV.Ret 0 F ra u st.data) ⟨u, entry⟩

section
variable [layout : WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The checksum of `B`, which word 11 has afterwards. -/
theorem checksum_does (C B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hB : B.length = (qwordAt C 11).toNat) :
    Does exe ((exe).addrOf 206) p (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) (fun _ F =>
      F = (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
        (Eq (B.At (qwordAt C 10)) ⋆ R))) := by
  letI whole : WellFormedLayout (stepCode ++ (CrcFold.program false ++ (CrcFold.program true ++ Block.program))) := layout
  letI := (whole.drop stepCode).take (CrcFold.program false)
  intro ra u call rdi
  have start : (exe).addrOf 206 = (Kraken.Program.toExecutable (CrcFold.program false)).addrOf 0 :=
    (congrArg (exe).addrOf step_length.symm).trans (part_address stepCode (CrcFold.program false) _)
  rw [start]
  refine lift_part stepCode (CrcFold.program false) _ (checksum_closed false) rest_closed _ _ ?_
  refine eventually_weaken _ _ _ _ ?_ (CrcFold.maskedCrc32c_spec C B p ra R hC hB u ⟨call, rdi⟩)
  rintro st ⟨pc, ret, -⟩
  exact ⟨pc, _, rfl, ret⟩

/-- The same while copying. -/
theorem copy_does (C B output : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hB : B.length = (qwordAt C 11).toNat) (hO : output.length = (qwordAt C 11).toNat) :
    Does exe ((exe).addrOf (206 + 298)) p (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (output.At (qwordAt C 12)) ⋆ R))) (fun _ F =>
      F = (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
        (Eq (B.At (qwordAt C 10)) ⋆ (Eq (B.At (qwordAt C 12)) ⋆ R)))) := by
  letI whole : WellFormedLayout (stepCode ++ sumsAndDecoder) := layout
  letI inner : WellFormedLayout (CrcFold.program false ++ (CrcFold.program true ++ Block.program)) :=
    whole.drop stepCode
  letI := (inner.drop (CrcFold.program false)).take (CrcFold.program true)
  intro ra u call rdi
  have start : (exe).addrOf (206 + 298) = (Kraken.Program.toExecutable (CrcFold.program true)).addrOf 0 := by
    have outer := Kraken.Program.addrOf_drop stepCode sumsAndDecoder 298 (l := whole.toLayout)
    rw [step_length] at outer
    refine outer.symm.trans ?_
    exact (congrArg (Kraken.Program.toExecutable sumsAndDecoder).addrOf sum_length.symm).trans
      (part_address (CrcFold.program false) (CrcFold.program true) Block.program)
  rw [start]
  refine Eventually.append_right stepCode sumsAndDecoder rest_closed _ _ ?_
  refine lift_part (CrcFold.program false) (CrcFold.program true) Block.program (checksum_closed true)
    copy_closed _ _ ?_
  refine eventually_weaken _ _ _ _ ?_ (CrcFold.copyCrc32c_spec C B output p ra R hC hB hO u ⟨call, rdi⟩)
  rintro st ⟨pc, ret, -⟩
  exact ⟨pc, _, rfl, ret⟩

/-- The decoder's table, at its address in the whole program. -/
def table (e : Kraken.X64.Executable) : Mem 64 → Prop :=
  Eq (Spec.Block.tagTableBytes.At (e.addrOf (206 + (298 + (327 + 535)))).toBitVec)

open SnappyAsm.Spec.Block in
theorem decoder_does (C B output : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hB : B.length = (qwordAt C 11).toNat) (hO : output.length = (qwordAt C 13).toNat) :
    Does exe ((exe).addrOf (206 + (298 + 327))) p (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (output.At (qwordAt C 12)) ⋆ (table exe ⋆ R)))) (fun st F =>
      st.regs.rax.toBitVec = .ofNat 64 (decode B (qwordAt C 13).toNat).status.code ∧
      ∃ final, DecodedOutput B (qwordAt C 13).toNat output final ∧
        F = (Eq ((Block.resultContext C B).At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
          (Eq (final.At (qwordAt C 12)) ⋆ (table exe ⋆ R))))) := by
  letI whole : WellFormedLayout (stepCode ++ sumsAndDecoder) := layout
  letI inner : WellFormedLayout (CrcFold.program false ++ (CrcFold.program true ++ Block.program)) :=
    whole.drop stepCode
  letI last : WellFormedLayout (CrcFold.program true ++ Block.program) := inner.drop (CrcFold.program false)
  letI := last.drop (CrcFold.program true)
  intro ra u call rdi
  have address (i : Nat) : (exe).addrOf (206 + (298 + (327 + i))) = (Kraken.Program.toExecutable Block.program).addrOf i := by
    have a := Kraken.Program.addrOf_drop stepCode sumsAndDecoder (298 + (327 + i)) (l := whole.toLayout)
    have b := Kraken.Program.addrOf_drop (CrcFold.program false) (CrcFold.program true ++ Block.program) (327 + i) (l := inner.toLayout)
    have c := Kraken.Program.addrOf_drop (CrcFold.program true) Block.program i (l := last.toLayout)
    rw [step_length] at a
    rw [sum_length] at b
    rw [copy_length] at c
    exact a.symm.trans (b.symm.trans c.symm)
  rw [table, address 535] at call ⊢
  rw [show 206 + (298 + 327) = 206 + (298 + (327 + 0)) from rfl, address 0]
  refine Eventually.append_right stepCode sumsAndDecoder rest_closed _ _ ?_
  refine Eventually.append_right (CrcFold.program false) _ copy_closed _ _ ?_
  refine Eventually.append_right (CrcFold.program true) Block.program decoder_closed _ _ ?_
  refine eventually_weaken _ _ _ _ ?_ (Block.decompressBlock_spec C B output p ra R hC hB hO u ⟨call, rdi⟩)
  rintro st ⟨pc, ⟨final, decoded, ret⟩, status⟩
  exact ⟨pc, _, ⟨status, final, decoded, rfl⟩, ret⟩

theorem callee_of_saved {t u v : MachineData} (push : u.regs = t.regs.set64 .rsp (t.regs.rsp.toBitVec - 8#64))
    (rsp : v.regs.rsp.toBitVec = u.regs.rsp.toBitVec + 8) (saved : SavedRegs u v) :
    callee v.regs = callee t.regs := by
  obtain ⟨b, p, r12, r13, r14, r15⟩ := saved
  rw [push] at b p r12 r13 r14 r15 rsp
  have sp : v.regs.rsp = t.regs.rsp := by
    apply UInt64.toBitVec_inj.mp
    rw [rsp]
    exact BitVec.sub_add_cancel _ _
  unfold callee
  rw [b, p, r12, r13, r14, r15, sp]
  rfl

/-- `call`, the run of the callee, and its return. -/
theorem call_exec {name : String} (k i : Nat) (code : program[i]? = some (call name))
    (label : program.findIdx? (·.isLabel name) = some k) (t : MachineData) (context : BitVec 64)
    (before : Mem 64 → Prop) (after : MachineData → (Mem 64 → Prop) → Prop)
    (does : Does exe ((exe).addrOf k) context before after) (df : t.df = false)
    (aligned : t.regs.rsp.toBitVec.toNat % 16 = 0) (rdi : t.regs.rdi.toBitVec = context)
    (hm : t.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆ before) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 1) ∧ callee st.data.regs = callee t.regs ∧ st.data.df = false ∧
        ∃ F, after st.data F ∧ (st.data.dmem =⋆ Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆ F))
      ⟨t, (exe).addrOf i⟩ := by
  refine call_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) k code label hm ?_
  intro m hm
  refine eventually_weaken _ _ _ _ ?_ (does ((exe).addrOf (i + 1)) _ ⟨?_, df, ?_⟩ rdi)
  · rintro st ⟨pc, F, holds, rsp, clear, saved, mem⟩
    refine ⟨pc, callee_of_saved rfl rsp saved, clear, F, holds, ?_⟩
    simp only [Reserve, Owned.zero, emp_sep] at mem
    exact mem
  · change (t.regs.rsp.toBitVec - 8#64).toNat % 16 = 8
    rw [BitVec.toNat_sub]
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  · simp only [Reserve, Owned.zero, emp_sep]
    exact hm

end
end SnappyAsm.X64.Receive
