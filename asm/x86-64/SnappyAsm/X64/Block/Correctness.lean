import SnappyAsm.X64.Block.Execute

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec.Block
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem finish_exec (s : MachineData) (C B : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hc : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (values : Length.Results (.ofNat 64 (SnappyAsm.Spec.Block.decode B (qwordAt C 13).toNat).status.code)
      (.ofNat 64 (SnappyAsm.Spec.Block.decode B (qwordAt C 13).toNat).output.length)
      (.ofNat 64 (SnappyAsm.Spec.Block.decode B (qwordAt C 13).toNat).consumed) s) :
    Eventually (step1 exe) (fun st => st.pc = ra ∧
      SysV.Ret 0 (Eq ((resultContext C B).At p) ⋆ R) ra s st.data ∧
      st.data.regs.rax.toBitVec =
        .ofNat 64 (SnappyAsm.Spec.Block.decode B (qwordAt C 13).toNat).status.code)
      ⟨s, (exe).addrOf 38⟩ := by
  have code : ∀ j, j < 4 → program[39 + j]? = Frame.returnCode[j]? := by
    have checked : ∀ j : Fin 4, program[39 + j.val]? = Frame.returnCode[j.val]? := by decide
    intro j bound
    exact checked ⟨j, bound⟩
  refine label_step rfl ?_
  refine eventually_weaken _ _ _ _ ?_ (Frame.return_exec 39 code s C p ra R hC hdi hc)
  rintro st ⟨pc, returned, value⟩
  refine ⟨pc, ?_, by rw [value]; exact values.1⟩
  simpa only [resultContext, values.1, values.2.1, values.2.2] using returned

/-- Total refinement for every input and capacity: the exact status, lengths and completed tags,
unchanged input, table, frame and output from the declared length on, and System V register and
stack preservation. On success `DecodedOutput.exact` gives every byte of the output buffer. -/
theorem decompressBlock_spec (C B output : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (hB : B.length = (qwordAt C 11).toNat) (hO : output.length = (qwordAt C 13).toNat) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (output.At (qwordAt C 12)) ⋆
          (Eq (tagTableBytes.At ((exe).addrOf 535).toBitVec) ⋆ R)))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => (∃ final, DecodedOutput B (qwordAt C 13).toNat output final ∧
        SysV.Ret 0 (Eq ((resultContext C B).At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
          (Eq (final.At (qwordAt C 12)) ⋆
            (Eq (tagTableBytes.At ((exe).addrOf 535).toBitVec) ⋆ R)))) ra s t) ∧
        t.regs.rax.toBitVec =
          .ofNat 64 (SnappyAsm.Spec.Block.decode B (qwordAt C 13).toNat).status.code) := by
  rintro s ⟨call, hdi⟩
  have memory := call.2.2
  simp only [Reserve, Owned.zero, emp_sep] at memory
  rw [sep_comm_l (RetCell ra s.regs.rsp.toBitVec) (Eq (C.At p)),
    sep_comm_l (RetCell ra s.regs.rsp.toBitVec) (Eq (B.At (qwordAt C 10))),
    sep_comm_l (RetCell ra s.regs.rsp.toBitVec) (Eq (output.At (qwordAt C 12))),
    sep_comm_l (RetCell ra s.regs.rsp.toBitVec) tagTable] at memory
  refine eventually_trans _ _ _ _ (execute s C B output p _ hC hB hO hdi memory) ?_
  rintro ⟨t, pc⟩ ⟨saved, target, ⟨final, decoded, memory⟩, values⟩
  dsimp only at target
  subst pc
  have hdi' : t.regs.rdi.toBitVec = p :=
    (congrArg (fun v => v.regs.rdi.toBitVec) saved).trans hdi
  have returnedMemory : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (final.At (qwordAt C 12)) ⋆ (tagTable ⋆ R)))) := by
    rw [← sep_comm_l (RetCell ra s.regs.rsp.toBitVec) tagTable,
      ← sep_comm_l (RetCell ra s.regs.rsp.toBitVec) (Eq (final.At (qwordAt C 12))),
      ← sep_comm_l (RetCell ra s.regs.rsp.toBitVec) (Eq (B.At (qwordAt C 10))),
      ← sep_comm_l (RetCell ra s.regs.rsp.toBitVec) (Eq (C.At p))] at memory
    exact memory
  refine eventually_weaken _ _ _ _ ?_
    (finish_exec t C B p ra _ hC hdi' (call_after saved call returnedMemory) values)
  rintro st ⟨pc, returned, value⟩
  exact ⟨pc, ⟨final, decoded, ret_saved saved returned⟩, value⟩

end
end SnappyAsm.X64.Block
