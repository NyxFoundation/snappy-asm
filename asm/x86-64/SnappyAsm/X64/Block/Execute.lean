import SnappyAsm.X64.Block.SetupBody

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The entire leaf before publishing its result, including all failure exits. -/
theorem execute (s : MachineData) (C B output : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (hB : B.length = (qwordAt C 11).toNat) (hO : output.length = (qwordAt C 13).toNat)
    (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
      (Eq (output.At (qwordAt C 12)) ⋆ R))) :
    Eventually (step1 exe) (ExecutePost s C B output p R) ⟨s, (exe).addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (header_exec s C B p _ hC hB hdi hm) ?_
  rintro ⟨t, pc⟩ ⟨saved, post⟩
  have framed := frameSaved_of_length saved
  have memory := congrArg MachineData.dmem saved
  change t.dmem = s.dmem at memory
  have hdi' : t.regs.rdi.toBitVec = p :=
    (congrArg (fun v => v.regs.rdi.toBitVec) saved).trans hdi
  cases decoded : SnappyAsm.Spec.Block.Length.decode B with
  | error error =>
    simp only [decoded] at post
    subst pc
    refine eventually_weaken _ _ _ _ ?_ (malformed_header_exit t)
    rintro st ⟨keep, mem, pc, values⟩
    have model : decode B (qwordAt C 13).toNat = ⟨.malformed, [], 0⟩ := by
      simp only [decode, decoded]
    refine ⟨keep.trans framed, pc, ?_, ?_⟩
    · rw [mem, memory]
      simpa only [resultOutput, model, outputBuffer, List.length_nil, List.drop_zero,
        List.nil_append] using hm
    · simpa [model, Status.code] using values
  | ok header =>
    simp only [decoded] at post
    rcases post with ⟨target, cursor, finish, value, consumed⟩
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (setup_body t C B output p R header decoded hC hB hO hdi' cursor finish value
        (by rw [memory]; exact hm))
    rintro st ⟨keep, pc, mem, values⟩
    exact ⟨keep.trans framed, pc, mem, values⟩

end
end SnappyAsm.X64.Block
