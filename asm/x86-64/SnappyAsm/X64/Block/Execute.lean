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
      (Eq (output.At (qwordAt C 12)) ⋆ (tagTable ⋆ R)))) :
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
    · exact ⟨output, .untouched B output _ (by rw [model]), by rw [mem, memory]; exact hm⟩
    · simpa [model, Status.code] using values
  | ok header =>
    simp only [decoded] at post
    rcases post with ⟨target, cursor, finish, value, consumed⟩
    subst pc
    refine eventually_trans _ _ _ _ (park_exec t) ?_
    rintro ⟨u, pc⟩ ⟨rfl, regs, same, parked, held⟩
    dsimp only at regs same parked held ⊢
    refine eventually_weaken _ _ _ _ ?_
      (setup_body u C B output p R header decoded hC hB hO (by rw [regs]; exact hdi')
        (by rw [regs]; exact cursor) (by rw [regs]; exact finish) (by rw [regs]; exact value) held
        (by rw [same, memory]; exact hm))
    rintro st ⟨keep, pc, mem, values⟩
    exact ⟨keep.trans (parked.trans framed), pc, mem, values⟩

end
end SnappyAsm.X64.Block
