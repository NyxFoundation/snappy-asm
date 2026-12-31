import SnappyAsm.X64.Block.ExecutePost

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Run an admitted block with its full capacity owned; every byte past the declared length is
preserved. -/
theorem accepted_body (s : MachineData) (C B output : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (header : SnappyAsm.Spec.Block.Length.Decoded)
    (decoded : SnappyAsm.Spec.Block.Length.decode B = .ok header)
    (capacity : header.value ≤ (qwordAt C 13).toNat)
    (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat)
    (hO : output.length = (qwordAt C 13).toNat) (hdi : s.regs.rdi.toBitVec = p)
    (regs : BodyRegisters s (qwordAt C 10) (qwordAt C 12) B.length 0 header.value header.consumed)
    (parked : Unparked s s.regs)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
      (Eq (output.At (qwordAt C 12)) ⋆ (tagTable ⋆ R)))) :
    Eventually (step1 exe) (ExecutePost s C B output p R) ⟨s, (exe).addrOf 49⟩ := by
  have bounds := Length.result_bounds B header.value header.consumed
    (by simp only [Length.result, decoded])
  have inBound : B.length < 2 ^ 64 := by rw [hB]; exact BitVec.isLt _
  have outBound : output.length < 2 ^ 64 := by rw [hO]; exact BitVec.isLt _
  have memory : s.dmem =⋆ Eq (B.At (qwordAt C 10)) ⋆
      (Eq (([] ++ output).At (qwordAt C 12)) ⋆ (tagTable ⋆ (Eq (C.At p) ⋆ R))) := by
    rw [sep_comm_l (Eq (C.At p)), sep_comm_l (Eq (C.At p)) (Eq (output.At (qwordAt C 12))),
      sep_comm_l (Eq (C.At p)) tagTable] at hm
    exact hm
  refine eventually_trans _ _ _ _
    (body_loop B.length s B [] output (qwordAt C 10) (qwordAt C 12) (Eq (C.At p) ⋆ R)
      header.value header.consumed (by omega) bounds.2.2.2 inBound (by simp) bounds.1
      (by simpa only [List.length_nil, Nat.sub_zero, hO] using capacity)
      (by simpa only [List.length_nil, Nat.zero_add] using Nat.le_of_lt outBound) regs memory
      49 (.inl rfl)) ?_
  rintro ⟨t, pc⟩ ⟨saved, back, target, outputPtr, rest, follows, memory⟩
  dsimp only at target back
  subst pc
  have framed := abiSaved_of_unparked saved parked back
  have hdi' : t.regs.rdi.toBitVec = p :=
    (congrArg (fun v => v.regs.rdi.toBitVec) saved).trans hdi
  have base : t.regs.r9.toBitVec = qwordAt C 12 :=
    (congrArg (fun v => v.regs.r9.toBitVec) saved).trans regs.base
  generalize resultName : decodeBody B.length (B.drop header.consumed) header.value [] = result at *
  have status := body_status B.length (B.drop header.consumed) [] header.value
  rw [resultName] at status
  have memory' : t.dmem =⋆ Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
      (Eq ((result.2 ++ rest).At (qwordAt C 12)) ⋆ (tagTable ⋆ R))) := by
    rw [← sep_comm_l (Eq (C.At p)) tagTable,
      ← sep_comm_l (Eq (C.At p)) (Eq ((result.2 ++ rest).At (qwordAt C 12))),
      ← sep_comm_l (Eq (C.At p))] at memory
    exact memory
  refine eventually_weaken _ _ _ _ ?_
    (body_exit t C p (qwordAt C 12) _ result.1 result.2.length
      status hC hdi' outputPtr base memory')
  rintro st ⟨keep, mem, pc, values⟩
  have accepted : ¬ header.value > (qwordAt C 13).toNat := by omega
  have model : decode B (qwordAt C 13).toNat =
      ⟨result.1, result.2, if result.1 = .ok then B.length else 0⟩ := by
    simp only [decode, decoded, accepted, ↓reduceIte, resultName]
  have region : writable B (qwordAt C 13).toNat = header.value := by
    simp only [writable, decoded, accepted, ↓reduceIte]
  refine ⟨keep.trans framed, pc, ⟨result.2 ++ rest, ⟨?_, ?_, ?_⟩, by rw [mem]; exact memory'⟩, ?_⟩
  · simpa only [List.length_append, List.length_nil, Nat.zero_add] using follows.size
  · rw [model]; exact List.take_left
  · rw [region, List.drop_append, List.drop_eq_nil_of_le follows.within, List.nil_append]
    simpa only [List.length_nil, Nat.sub_zero] using follows.beyond
  · simp only [model]
    by_cases ok : result.1 = .ok
    · simpa only [ok, ↓reduceIte, hB, BitVec.ofNat_toNat, BitVec.setWidth_eq] using values
    · simpa only [ok, ↓reduceIte] using values

end
end SnappyAsm.X64.Block
