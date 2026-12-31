import SnappyAsm.X64.Block.TagPost

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem tag_parse (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (room : offset < B.length)
    (bound : B.length < 2 ^ 64) (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (TagParsedPost s (B.drop offset))
      ⟨s, (exe).addrOf 52⟩ := by
  refine eventually_trans _ _ _ _ (tag_dispatch s B p R offset room (by omega) cursor hm) ?_
  rintro ⟨t, pc⟩ ⟨saved, position, upper, target⟩
  dsimp only at position upper target
  have boundByte := B[offset].toNat_lt
  have finish' : t.regs.rdx.toBitVec = p + .ofNat 64 B.length :=
    (congrArg (fun v => v.regs.rdx.toBitVec) saved).trans finish
  have memory : t.dmem =⋆ Eq (B.At p) ⋆ R := by
    have h := congrArg MachineData.dmem saved
    change t.dmem = s.dmem at h
    rw [h]; exact hm
  have advanced : t.regs.rsi.toBitVec = s.regs.rsi.toBitVec + 1#64 := by
    rw [position, cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [List.drop_eq_getElem_cons room]
  by_cases literal : B[offset].toNat % 4 = 0
  · simp only [tagTarget, literal, ↓reduceIte] at target
    subst pc
    exact eventually_weaken _ _ _ _
      (fun st post => literal_post s t B[offset] (B.drop (offset + 1)) st literal saved advanced post)
      (literal_fields t B p R (offset + 1) (B[offset].toNat / 4) (by omega)
        (by omega) bound position finish' upper memory)
  · have post : ∀ st, CopyParsedPost t (B[offset].toNat % 4) (B[offset].toNat / 4)
        (B.drop (offset + 1)) st → TagParsedPost s (B[offset] :: B.drop (offset + 1)) st :=
      fun st result => copy_post s t B[offset] _ st literal saved advanced result
    apply eventually_weaken _ _ _ _ post
    by_cases one : B[offset].toNat % 4 = 1
    · simp [tagTarget, one] at target
      subst pc
      rw [one]
      exact copy_parse1 t B p R (offset + 1) (B[offset].toNat / 4) (by omega)
        (by omega) bound position finish' upper memory
    · simp only [tagTarget, literal, one, ↓reduceIte] at target
      subst pc
      exact copy_parse_wide (B[offset].toNat % 4) one t B p R (offset + 1)
        (B[offset].toNat / 4) (by omega) bound position finish' upper memory

end
end SnappyAsm.X64.Block
