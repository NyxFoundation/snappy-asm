import SnappyAsm.X64.Block.BodyPost

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem body_empty (fuel : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (declared : Nat)
    (within : head.length ≤ declared) (declaredBound : declared < 2 ^ 32)
    (regs : BodyRegisters s p q B.length head.length declared B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (BodyPost s B head tail p q R (decodeBody fuel [] declared head))
      ⟨s, (exe).addrOf 49⟩ := by
  have equal : s.regs.rsi = s.regs.rdx := UInt64.toBitVec_inj.mp (regs.cursor.trans regs.finish.symm)
  have complete : s.regs.r10 = 0 ↔ head.length = declared := by
    rw [← UInt64.toBitVec_inj, regs.remaining, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : declared - head.length < 2 ^ 64)]
    change declared - head.length = 0 ↔ head.length = declared
    omega
  refine eventually_trans _ _ _ _ (dispatch_guard s) ?_
  rintro ⟨t, pc⟩ ⟨f, state, target⟩
  cases state
  rw [ite_eq_left equal] at target
  dsimp only at target
  subst pc
  refine eventually_weaken _ _ _ _ ?_ (body_end_guard {s with status := f})
  rintro ⟨u, pc⟩ ⟨f', state, target⟩
  cases state
  simp only [BodyPost, decodeBody_empty,
    Nat.sub_self, List.drop_zero]
  refine ⟨rfl, ?_, hm, regs.output⟩
  simp only [complete] at target
  by_cases done : head.length = declared <;> simpa [done] using target

end
end SnappyAsm.X64.Block
