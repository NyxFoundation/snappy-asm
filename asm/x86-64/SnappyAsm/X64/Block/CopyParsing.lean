import SnappyAsm.X64.Block.CopyGuard
import SnappyAsm.Spec.Block.CopyFields

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def CopyParsedPost (s : MachineData) (kind upper : Nat) (rest : List UInt8)
    (st : MachineState) : Prop :=
  Length.varintSaved st.data = Length.varintSaved s ∧
  match copyTagFields kind upper rest with
  | none => st.pc = (exe).addrOf 291
  | some (length, offset, count) => st.pc = (exe).addrOf 174 ∧
    st.data.regs.r11.toBitVec = .ofNat 64 length ∧
    st.data.regs.rcx.toBitVec = .ofNat 64 offset ∧
    st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + .ofNat 64 count

omit [WellFormedLayout program] in
theorem cursor_at_end (s : MachineData) (p : BitVec 64) (offset length : Nat)
    (room : offset ≤ length) (bound : length < 2 ^ 64)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 length) :
    s.regs.rsi = s.regs.rdx ↔ offset = length := by
  rw [← UInt64.toBitVec_inj, cursor, finish]
  exact Length.address_injective p offset length (by omega) bound

theorem copy_parse1 (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset upper : Nat) (hu : upper ≤ 63)
    (room : offset ≤ B.length) (bound : B.length < 2 ^ 64)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 B.length)
    (tag : s.regs.r11.toBitVec = .ofNat 64 upper) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (CopyParsedPost s 1 upper (B.drop offset))
      ⟨s, (exe).addrOf 145⟩ := by
  refine eventually_trans _ _ _ _ (copy1_guard s) ?_
  rintro ⟨t, pc⟩ ⟨f, state, target⟩
  cases state
  simp only [cursor_at_end s p offset B.length room bound cursor finish] at target
  by_cases empty : offset = B.length
  · rw [ite_eq_left empty] at target
    refine Eventually.done _ ⟨rfl, ?_⟩
    simpa [copyTagFields, List.length_drop, empty] using target
  · rw [ite_eq_right empty] at target
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (copy_read1 {s with status := f} B p R offset upper hu (by omega) (by omega) cursor tag hm)
    rintro st ⟨saved, pc, position, length, distance⟩
    refine ⟨saved, ?_⟩
    have next : (B.drop offset).take 1 = [B[offset]] := by
      rw [List.drop_eq_getElem_cons (by omega)]
      rfl
    simp only [copyTagFields, ↓reduceIte, List.length_drop,
      show 1 ≤ B.length - offset by omega, next, littleEndian, Nat.mul_zero, Nat.add_zero]
    exact ⟨pc, length, by simpa only [Nat.add_comm] using distance, position⟩

end
end SnappyAsm.X64.Block
