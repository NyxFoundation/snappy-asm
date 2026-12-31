import SnappyAsm.X64.Block.LiteralExtended
import SnappyAsm.Spec.Block.Fields

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def LiteralFieldsPost (s : MachineData) (upper : Nat) (rest : List UInt8)
    (st : MachineState) : Prop :=
  Length.varintSaved st.data = Length.varintSaved s ∧
  match literalFields upper rest with
  | none => st.pc = (exe).addrOf 291
  | some (value, count) => st.pc = (exe).addrOf 95 ∧
    st.data.regs.r11.toBitVec = .ofNat 64 value ∧
    st.data.regs.rsi.toBitVec = s.regs.rsi.toBitVec + .ofNat 64 count

theorem literal_fields (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (offset upper : Nat) (hu : upper ≤ 63)
    (room : offset ≤ B.length) (bound : B.length < 2 ^ 64)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 B.length)
    (count : s.regs.r11.toBitVec = .ofNat 64 upper)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 exe) (LiteralFieldsPost s upper (B.drop offset))
      ⟨s, (exe).addrOf 64⟩ := by
  have hcount : s.regs.r11.toNat = upper := by
    change s.regs.r11.toBitVec.toNat = upper
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine eventually_trans _ _ _ _ (literal_guard s) ?_
  rintro st ⟨f, result⟩
  by_cases small : upper < 60
  · rw [hcount, ite_eq_left small] at result
    cases result
    refine Eventually.done _ ⟨rfl, ?_⟩
    simp only [literalFields, small, ↓reduceIte]
    exact ⟨trivial, count, (BitVec.add_zero _).symm⟩
  · have width : 1 ≤ upper - 59 ∧ upper - 59 ≤ 4 := by omega
    have encodedWidth : s.regs.r11.toBitVec - 59#64 = .ofNat 64 (upper - 59) := by
      rw [count]
      exact BitVec.ofNat_sub_ofNat_of_le upper 59 (by decide) (by omega)
    have available : s.regs.rdx.toBitVec - s.regs.rsi.toBitVec =
        .ofNat 64 (B.length - offset) := by rw [finish, cursor, address_gap p _ _ room]
    rw [hcount, ite_eq_right small, available, encodedWidth] at result
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : B.length - offset < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : upper - 59 < 2 ^ 64)] at result
    by_cases enough : upper - 59 ≤ B.length - offset
    · rw [ite_eq_right (by omega)] at result
      cases result
      refine eventually_weaken _ _ _ _ ?_
        (literal_extended (literalExtendedState s f) B p R offset (upper - 59) width
          (by omega) (by omega) cursor encodedWidth hm)
      rintro st ⟨saved, pc, position, value⟩
      refine ⟨saved, ?_⟩
      simp only [literalFields, small, List.length_drop, enough, ↓reduceIte]
      exact ⟨pc, value, position⟩
    · rw [ite_eq_left (by omega)] at result
      cases result
      refine Eventually.done _ ⟨rfl, ?_⟩
      simp only [literalFields, small, List.length_drop, enough, ↓reduceIte]

end
end SnappyAsm.X64.Block
