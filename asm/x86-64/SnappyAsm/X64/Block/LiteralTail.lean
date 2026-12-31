import SnappyAsm.X64.Block.LiteralByte

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def LiteralCopyPost (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (offset count : Nat) (st : MachineState) : Prop :=
  copySaved st.data = copySaved s ∧ st.pc = (exe).addrOf 417 ∧
  (st.data.dmem =⋆ Eq (B.At p) ⋆
    (Eq ((head ++ (B.drop offset).take count ++ tail.drop count).At q) ⋆ R)) ∧
  st.data.regs.rsi.toBitVec = p + .ofNat 64 (offset + count) ∧
  st.data.regs.r8.toBitVec = q + .ofNat 64 (head.length + count) ∧
  st.data.regs.r11 = 0

/-- The byte tail is total and writes exactly the remaining literal bytes. -/
theorem literal_tail (count : Nat) (s : MachineData) (B head tail : List UInt8)
    (p q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (inRoom : offset + count ≤ B.length) (outRoom : count ≤ tail.length)
    (inBound : B.length < 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (LiteralCopyPost s B head tail p q R offset count)
      ⟨s, (exe).addrOf 136⟩ := by
  induction count generalizing s head tail offset with
  | zero =>
    refine eventually_weaken _ _ _ _ ?_ (literal_tail_guard s)
    rintro st ⟨f, state, pc⟩
    have zero : s.regs.r11 = 0 := UInt64.toBitVec_inj.mp remaining
    rw [ite_eq_left zero] at pc
    refine ⟨by rw [state]; rfl, pc, ?_, ?_, ?_, ?_⟩
    · simpa only [state, List.take_zero, List.drop_zero, List.append_nil] using hm
    · simpa only [state, Nat.add_zero] using input
    · simpa only [state, Nat.add_zero] using output
    · simpa only [state] using zero
  | succ count ih =>
    cases tail with
    | nil => simp at outRoom
    | cons old tail =>
      have active : s.regs.r11 ≠ 0 := by
        intro zero
        have h := congrArg BitVec.toNat remaining
        simp only [zero, BitVec.toNat_ofNat] at h
        change 0 = (count + 1) % 2 ^ 64 at h
        have small : count + 1 < 2 ^ 64 := by omega
        simp only [Nat.mod_eq_of_lt small] at h
        omega
      refine eventually_trans _ _ _ _ (literal_tail_guard s) ?_
      rintro ⟨t, pc⟩ ⟨f, state, target⟩
      cases state
      rw [ite_eq_right active] at target
      dsimp only at target
      subst pc
      refine eventually_trans _ _ _ _
        (literal_byte {s with status := f} B head tail old p q R offset (by omega)
          (by omega) (by simpa only [List.length_cons, Nat.add_assoc] using outBound)
          input output hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, rfl, memory, si, out, rest⟩
      have cursor : u.regs.rsi.toBitVec = p + .ofNat 64 (offset + 1) := by
        rw [si, input, BitVec.add_assoc, ← BitVec.ofNat_add]
      have dest : u.regs.r8.toBitVec = q + .ofNat 64 (head ++ [B[offset]]).length := by
        rw [out, output, BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [List.length_append, List.length_cons, List.length_nil]
      have rem : u.regs.r11.toBitVec = .ofNat 64 count := by
        rw [rest, remaining]
        exact BitVec.ofNat_sub_ofNat_of_le (count + 1) 1 (by decide) (by omega)
      have memory' : u.dmem =⋆ Eq (B.At p) ⋆
          (Eq (((head ++ [B[offset]]) ++ tail).At q) ⋆ R) := by
        simpa only [List.append_assoc, List.singleton_append] using memory
      refine eventually_weaken _ _ _ _ ?_
        (ih u (head ++ [B[offset]]) tail (offset + 1) (by omega) (by simp_all)
          (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
          cursor dest rem memory')
      rintro st ⟨keep, pc, memory, si, out, zero⟩
      refine ⟨keep.trans saved, pc, ?_, ?_, ?_, zero⟩
      · have bytes := List.drop_eq_getElem_cons (by omega : offset < B.length)
        simpa only [bytes, List.take_succ_cons, List.drop_succ_cons,
          List.append_assoc, List.singleton_append] using memory
      · simpa only [Nat.add_assoc, Nat.add_comm 1 count] using si
      · simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_assoc, Nat.add_comm 1 count] using out

end
end SnappyAsm.X64.Block
