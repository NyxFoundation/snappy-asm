import SnappyAsm.X64.Block.LiteralPair

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem next_word_address (base address : BitVec 64) (index offset : Nat)
    (current : base + .ofNat 64 (16 * index) = address + .ofNat 64 offset) :
    base + .ofNat 64 (16 * (index + 1)) = address + .ofNat 64 (offset + 16) := by
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, ← BitVec.add_assoc, current,
    BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- Every prefix of the unrolled sequence refines an exact literal copy. -/
theorem literal_unrolled (count first : Nat) (indices : first + count ≤ 8)
    (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat)
    (room : offset + 16 * count ≤ B.length) (outRoom : 16 * count ≤ tail.length)
    (inBound : B.length ≤ 2 ^ 64) (outBound : head.length + tail.length ≤ 2 ^ 64)
    (input : s.regs.rsi.toBitVec + .ofNat 64 (16 * first) = p + .ofNat 64 offset)
    (output : s.regs.r8.toBitVec + .ofNat 64 (16 * first) = q + .ofNat 64 head.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      wordSaved st.data = wordSaved s ∧ st.pc = (exe).addrOf (107 + 2 * (first + count)) ∧
      (st.data.dmem =⋆ Eq (B.At p) ⋆
        (Eq ((head ++ (B.drop offset).take (16 * count) ++ tail.drop (16 * count)).At q) ⋆ R)))
      ⟨s, (exe).addrOf (107 + 2 * first)⟩ := by
  induction count generalizing first s head tail offset with
  | zero =>
    refine Eventually.done _ ⟨rfl, by rw [Nat.add_zero], ?_⟩
    simpa only [Nat.mul_zero, List.take_zero, List.drop_zero, List.append_nil] using hm
  | succ count ih =>
    refine eventually_trans _ _ _ _
      (literal_pair ⟨first, by omega⟩ s B head tail p q R offset (by omega)
        (by omega) inBound outBound input output hm) ?_
    rintro ⟨u, pc⟩ ⟨saved, target, memory⟩
    have si : u.regs.rsi.toBitVec = s.regs.rsi.toBitVec :=
      congrArg (fun v => v.regs.rsi.toBitVec) saved
    have out : u.regs.r8.toBitVec = s.regs.r8.toBitVec :=
      congrArg (fun v => v.regs.r8.toBitVec) saved
    have chunk := slice_length B offset 16 (by omega)
    have cursor : u.regs.rsi.toBitVec + .ofNat 64 (16 * (first + 1)) =
        p + .ofNat 64 (offset + 16) := by rw [si]; exact next_word_address _ _ _ _ input
    have dest : u.regs.r8.toBitVec + .ofNat 64 (16 * (first + 1)) =
        q + .ofNat 64 (head ++ (B.drop offset).take 16).length := by
      rw [out, List.length_append, chunk]
      exact next_word_address _ _ _ _ output
    have position : pc = (exe).addrOf (107 + 2 * (first + 1)) := by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using target
    subst pc
    refine eventually_weaken _ _ _ _ ?_
      (ih (first + 1) (by omega) u (head ++ (B.drop offset).take 16) (tail.drop 16)
        (offset + 16) (by omega) (by simp only [List.length_drop]; omega)
        (by simp only [List.length_append, chunk, List.length_drop]; omega)
        cursor dest memory)
    rintro st ⟨keep, pc, memory⟩
    refine ⟨keep.trans saved, ?_, ?_⟩
    · simpa only [Nat.add_assoc, Nat.add_comm 1 count] using pc
    · have total : 16 + 16 * count = 16 * (count + 1) := by omega
      simpa only [List.append_assoc, ← List.append_assoc ((B.drop offset).take 16),
        take_segments, List.drop_drop, total] using memory

end
end SnappyAsm.X64.Block
