import SnappyAsm.X64.Block.ShortByte

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem short_seed (count first : Nat) (indices : first + count ≤ 8)
    (s : MachineData) (head tail : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (offset : Nat) (valid : 0 < offset ∧ offset ≤ head.length)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (fun st =>
      backSaved st.data = backSaved s ∧ st.pc = (exe).addrOf (192 + 5 * (first + count)) ∧
      (st.data.dmem =⋆ Eq ((copyBack count head offset valid ++ tail.drop count).At q) ⋆ R) ∧
      st.data.regs.r8.toBitVec = q + .ofNat 64 (head.length + count) ∧
      st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.rcx = s.regs.rcx)
      ⟨s, (exe).addrOf (192 + 5 * first)⟩ := by
  induction count generalizing first s head tail with
  | zero =>
    refine Eventually.done _ ⟨rfl, by rw [Nat.add_zero], ?_, ?_, rfl, rfl⟩
    · simpa only [copyBack, List.drop_zero] using hm
    · simpa only [Nat.add_zero] using output
  | succ count ih =>
    cases tail with
    | nil => simp at room
    | cons old tail =>
      refine eventually_trans _ _ _ _
        (short_byte ⟨first, by omega⟩ s head tail old q R offset valid
          (by simpa only [List.length_cons, Nat.add_assoc] using bound) output distance hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, target, memory, out, rem, cx⟩
      have dest : u.regs.r8.toBitVec =
          q + .ofNat 64 (head ++ [head[head.length - offset]]).length := by
        rw [out, output, BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [List.length_append, List.length_cons, List.length_nil]
      have distance' : u.regs.rcx.toBitVec = .ofNat 64 offset := by rw [cx]; exact distance
      have memory' : u.dmem =⋆ Eq (((head ++ [head[head.length - offset]]) ++ tail).At q) ⋆ R := by
        simpa only [List.append_assoc, List.singleton_append] using memory
      have position : pc = (exe).addrOf (192 + 5 * (first + 1)) := by
        simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using target
      subst pc
      refine eventually_weaken _ _ _ _ ?_
        (ih (first + 1) (by omega) u (head ++ [head[head.length - offset]]) tail
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp_all) (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
          dest distance' memory')
      rintro st ⟨keep, pc, memory, out, rem', cx'⟩
      refine ⟨keep.trans saved, ?_, ?_, ?_, rem'.trans rem, cx'.trans cx⟩
      · simpa only [Nat.add_assoc, Nat.add_comm 1 count] using pc
      · simpa only [copyBack, List.drop_succ_cons] using memory
      · simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_assoc, Nat.add_comm 1 count] using out

end
end SnappyAsm.X64.Block
