import SnappyAsm.X64.Block.BackrefByte

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def BackrefCopyPost (s : MachineData) (head tail : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (offset count : Nat) (valid : 0 < offset ∧ offset ≤ head.length)
    (st : MachineState) : Prop :=
  backSaved st.data = backSaved s ∧ st.pc = (exe).addrOf 417 ∧
  (st.data.dmem =⋆ Eq ((copyBack count head offset valid ++ tail.drop count).At q) ⋆ R) ∧
  st.data.regs.r8.toBitVec = q + .ofNat 64 (head.length + count) ∧
  st.data.regs.r11 = 0 ∧ st.data.regs.rcx = s.regs.rcx

/-- Byte tails implement evolving-output overlap, including offsets below a word. -/
theorem backref_tail (count : Nat) (s : MachineData) (head tail : List UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (offset : Nat)
    (valid : 0 < offset ∧ offset ≤ head.length) (room : count ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (distance : s.regs.rcx.toBitVec = .ofNat 64 offset)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (BackrefCopyPost s head tail q R offset count valid)
      ⟨s, (exe).addrOf 248⟩ := by
  induction count generalizing s head tail with
  | zero =>
    refine eventually_weaken _ _ _ _ ?_ (backref_tail_guard s)
    rintro st ⟨f, state, pc⟩
    have zero : s.regs.r11 = 0 := UInt64.toBitVec_inj.mp remaining
    rw [ite_eq_left zero] at pc
    refine ⟨by rw [state]; rfl, pc, ?_, ?_, ?_, ?_⟩
    · simpa only [state, copyBack, List.drop_zero] using hm
    · simpa only [state, Nat.add_zero] using output
    · simpa only [state] using zero
    · rw [state]
  | succ count ih =>
    cases tail with
    | nil => simp at room
    | cons old tail =>
      have active : s.regs.r11 ≠ 0 := by
        intro zero
        have h := congrArg BitVec.toNat remaining
        rw [zero] at h
        change 0 = (count + 1) % 2 ^ 64 at h
        rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
      refine eventually_trans _ _ _ _ (backref_tail_guard s) ?_
      rintro ⟨t, pc⟩ ⟨f, state, target⟩
      cases state
      rw [ite_eq_right active] at target
      dsimp only at target
      subst pc
      refine eventually_trans _ _ _ _
        (backref_byte {s with status := f} head tail old q R offset valid
          (by simpa only [List.length_cons, Nat.add_assoc] using bound) output distance hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, rfl, memory, out, rest, cx⟩
      have dest : u.regs.r8.toBitVec =
          q + .ofNat 64 (head ++ [head[head.length - offset]]).length := by
        rw [out, output, BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [List.length_append, List.length_cons, List.length_nil]
      have rem : u.regs.r11.toBitVec = .ofNat 64 count := by
        rw [rest, remaining]
        exact BitVec.ofNat_sub_ofNat_of_le (count + 1) 1 (by decide) (by omega)
      have distance' : u.regs.rcx.toBitVec = .ofNat 64 offset := by rw [cx]; exact distance
      have memory' : u.dmem =⋆ Eq (((head ++ [head[head.length - offset]]) ++ tail).At q) ⋆ R := by
        simpa only [List.append_assoc, List.singleton_append] using memory
      refine eventually_weaken _ _ _ _ ?_
        (ih u (head ++ [head[head.length - offset]]) tail
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp_all) (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
          dest distance' rem memory')
      rintro st ⟨keep, pc, memory, out, zero, cx'⟩
      refine ⟨keep.trans saved, pc, ?_, ?_, zero, cx'.trans cx⟩
      · simpa only [copyBack, List.drop_succ_cons] using memory
      · simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_assoc, Nat.add_comm 1 count] using out

end
end SnappyAsm.X64.Block
