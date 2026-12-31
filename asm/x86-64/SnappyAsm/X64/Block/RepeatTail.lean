import SnappyAsm.X64.Block.RepeatGuard

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

def RepeatPost (s : MachineData) (head tail : List UInt8) (q : BitVec 64)
    (R : Mem 64 → Prop) (byte : UInt8) (count : Nat) (st : MachineState) : Prop :=
  fillSaved st.data = fillSaved s ∧ st.pc = (exe).addrOf 417 ∧
  (st.data.dmem =⋆ Eq ((head ++ List.replicate count byte ++ tail.drop count).At q) ⋆ R) ∧
  st.data.regs.r8.toBitVec = q + .ofNat 64 (head.length + count) ∧ st.data.regs.r11 = 0

theorem repeat_tail (count : Nat) (s : MachineData) (head tail : List UInt8) (byte : UInt8)
    (q : BitVec 64) (R : Mem 64 → Prop) (nonempty : 0 < head.length)
    (room : count ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (value : s.regs.rax.toBitVec = broadcastByte byte)
    (remaining : s.regs.r11.toBitVec = .ofNat 64 count)
    (hm : s.dmem =⋆ Eq ((head ++ tail).At q) ⋆ R) :
    Eventually (step1 exe) (RepeatPost s head tail q R byte count)
      ⟨s, (exe).addrOf 276⟩ := by
  induction count generalizing s head tail with
  | zero =>
    refine eventually_weaken _ _ _ _ ?_ (repeat_tail_guard s)
    rintro st ⟨f, state, pc⟩
    have zero : s.regs.r11 = 0 := UInt64.toBitVec_inj.mp remaining
    rw [ite_eq_left zero] at pc
    refine ⟨by rw [state]; rfl, pc, ?_, ?_, ?_⟩
    · simpa only [state, List.replicate_zero, List.append_nil, List.drop_zero] using hm
    · simpa only [state, Nat.add_zero] using output
    · simpa only [state] using zero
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
      refine eventually_trans _ _ _ _ (repeat_tail_guard s) ?_
      rintro ⟨t, pc⟩ ⟨f, state, target⟩
      cases state
      rw [ite_eq_right active] at target
      dsimp only at target
      subst pc
      refine eventually_trans _ _ _ _
        (repeat_byte {s with status := f} head tail old byte q R
          (by simpa only [List.length_cons, Nat.add_assoc] using bound) output value hm) ?_
      rintro ⟨u, pc⟩ ⟨saved, rfl, memory, out, rest⟩
      have dest : u.regs.r8.toBitVec = q + .ofNat 64 (head ++ [byte]).length := by
        rw [out, output, BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [List.length_append, List.length_cons, List.length_nil]
      have rem : u.regs.r11.toBitVec = .ofNat 64 count := by
        rw [rest, remaining]
        exact BitVec.ofNat_sub_ofNat_of_le (count + 1) 1 (by decide) (by omega)
      have value' : u.regs.rax.toBitVec = broadcastByte byte :=
        (congrArg (fun v => v.regs.rax.toBitVec) saved).trans value
      have memory' : u.dmem =⋆ Eq (((head ++ [byte]) ++ tail).At q) ⋆ R := by
        simpa only [List.append_assoc, List.singleton_append] using memory
      refine eventually_weaken _ _ _ _ ?_
        (ih u (head ++ [byte]) tail (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (by simp_all) (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
          dest value' rem memory')
      rintro st ⟨keep, pc, memory, out, zero⟩
      refine ⟨keep.trans saved, pc, ?_, ?_, zero⟩
      · simpa only [List.replicate_succ, List.drop_succ_cons,
          List.append_assoc, List.singleton_append] using memory
      · simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_assoc, Nat.add_comm 1 count] using out

end
end SnappyAsm.X64.Block
