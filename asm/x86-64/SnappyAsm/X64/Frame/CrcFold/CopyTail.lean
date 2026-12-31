import SnappyAsm.X64.Frame.CrcFold.Loop
import SnappyAsm.X64.Block.CopyState

/-! # The last bytes of the copy

RSI, R10 and R11 keep describing the bytes the table program still has to add. R9, RDX and RCX
walk over them, first by sixteen and then one at a time. -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

/-- What the copy leaves alone among the registers. -/
def tailScratch (g : Reg64s) : Reg64s := { g with rax := 0, rcx := 0, rdx := 0, r9 := 0 }

structure TailInv (t s : MachineData) (B O : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (n : Nat) : Prop where
  regs : tailScratch t.regs = tailScratch s.regs
  df : t.df = s.df
  input : t.regs.r9.toBitVec = p + .ofNat 64 n
  output : t.regs.rdx.toBitVec = q + .ofNat 64 n
  remaining : t.regs.rcx.toBitVec = .ofNat 64 (B.length - n)
  memory : t.dmem =⋆ Eq (B.At p) ⋆ (Eq ((copied B O n).At q) ⋆ R)

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

private theorem small (size n : Nat) (h : size < 2 ^ 64) :
    (BitVec.ofNat 64 (size - n)).toNat = size - n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- From the first loop to the second. -/
theorem vectors_exec (i : Nat) (code : Here P i copyTail)
    (vectors : P.findIdx? (·.isLabel ".Lsnappy_copy_vectors") = some (i + 2))
    (bytes : P.findIdx? (·.isLabel ".Lsnappy_copy_bytes") = some (i + 11))
    (s t : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hO : O.length = B.length) (hB : B.length < 2 ^ 64) (n : Nat) (hn : n ≤ B.length)
    (inv : TailInv t s B O p q R n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 11) ∧
        ∃ n', n' ≤ B.length ∧ TailInv st.data s B O p q R n') ⟨t, (exe).addrOf (i + 2)⟩ := by
  induction left : B.length - n using Nat.strongRecOn generalizing n t with
  | ind left ih =>
    subst left
    refine label_step (code 2 (by decide)) ?_
    refine cmp_const_step (code 3 (by decide)) inv.remaining rfl ?_
    intro f _ hcf
    rw [small _ _ hB] at hcf
    refine jb_step (i + 11) (code 4 (by decide)) bytes hcf ?_ ?_
    · intro _
      exact Eventually.done _ ⟨rfl, n, hn, inv.regs, inv.df, inv.input, inv.output,
        inv.remaining, inv.memory⟩
    · intro large
      change ¬ B.length - n < 16 at large
      have length := copied_length B O n hO hn
      refine load_step (s := stateOf t t.regs f t.dmem) n (code 5 (by decide)) inv.memory
        (by omega) (by omega) ?_ rfl ?_
      · change t.regs.r9.toBitVec + 0#64 = _
        rw [inv.input, BitVec.add_zero]
      have hm := inv.memory
      rw [sep_comm_l] at hm
      refine store_step n ((B.drop n).take 16) (code 6 (by decide)) hm (by rw [length]; omega)
        (by rw [length]; omega) (by simp; omega) ?_ (getX_setX_self _ _ _) ?_
      · change t.regs.rdx.toBitVec + 0#64 = _
        rw [inv.output, BitVec.add_zero]
      intro m hm'
      rw [copied_next B O n 16 hO (by omega), sep_comm_l] at hm'
      dsimp only [stateOf]
      generalize setX t.zmms .mm9 _ = z
      change Eventually (step1 exe) _ ⟨stateOf { t with zmms := z } t.regs f m, (exe).addrOf (i + 7)⟩
      have next : BitVec.ofNat 64 n + 16#64 = .ofNat 64 (n + 16) := (BitVec.ofNat_add _ _).symm
      refine add_const_step (code 7 (by decide)) (w := p + .ofNat 64 (n + 16)) ?_ ?_
      · change t.regs.r9.toBitVec + 16#64 = _
        rw [inv.input, BitVec.add_assoc, next]
      intro f1
      refine add_const_step (code 8 (by decide)) (w := q + .ofNat 64 (n + 16)) ?_ ?_
      · change t.regs.rdx.toBitVec + 16#64 = _
        rw [inv.output, BitVec.add_assoc, next]
      intro f2
      refine sub_const_step (code 9 (by decide)) ?_
      intro f3
      refine jump_step (i + 2) (code 10 (by decide)) vectors ?_
      refine ih (B.length - (n + 16)) (by omega) _ (n + 16) (by omega) ?_ rfl
      refine ⟨inv.regs, inv.df, rfl, rfl, ?_, hm'⟩
      change t.regs.rcx.toBitVec - 16#64 = _
      rw [inv.remaining, show 16#64 = BitVec.ofNat 64 16 from rfl, Crc.count_sub _ _ (by omega)]
      congr 1

/-- The second loop ends with every byte copied. -/
theorem bytes_exec (i : Nat) (code : Here P i copyTail)
    (bytes : P.findIdx? (·.isLabel ".Lsnappy_copy_bytes") = some (i + 11))
    (done : P.findIdx? (·.isLabel ".Lsnappy_copy_done") = some (i + 20))
    (s t : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hO : O.length = B.length) (hB : B.length < 2 ^ 64) (n : Nat) (hn : n ≤ B.length)
    (inv : TailInv t s B O p q R n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 21) ∧ TailInv st.data s B O p q R B.length)
      ⟨t, (exe).addrOf (i + 11)⟩ := by
  induction left : B.length - n generalizing n t with
  | zero =>
    obtain rfl : n = B.length := by omega
    refine label_step (code 11 (by decide)) ?_
    refine test_step (code 12 (by decide)) inv.remaining ?_
    intro f hz
    rw [Nat.sub_self] at hz
    refine jz_step (i + 20) (code 13 (by decide)) done hz ?_ (fun h => absurd rfl h)
    intro _
    refine label_step (code 20 (by decide)) ?_
    exact Eventually.done _ ⟨rfl, inv.regs, inv.df, inv.input, inv.output, inv.remaining,
      inv.memory⟩
  | succ left ih =>
    refine label_step (code 11 (by decide)) ?_
    refine test_step (code 12 (by decide)) inv.remaining ?_
    intro f hz
    refine jz_step (i + 20) (code 13 (by decide)) done hz ?_ ?_
    · intro zero
      have := congrArg BitVec.toNat zero
      rw [small _ _ hB] at this
      exact absurd this (by simp; omega)
    intro _
    have hlt : n < B.length := by omega
    have length := copied_length B O n hO hn
    refine load_byte_step n (code 14 (by decide)) inv.memory hlt (by omega) ?_ ?_
    · change t.regs.r9.toBitVec + 0#64 = _
      rw [inv.input, BitVec.add_zero]
    have hm := inv.memory
    rw [sep_comm_l] at hm
    refine Block.store_byte_step n B[n] (code 15 (by decide)) hm (by rw [length]; exact hlt)
      (by rw [length]; omega) ?_ ?_ ?_
    · change t.regs.rdx.toBitVec + 0#64 = _
      rw [inv.output, BitVec.add_zero]
    · exact Block.loaded_low_byte _ _
    intro m hm'
    rw [show [B[n]] = (B.drop n).take 1 by rw [List.drop_eq_getElem_cons hlt]; rfl,
      copied_next B O n 1 hO (by omega), sep_comm_l] at hm'
    have next : BitVec.ofNat 64 n + 1#64 = .ofNat 64 (n + 1) := (BitVec.ofNat_add _ _).symm
    refine inc_step (code 16 (by decide)) (v := p + .ofNat 64 (n + 1)) ?_ ?_
    · change t.regs.r9.toBitVec + 1#64 = _
      rw [inv.input, BitVec.add_assoc, next]
    intro f1
    refine inc_step (code 17 (by decide)) (v := q + .ofNat 64 (n + 1)) ?_ ?_
    · change t.regs.rdx.toBitVec + 1#64 = _
      rw [inv.output, BitVec.add_assoc, next]
    intro f2
    refine dec_step (code 18 (by decide)) (v := .ofNat 64 (B.length - (n + 1))) ?_ ?_
    · change t.regs.rcx.toBitVec - 1#64 = _
      rw [inv.remaining, show 1#64 = BitVec.ofNat 64 1 from rfl, Crc.count_sub _ _ (by omega)]
      congr 1
    intro f3 _
    refine jump_step (i + 11) (code 19 (by decide)) bytes ?_
    exact ih _ (n + 1) (by omega) ⟨inv.regs, inv.df, rfl, rfl, rfl, hm'⟩ (by omega)

theorem copyTail_exec (i : Nat) (code : Here P i copyTail)
    (vectors : P.findIdx? (·.isLabel ".Lsnappy_copy_vectors") = some (i + 2))
    (bytes : P.findIdx? (·.isLabel ".Lsnappy_copy_bytes") = some (i + 11))
    (done : P.findIdx? (·.isLabel ".Lsnappy_copy_done") = some (i + 20))
    (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hO : O.length = B.length) (hB : B.length < 2 ^ 64) (n : Nat) (hn : n ≤ B.length)
    (cursor : Cursor true s.regs p q B.length n)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((copied B O n).At q) ⋆ R)) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 21) ∧ Kept st.data s ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.r10 = s.regs.r10 ∧
        st.data.regs.r11 = s.regs.r11 ∧
        (st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq (B.At q) ⋆ R))) ⟨s, (exe).addrOf i⟩ := by
  refine move_step (code 0 (by decide)) rfl ?_
  refine move_step (code 1 (by decide)) rfl ?_
  refine eventually_trans _ _ _ _ (vectors_exec i code vectors bytes s _ B O p q R hO hB n hn
    ⟨rfl, rfl, cursor.input, cursor.output rfl, cursor.remaining, hm⟩) ?_
  rintro ⟨t, pc⟩ ⟨rfl, n', hn', inv⟩
  refine eventually_weaken _ _ _ _ ?_ (bytes_exec i code bytes done s t B O p q R hO hB n' hn' inv)
  rintro st ⟨hpc, inv⟩
  have regs := inv.regs
  have kept := congrArg scratch regs
  have rsi := congrArg Reg64s.rsi regs
  have r10 := congrArg Reg64s.r10 regs
  have r11 := congrArg Reg64s.r11 regs
  refine ⟨hpc, ⟨kept, inv.df⟩, rsi, r10, r11, ?_⟩
  have h := inv.memory
  rw [copied, List.take_length, List.drop_eq_nil_of_le (by omega), List.append_nil] at h
  exact h

end
end SnappyAsm.X64.Frame.CrcFold
