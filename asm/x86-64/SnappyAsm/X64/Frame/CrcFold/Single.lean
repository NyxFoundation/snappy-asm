import SnappyAsm.X64.Frame.CrcFold.Fold
import SnappyAsm.X64.Block.MemorySteps

/-! # One lane to its end, and the quadword after it -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

def partAt (copy : Bool) : Nat := if copy then 248 else 223

section
variable (copy : Bool)
local notation "P" => program copy

theorem single_here : Here P (singleAt copy) [mark copy "single",
    ins (.cmp (.reg .r11) (.imm (.int64 16))), branch copy .c "reduce"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem one_step_here : Here P (singleAt copy + 3) (stepLane copy 0) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem one_skip_here : Here P (singleAt copy + 3 + stepLength copy) (skip copy 16) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem one_again_here : Here P (singleAt copy + 3 + stepLength copy + startLength copy)
    (jump copy "single" :: mark copy "reduce" :: reduceCode) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem reduce_label : (P).findIdx? (·.isLabel (label copy "reduce")) =
    some (singleAt copy + 3 + stepLength copy + startLength copy + 1) := by
  cases copy <;> decide +kernel
theorem word_at : singleAt copy + 3 + stepLength copy + startLength copy + 1 + 1 + 29 = wordAt copy := by
  cases copy <;> rfl

theorem word_here : Here P (wordAt copy) ([mark copy "word",
    ins (.cmp (.reg .r11) (.imm (.int64 8))), branch copy .c "part",
    ins (.mov (.reg .rax) (.mem (at_ .rsi 0)))] ++ storeWord copy 0 .rax) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem quad_here : Here P (wordAt copy + startLength copy + 2)
    (ins (.xor (.reg .r10) (.reg .rax)) :: quadCode .r10) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem word_skip_here : Here P (wordAt copy + startLength copy + 2 + 1 + 32) (skip copy 8) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem part_label : (P).findIdx? (·.isLabel (label copy "part")) = some (partAt copy) := by
  cases copy <;> decide +kernel
theorem part_at : wordAt copy + startLength copy + 2 + 1 + 32 + startLength copy = partAt copy := by
  cases copy <;> rfl
end

theorem value_of (bytes : List UInt8) : BitVec.ofInt 64 (Int.ofBytes bytes) = value bytes := by
  rw [int_ofBytes_nat, BitVec.ofInt_natCast, value]

theorem wide_register (c : BitVec 32) (x : BitVec 64) :
    c.zeroExtend 64 ^^^ x = c.setWidth 64 ^^^ x := by rw [BitVec.zeroExtend_eq_setWidth]

section
variable {copy : Bool} [WellFormedLayout (program copy)]
local notation "exe" => Kraken.Program.toExecutable (program copy)

theorem single_exec (s t : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (n : Nat) (inv : Lane copy t s B O p q R c n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (wordAt copy) ∧
        ∃ n, 16 ≤ n ∧ B.length - n < 16 ∧ Done copy st.data s B O p q R c n)
      ⟨t, (exe).addrOf (singleAt copy)⟩ := by
  induction left : B.length - n using Nat.strongRecOn generalizing n t with
  | ind left ih =>
    subst left
    have code := single_here copy
    refine label_step code.head ?_
    refine cmp_const_step code.tail.head inv.cursor.remaining rfl ?_
    intro f _ hcf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcf
    refine jb_step _ code.tail.tail.head (reduce_label copy) hcf ?_ ?_
    · intro few
      have last := (one_again_here copy).tail
      refine label_step last.head ?_
      refine eventually_weaken _ _ _ _ ?_ (reduce_exec _ last.tail _)
      rintro st ⟨hpc, hk, mem, si, dx, count, -, r10⟩
      refine ⟨hpc.trans (congrArg (exe).addrOf (word_at copy)), n, inv.some, few, ⟨hk.trans (Kept.trans (t := t) ⟨rfl, rfl⟩ inv.kept),
        inv.le, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [si]; exact inv.cursor.input
      · intro h; rw [dx]; exact inv.cursor.output h
      · rw [count]; exact inv.cursor.remaining
      · rw [mem]; exact inv.memory
      · rw [r10]
        exact congrArg (BitVec.zeroExtend 64) inv.crc
    intro large
    change ¬ B.length - n < 16 at large
    have step := one_step_here copy
    refine eventually_trans _ _ _ _ (fold_exec .mm0 (by decide) (by decide) step.left.left _ _ _
      inv.constant) ?_
    rintro ⟨u, pc⟩ ⟨rfl, hu, mem, others, folded⟩
    dsimp only at hu mem others folded
    refine eventually_trans _ _ _ _ (next_exec copy 0 (by decide) (i := singleAt copy + 3 + 4)
      step.left.right u B O p q R n hO hB (by omega) (by rw [mem]; exact inv.memory)
      (by rw [hu.regs]; exact inv.cursor.input) (fun h => by rw [hu.regs]; exact inv.cursor.output h)) ?_
    rintro ⟨v, pc⟩ ⟨rfl, hv, keep, loaded, mem'⟩
    dsimp only at hv keep loaded mem'
    refine pxor_step (r := .mm0) (a := .mm9) (by
      have := step.right.head
      cases copy <;> exact this) ?_
    have length : ((B.drop n).take 16).length = 16 := by simp; omega
    have crc : laneCrc (getX v.zmms .mm0 ^^^ getX v.zmms .mm9) = crcBytes c (B.take (n + 16)) := by
      rw [keep _ (by decide), folded, loaded, laneAt, Nat.mul_zero, List.drop_zero,
        lane_step _ _ _ length inv.crc, ← crcBytes_append, ← List.take_add]
    have at_skip : singleAt copy + 3 + 4 + (nextCode copy 0).length + 1 =
        singleAt copy + 3 + stepLength copy := by cases copy <;> rfl
    rw [at_skip]
    have kept : Kept v s := Kept.trans (t := t) ⟨congrArg scratch (hv.regs.trans hu.regs),
      hv.df.trans hu.df⟩ inv.kept
    have cursor : Cursor copy v.regs p q B.length n := by
      rw [hv.regs, hu.regs]; exact ⟨inv.cursor.input, inv.cursor.output, inv.cursor.remaining⟩
    refine eventually_trans _ _ _ _ (skip_exec 16 16 rfl _ (one_skip_here copy) _ p q B.length n
      cursor (by omega)) ?_
    rintro ⟨w, pc⟩ ⟨rfl, hw, zw, mw, -, cursorW⟩
    dsimp only at hw zw mw cursorW
    refine jump_step (singleAt copy) (one_again_here copy).head (single_label copy) ?_
    refine ih (B.length - (n + 16)) (by omega) _ (n + 16) ⟨⟨hw.trans (Kept.trans (t := v) ⟨rfl, rfl⟩ kept), by omega,
      cursorW, ?_⟩, by omega, ?_, ?_⟩ rfl
    · dsimp only
      rw [mw]
      exact mem'
    · dsimp only
      rw [zw, getX_setX_ne _ _ (by decide), keep _ (by decide), others _ (by decide) (by decide)]
      exact inv.constant
    · dsimp only
      rw [zw, getX_setX_self]
      exact crc

/-- One more quadword, if it is there. Fewer than eight bytes are left then. -/
theorem word_exec (s t : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (n : Nat) (small : B.length - n < 16) (whole : n = 0 ∨ 8 ≤ n) (inv : Done copy t s B O p q R c n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (partAt copy) ∧
        ∃ n, B.length - n < 8 ∧ (n = 0 ∨ 8 ≤ n) ∧ Done copy st.data s B O p q R c n)
      ⟨t, (exe).addrOf (wordAt copy)⟩ := by
  have code := word_here copy
  refine label_step code.left.head ?_
  refine cmp_const_step code.left.tail.head inv.cursor.remaining rfl ?_
  intro f _ hcf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hcf
  refine jb_step _ code.left.tail.tail.head (part_label copy) hcf ?_ ?_
  · intro few
    exact Eventually.done _ ⟨rfl, n, few, whole, ⟨⟨inv.kept.regs, inv.kept.df⟩, inv.le, inv.cursor, inv.memory⟩, inv.crc⟩
  intro large
  change ¬ B.length - n < 8 at large
  refine Block.load_word_step n code.left.tail.tail.tail.head inv.memory (by omega) (by omega)
    (by change t.regs.rsi.toBitVec + 0#64 = _; rw [inv.cursor.input, BitVec.add_zero]) ?_
  rw [value_of]
  have length : ((B.drop n).take 8).length = 8 := by simp; omega
  have stored : ∀ post, (∀ m, (m =⋆ Eq (B.At p) ⋆ Output copy (copied B O (n + 8)) q R) →
      Eventually (step1 exe) post ⟨stateOf t (t.regs.set64 .rax (value ((B.drop n).take 8))) f m,
        (exe).addrOf (wordAt copy + startLength copy + 2)⟩) →
      Eventually (step1 exe) post ⟨stateOf t (t.regs.set64 .rax (value ((B.drop n).take 8))) f t.dmem,
        (exe).addrOf (wordAt copy + 4)⟩ := by
    intro post next
    cases copy with
    | false => exact next _ inv.memory
    | true =>
      have size := copied_length B O n (hO rfl) inv.le
      have hm := inv.memory
      rw [Output, ite_eq_left rfl, sep_comm_l] at hm
      refine Block.store_word_step n ((B.drop n).take 8) code.right.head hm (by rw [size]; omega)
        (by rw [size]; omega) length
        (by change t.regs.rdx.toBitVec + 0#64 = _; rw [inv.cursor.output rfl, BitVec.add_zero])
        (value_of _).symm ?_
      intro m hm
      refine next m ?_
      rw [copied_next B O n 8 (hO rfl) (by omega), sep_comm_l] at hm
      exact hm
  refine stored _ ?_
  intro m hm
  refine xorq_step (quad_here copy).head ?_
  intro f'
  refine eventually_trans _ _ _ _ (quad_exec .r10 _ (quad_here copy).tail _) ?_
  rintro ⟨u, pc⟩ ⟨rfl, hu, mu, si, dx, count, -, r10⟩
  dsimp only at hu mu si dx count r10
  have cursor : Cursor copy u.regs p q B.length n :=
    ⟨by rw [si]; exact inv.cursor.input, fun h => by rw [dx]; exact inv.cursor.output h,
      by rw [count]; exact inv.cursor.remaining⟩
  refine eventually_trans _ _ _ _ (skip_exec 8 8 rfl _ (word_skip_here copy) _ p q B.length n cursor
    (by omega)) ?_
  rintro ⟨w, pc⟩ ⟨rfl, hw, -, mw, kw, cursorW⟩
  dsimp only at hw mw kw cursorW
  refine Eventually.done _ ⟨congrArg (exe).addrOf (part_at copy), n + 8, by omega, .inr (by omega),
    ⟨(hw.trans hu).trans (Kept.trans (t := t) ⟨rfl, rfl⟩ inv.kept), by omega, cursorW, ?_⟩, ?_⟩
  · dsimp only
    rw [mw, mu]
    exact hm
  · dsimp only
    rw [kw, r10]
    change (wordCrc (t.regs.r10.toBitVec ^^^ value ((B.drop n).take 8))).zeroExtend 64 = _
    rw [inv.crc, wide_register, word_step _ _ length, ← crcBytes_append, ← List.take_add]

end
end SnappyAsm.X64.Frame.CrcFold
