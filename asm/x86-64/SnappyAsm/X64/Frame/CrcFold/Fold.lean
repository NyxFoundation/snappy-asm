import SnappyAsm.X64.Frame.CrcFold.Join

/-! # The first lanes of both programs

However long the input, the program comes to one lane (`Lane`) or, below sixteen bytes, straight to
its last quadword with the register in R10 (`Done`). -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

/-! ## Where the pieces are -/

def bodyAt (copy : Bool) : Nat := if copy then 7 else 6
def seedAt (copy : Bool) : Nat := if copy then 36 else 27
def loopAt (copy : Bool) : Nat := if copy then 43 else 33
def joinAt (copy : Bool) : Nat := if copy then 105 else 86
def shortAt (copy : Bool) : Nat := if copy then 147 else 128
def singleAt (copy : Bool) : Nat := if copy then 163 else 142
def wordAt (copy : Bool) : Nat := if copy then 207 else 184
def startLength (copy : Bool) : Nat := if copy then 3 else 2

section
variable (copy : Bool)
local notation "P" => program copy

theorem head_here : Here P 0 (head copy) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem constants_here : Here P (bodyAt copy) (constants 0x6577b24500000000 0x7417153f00000000) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem start_here : ∀ j < 8, Here P (bodyAt copy + 5 + startLength copy * j) (startLane copy j) := by
  have h : ∀ j : Fin 8, ((program copy).drop (bodyAt copy + 5 + startLength copy * j)).take
      (startLane copy j).length = startLane copy j := by cases copy <;> decide +kernel
  exact fun j hj => Here.of_eq (h ⟨j, hj⟩)
theorem seed_here : Here P (seedAt copy)
    (seedCode ++ advance copy ++ [branch copy .c "join", mark copy "loop"]) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem enter_here : Here P (seedAt copy + 2 + advanceLength copy)
    [branch copy .c "join", mark copy "loop"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem loop_here : Here P (loopAt copy) [mark copy "loop"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem step_here : ∀ j < 8, Here P (loopAt copy + 1 + stepLength copy * j) (stepLane copy j) := by
  have h : ∀ j : Fin 8, ((program copy).drop (loopAt copy + 1 + stepLength copy * j)).take
      (stepLane copy j).length = stepLane copy j := by cases copy <;> decide +kernel
  exact fun j hj => Here.of_eq (h ⟨j, hj⟩)
theorem again_here : Here P (loopAt copy + 1 + stepLength copy * 8) (advance copy) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem leave_here : Here P (loopAt copy + 1 + stepLength copy * 8 + advanceLength copy)
    [branch copy .nc "loop", mark copy "join"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem close_here : Here P (joinAt copy)
    (mark copy "join" :: constants 0x3743f7bd00000000 0x3171d43000000000) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem join_here : ∀ j < 7, Here P (joinAt copy + 6 + 5 * j) (joinLane (j + 1)) := by
  have h : ∀ j : Fin 7, ((program copy).drop (joinAt copy + 6 + 5 * j)).take
      (joinLane (j + 1)).length = joinLane (j + 1) := by cases copy <;> decide +kernel
  exact fun j hj => Here.of_eq (h ⟨j, hj⟩)
theorem leave_wide_here : Here P (joinAt copy + 6 + 5 * 7) [jump copy "single"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem short_here : Here P (shortAt copy) [mark copy "short",
    ins (.cmp (.reg .r11) (.imm (.int64 16))), branch copy .c "word"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem one_here : Here P (shortAt copy + 3) (constants 0x3743f7bd00000000 0x3171d43000000000) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem first_here : Here P (shortAt copy + 3 + 5) (startLane copy 0) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem first_seed_here : Here P (shortAt copy + 8 + startLength copy) seedCode := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem first_skip_here : Here P (shortAt copy + 8 + startLength copy + 2) (skip copy 16) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem fold_label : (P).findIdx? (·.isLabel (label copy "loop")) = some (loopAt copy) := by
  cases copy <;> decide +kernel
theorem join_label : (P).findIdx? (·.isLabel (label copy "join")) = some (joinAt copy) := by
  cases copy <;> decide +kernel
theorem short_label : (P).findIdx? (·.isLabel (label copy "short")) = some (shortAt copy) := by
  cases copy <;> decide +kernel
theorem single_label : (P).findIdx? (·.isLabel (label copy "single")) = some (singleAt copy) := by
  cases copy <;> decide +kernel
theorem word_label : (P).findIdx? (·.isLabel (label copy "word")) = some (wordAt copy) := by
  cases copy <;> decide +kernel
end

theorem seed_width (c : BitVec 32) : (c.setWidth 64).setWidth 128 = c.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : i < 64
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge c i (by omega)]

theorem again_at (copy : Bool) :
    loopAt copy + 1 + stepLength copy * 8 + advanceLength copy + 1 = joinAt copy := by
  cases copy <;> rfl
theorem seed_at (copy : Bool) : bodyAt copy + 5 + startLength copy * 8 = seedAt copy := by
  cases copy <;> rfl
theorem loop_at (copy : Bool) : seedAt copy + 2 + advanceLength copy + 1 = loopAt copy := by
  cases copy <;> rfl

section
variable {copy : Bool} [WellFormedLayout (program copy)]
local notation "exe" => Kraken.Program.toExecutable (program copy)

/-- The first `j` lanes loaded. -/
theorem starts_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64) (room : 128 ≤ B.length)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O 0) q R)
    (cursor : Cursor copy s.regs p q B.length 0) (hk : getX s.zmms .mm8 = k128)
    (j : Nat) (hj : j ≤ 8) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (bodyAt copy + 5 + startLength copy * j) ∧
        SameScalars st.data s ∧ getX st.data.zmms .mm8 = k128 ∧
        (∀ l < j, laneValues st.data.zmms l = laneAt B l) ∧
        (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O (16 * j)) q R))
      ⟨s, (exe).addrOf (bodyAt copy + 5)⟩ := by
  induction j with
  | zero => exact Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, hk, fun l hl => absurd hl (Nat.not_lt_zero l), hm⟩
  | succ j ih =>
    refine eventually_trans _ _ _ _ (ih (by omega)) ?_
    rintro ⟨t, pc⟩ ⟨rfl, ht, constant, done, mem⟩
    dsimp only at ht constant done mem
    have here := start_here copy j (by omega)
    refine eventually_trans _ _ _ _ (next_exec copy j (by omega) here.left t B O p q R 0 hO hB
      (by omega) (by simpa only [Nat.zero_add] using mem) (by rw [ht.regs]; exact cursor.input)
      (fun h => by rw [ht.regs]; exact cursor.output h)) ?_
    rintro ⟨u, pc⟩ ⟨rfl, hu, keep, loaded, mem'⟩
    dsimp only at hu keep loaded mem'
    refine movdqa_step here.right.head ?_
    have lane := laneReg_ne j (by omega)
    refine Eventually.done _ ⟨?_, ⟨hu.regs.trans ht.regs, hu.df.trans ht.df⟩, ?_, ?_, ?_⟩
    · apply congrArg (exe).addrOf
      cases copy <;> simp [nextCode, startLength] <;> omega
    · dsimp only
      rw [getX_setX_ne _ _ (Ne.symm lane.1), keep _ (by decide), constant]
    · intro l hl
      by_cases e : l = j
      · subst e
        rw [laneValues, getX_setX_self, loaded, List.drop_zero]
      · rw [laneValues, getX_setX_ne _ _ (fun h => e (laneReg_inj l (by omega) j (by omega) h)),
          keep _ (laneReg_ne l (by omega)).2]
        exact done l (by omega)
    · simpa only [Nat.zero_add] using mem'

/-- Everything before the loop. -/
theorem start_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (room : 128 ≤ B.length) (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy O q R)
    (cursor : Cursor copy s.regs p q B.length 0) (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (if B.length - 128 < 128 then joinAt copy else loopAt copy) ∧
        Kept st.data s ∧ Inv copy st.data B O p q R c 128) ⟨s, (exe).addrOf (bodyAt copy)⟩ := by
  refine eventually_trans _ _ _ _ (constants_exec _ _ _ (constants_here copy) s) ?_
  rintro ⟨a, pc⟩ ⟨rfl, ra, da, ma, -, ka⟩
  dsimp only at ra da ma ka
  have ea : Kept a s := ⟨by rw [ra]; rfl, da⟩
  have cursorA : Cursor copy a.regs p q B.length 0 := by
    rw [ra]; exact ⟨cursor.input, cursor.output, cursor.remaining⟩
  refine eventually_trans _ _ _ _ (starts_exec a B O p q R hO hB room
    (by rw [ma, copied, List.take_zero, List.drop_zero, List.nil_append]; exact hm)
    cursorA ka 8 (Nat.le_refl 8)) ?_
  rintro ⟨b, pc⟩ ⟨rfl, hb, kb, lanes, mb⟩
  dsimp only at hb kb lanes mb
  rw [seed_at]
  have code := seed_here copy
  refine movq_in_step code.head ?_
  refine pxor_step code.tail.head ?_
  generalize hz : setX (setX b.zmms .mm9 _) .mm0 _ = z
  have h0 : getX z .mm0 = laneAt B 0 ^^^ c.setWidth 128 := by
    have l0 := lanes 0 (by decide)
    rw [laneValues] at l0
    have r10 : b.regs.get64 .r10 = c.zeroExtend 64 := by
      rw [hb.regs, ra]; exact hc
    rw [← hz, getX_setX_self, getX_setX_ne _ _ (by decide), getX_setX_self, r10,
      BitVec.zeroExtend_eq_setWidth, seed_width]
    exact congrArg (· ^^^ _) l0
  have others (l : Nat) (hl : l < 8) (hpos : 0 < l) : laneValues z l = laneAt B l := by
    have ne : laneReg l ≠ .mm0 := fun h => absurd (laneReg_inj l hl 0 (by decide) h) (by omega)
    rw [← hz, laneValues, getX_setX_ne _ _ ne, getX_setX_ne _ _ (laneReg_ne l hl).2]
    exact lanes l hl
  have h8 : getX z .mm8 = k128 := by
    rw [← hz, getX_setX_ne _ _ (by decide), getX_setX_ne _ _ (by decide)]
    exact kb
  have crc : lanesCrc (laneValues z) 8 = crcBytes c (B.take 128) := by
    rw [← lanes_start c B room]
    refine lanesCrc_congr ?_
    intro l hl
    by_cases e : l = 0
    · subst e
      exact h0
    · rw [others l hl (by omega), ite_eq_right e, BitVec.xor_zero]
  let u : MachineData := { b with zmms := z }
  have cursorU : Cursor copy u.regs p q B.length 0 := by
    change Cursor copy b.regs p q B.length 0
    rw [hb.regs]
    exact cursorA
  refine eventually_trans _ _ _ _ (advance_exec copy (seedAt copy + 2) code.tail.tail.left u p q
    B.length 0 cursorU hB (by omega)) ?_
  rintro ⟨d, pc⟩ ⟨rfl, hd, zd, md, -, cursorD, hcf⟩
  dsimp only at hd zd md cursorD hcf
  have rest := enter_here copy
  have inv : ∀ f, Inv copy { d with status := f } B O p q R c 128 := by
    intro f
    refine ⟨by simpa only [Nat.zero_add] using cursorD, ?_, ?_, ?_⟩
    · dsimp only
      rw [md]
      exact mb
    · change getX d.zmms .mm8 = _
      rw [zd]
      exact h8
    · change lanesCrc (laneValues d.zmms) 8 = _
      rw [zd]
      exact crc
  have kept : Kept d s := hd.trans (Kept.trans ⟨congrArg scratch hb.regs, hb.df⟩ ea)
  simp only [Nat.zero_add] at hcf
  refine jb_step (joinAt copy) rest.head (join_label copy) hcf ?_ ?_
  · intro small
    exact Eventually.done _ ⟨by rw [ite_eq_left small], kept, inv d.status⟩
  · intro large
    exact Eventually.done _ ⟨by rw [ite_eq_right large, ← loop_at], kept, inv d.status⟩

/-- Rounds of the loop until fewer than 128 bytes are left. -/
theorem loop_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (n : Nat) (room : n + 128 ≤ B.length) (inv : Inv copy s B O p q R c n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (joinAt copy) ∧ Kept st.data s ∧
        ∃ n', n ≤ n' ∧ n' ≤ B.length ∧ B.length - n' < 128 ∧ Inv copy st.data B O p q R c n')
      ⟨s, (exe).addrOf (loopAt copy)⟩ := by
  induction left : B.length - n using Nat.strongRecOn generalizing n s with
  | ind left ih =>
    subst left
    refine label_step (loop_here copy).head ?_
    refine eventually_trans _ _ _ _ (steps_exec copy _ (step_here copy) s B O p q R n hO hB room
      inv.memory inv.cursor inv.constant 8 (Nat.le_refl 8)) ?_
    rintro ⟨t, pc⟩ ⟨rfl, ht, constant, lanes, -, mem⟩
    dsimp only at ht constant lanes mem
    have code := again_here copy
    refine eventually_trans _ _ _ _ (advance_exec copy _ code t p q B.length n
      (by rw [ht.regs]; exact inv.cursor) hB room) ?_
    rintro ⟨u, pc⟩ ⟨rfl, hu, zu, mu, -, cursorU, hcf⟩
    dsimp only at hu zu mu cursorU hcf
    have rest := leave_here copy
    have crc : lanesCrc (laneValues t.zmms) 8 = crcBytes c (B.take (n + 128)) := by
      rw [lanesCrc_congr lanes, lanes_step _ (B.drop n) (by simp; omega), inv.crc,
        ← crcBytes_append, ← List.take_add]
    have next : ∀ f, Inv copy { u with status := f } B O p q R c (n + 128) := by
      intro f
      refine ⟨cursorU, ?_, ?_, ?_⟩
      · dsimp only
        rw [mu]
        exact mem
      · change getX u.zmms .mm8 = _
        rw [zu]
        exact constant
      · change lanesCrc (laneValues u.zmms) 8 = _
        rw [zu]
        exact crc
    have kept : Kept u s := hu.trans ht.kept
    refine jae_step (loopAt copy) rest.head (fold_label copy) hcf ?_ ?_
    · intro large
      refine eventually_weaken _ _ _ _ ?_ (ih (B.length - (n + 128)) (by omega) _ (n + 128)
        (by omega) (next u.status) rfl)
      rintro st ⟨hpc, hk, n', le, h⟩
      exact ⟨hpc, hk.trans kept, n', by omega, h⟩
    · intro small
      exact Eventually.done _ ⟨by rw [← again_at], kept, n + 128, by omega, room, small, next u.status⟩

/-- After `n` bytes: the pointers stand behind them, and they are copied when copying. -/
structure Upto (copy : Bool) (t s : MachineData) (B O : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (n : Nat) : Prop where
  kept : Kept t s
  le : n ≤ B.length
  cursor : Cursor copy t.regs p q B.length n
  memory : t.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O n) q R

/-- `n` bytes are in the lane XMM0, and XMM8 moves it by sixteen. -/
structure Lane (copy : Bool) (t s : MachineData) (B O : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (c : BitVec 32) (n : Nat) : Prop extends Upto copy t s B O p q R n where
  some : 16 ≤ n
  constant : getX t.zmms .mm8 = 0x3171d43000000000#64 ++ 0x3743f7bd00000000#64
  crc : laneCrc (getX t.zmms .mm0) = crcBytes c (B.take n)

/-- `n` bytes are in the register, which is in R10. -/
structure Done (copy : Bool) (t s : MachineData) (B O : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (c : BitVec 32) (n : Nat) : Prop extends Upto copy t s B O p q R n where
  crc : t.regs.r10.toBitVec = (crcBytes c (B.take n)).zeroExtend 64

/-- From eight lanes to one. -/
theorem join_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (n : Nat) (some : 16 ≤ n) (hn : n ≤ B.length) (inv : Inv copy s B O p q R c n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (singleAt copy) ∧ Lane copy st.data s B O p q R c n)
      ⟨s, (exe).addrOf (joinAt copy)⟩ := by
  refine label_step (close_here copy).head ?_
  refine eventually_trans _ _ _ _ (constants_exec _ _ _ (close_here copy).tail s) ?_
  rintro ⟨a, pc⟩ ⟨rfl, ra, da, ma, oa, ka⟩
  dsimp only at ra da ma oa ka
  refine eventually_trans _ _ _ _ (joins_exec _ (join_here copy) a ka 7 (Nat.le_refl 7)) ?_
  rintro ⟨b, pc⟩ ⟨rfl, hb, mb, kb, -, value⟩
  dsimp only at hb mb kb value
  refine jump_step (singleAt copy) (leave_wide_here copy).head (single_label copy) ?_
  have crc : lanesCrc (laneValues a.zmms) 8 = crcBytes c (B.take n) := by
    rw [← inv.crc]
    refine lanesCrc_congr ?_
    intro l hl
    exact oa _ (laneReg_ne l hl).1 (laneReg_ne l hl).2
  have ea : Kept a s := ⟨by rw [ra]; rfl, da⟩
  refine Eventually.done _ ⟨rfl, ⟨⟨hb.kept.trans ea, hn, ⟨?_, ?_, ?_⟩, ?_⟩, some, kb.trans ka, value.trans crc⟩⟩
  · change b.regs.rsi.toBitVec = _
    rw [hb.regs, ra]
    exact inv.cursor.input
  · intro h
    change b.regs.rdx.toBitVec = _
    rw [hb.regs, ra]
    exact inv.cursor.output h
  · change b.regs.r11.toBitVec = _
    rw [hb.regs, ra]
    exact inv.cursor.remaining
  · dsimp only
    rw [mb, ma]
    exact inv.memory

/-- The pointers and the count go `k` bytes on. -/
theorem skip_exec (k : Nat) (v : Int64) (hv : v.toBitVec = .ofNat 64 k) (i : Nat)
    (code : Here (program copy) i (skip copy v)) (s : MachineData) (p q : BitVec 64) (size n : Nat)
    (cursor : Cursor copy s.regs p q size n) (room : n + k ≤ size) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + startLength copy) ∧ Kept st.data s ∧
        st.data.zmms = s.zmms ∧ st.data.dmem = s.dmem ∧ st.data.regs.r10 = s.regs.r10 ∧
        Cursor copy st.data.regs p q size (n + k)) ⟨s, (exe).addrOf i⟩ := by
  have next : BitVec.ofNat 64 n + .ofNat 64 k = .ofNat 64 (n + k) := (BitVec.ofNat_add _ _).symm
  have count : s.regs.r11.toBitVec - v.toBitVec = .ofNat 64 (size - (n + k)) := by
    rw [cursor.remaining, hv, Crc.count_sub _ _ (by omega), Nat.sub_sub]
  cases copy with
  | false =>
    refine add_const_step code.head (w := p + .ofNat 64 (n + k)) ?_ ?_
    · change s.regs.rsi.toBitVec + v.toBitVec = _
      rw [cursor.input, hv, BitVec.add_assoc, next]
    intro f1
    refine sub_const_step code.tail.head ?_
    intro f2
    exact Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨rfl, nofun, count⟩⟩
  | true =>
    refine add_const_step code.head (w := p + .ofNat 64 (n + k)) ?_ ?_
    · change s.regs.rsi.toBitVec + v.toBitVec = _
      rw [cursor.input, hv, BitVec.add_assoc, next]
    intro f1
    refine add_const_step code.tail.head (w := q + .ofNat 64 (n + k)) ?_ ?_
    · change s.regs.rdx.toBitVec + v.toBitVec = _
      rw [cursor.output rfl, hv, BitVec.add_assoc, next]
    intro f1
    refine sub_const_step code.tail.tail.head ?_
    intro f2
    exact Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨rfl, fun _ => rfl, count⟩⟩

/-- Below 128 bytes: the first lane, or nothing but the register. -/
theorem short_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy O q R)
    (cursor : Cursor copy s.regs p q B.length 0) (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => (st.pc = (exe).addrOf (singleAt copy) ∧ ∃ n, Lane copy st.data s B O p q R c n) ∨
        (B.length < 16 ∧ st.pc = (exe).addrOf (wordAt copy) ∧ Done copy st.data s B O p q R c 0))
      ⟨s, (exe).addrOf (shortAt copy)⟩ := by
  have code := short_here copy
  have memory : s.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O 0) q R := by
    rw [copied, List.take_zero, List.drop_zero, List.nil_append]; exact hm
  refine label_step code.head ?_
  refine cmp_const_step code.tail.head cursor.remaining rfl ?_
  intro f _ hcf
  rw [Nat.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB] at hcf
  refine jb_step (wordAt copy) code.tail.tail.head (word_label copy) hcf ?_ ?_
  · intro small
    exact Eventually.done _ (.inr ⟨small, rfl, ⟨⟨⟨rfl, rfl⟩, Nat.zero_le _, cursor, memory⟩, hc⟩⟩)
  intro large
  change ¬ B.length < 16 at large
  refine eventually_trans _ _ _ _ (constants_exec _ _ _ (one_here copy) _) ?_
  rintro ⟨a, pc⟩ ⟨rfl, ra, da, ma, -, ka⟩
  dsimp only at ra da ma ka
  refine eventually_trans _ _ _ _ (next_exec copy 0 (by decide)
    (i := shortAt copy + 3 + 5) (first_here copy).left a B O p q R 0 hO hB (by omega)
    (by rw [ma]; exact memory) (by rw [ra]; exact cursor.input)
    (fun h => by rw [ra]; exact cursor.output h)) ?_
  rintro ⟨b, pc⟩ ⟨rfl, hb, keep, loaded, mb⟩
  dsimp only at hb keep loaded mb
  refine movdqa_step (r := .mm0) (a := .mm9) (first_here copy).right.head ?_
  rw [show shortAt copy + 3 + 5 + (nextCode copy 0).length + 1 = shortAt copy + 8 + startLength copy by
    cases copy <;> rfl]
  refine movq_in_step (first_seed_here copy).head ?_
  refine pxor_step (first_seed_here copy).tail.head ?_
  have cursorB : Cursor copy b.regs p q B.length 0 := by
    rw [hb.regs, ra]; exact ⟨cursor.input, cursor.output, cursor.remaining⟩
  have r10 : b.regs.get64 .r10 = c.zeroExtend 64 := by
    rw [hb.regs, ra]; exact hc
  generalize hz : setX (setX _ .mm9 _) .mm0 _ = z
  have h0 : laneCrc (getX z .mm0) = crcBytes c (B.take 16) := by
    have length : (B.take 16).length = 16 := by simp; omega
    rw [← hz, getX_setX_self, getX_setX_ne _ _ (by decide), getX_setX_self, getX_setX_self, loaded,
      r10, BitVec.zeroExtend_eq_setWidth, seed_width, laneAt, Nat.mul_zero, List.drop_zero,
      List.drop_zero, lane_first c _ length]
  have h8 : getX z .mm8 = 0x3171d43000000000#64 ++ 0x3743f7bd00000000#64 := by
    rw [← hz, getX_setX_ne _ _ (by decide), getX_setX_ne _ _ (by decide),
      getX_setX_ne _ _ (by decide), keep _ (by decide)]
    exact ka
  refine eventually_trans _ _ _ _ (skip_exec 16 16 rfl _ (first_skip_here copy) _ p q B.length 0
    cursorB (by omega)) ?_
  rintro ⟨d, pc⟩ ⟨rfl, hd, zd, md, -, cursorD⟩
  dsimp only at hd zd md cursorD
  refine Eventually.done _ (.inl ⟨by cases copy <;> rfl, 16, ⟨⟨hd.trans (Kept.trans ⟨congrArg scratch hb.regs,
    hb.df⟩ ⟨by rw [ra]; rfl, da⟩), by omega, cursorD, ?_⟩, Nat.le_refl _, by rw [zd]; exact h8, by rw [zd]; exact h0⟩⟩)
  dsimp only
  rw [md]
  exact mb

/-! ## The context words -/

/-- The context words are loaded, and short inputs branch off. -/
theorem head_exec (s : MachineData) (C : List UInt8) (r : BitVec 64) (F : Mem 64 → Prop)
    (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = r) (hm : s.dmem =⋆ Eq (C.At r) ⋆ F) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf
          (if (qwordAt C 11).toNat < 128 then shortAt copy else bodyAt copy) ∧
        Kept st.data s ∧ st.data.dmem = s.dmem ∧
        Cursor copy st.data.regs (qwordAt C 10) (qwordAt C 12) (qwordAt C 11).toNat 0 ∧
        st.data.regs.r10.toBitVec = (0xffffffff#32).zeroExtend 64)
      ⟨s, (exe).addrOf 0⟩ := by
  have zero (x : BitVec 64) : x = x + .ofNat 64 0 := (BitVec.add_zero x).symm
  have full (x : BitVec 64) : x = .ofNat 64 (x.toNat - 0) := by simp
  have load (d : Int64) (j : Nat) (h : d.toBitVec = .ofNat 64 (8 * j)) :
      s.regs.get64 .rdi + d.toBitVec = r + .ofNat 64 (8 * j) := by
    change s.regs.rdi.toBitVec + _ = _
    rw [hdi, h]
  have code := head_here copy
  have done := short_label copy
  cases copy with
  | false =>
    refine label_step code.head ?_
    refine SnappyAsm.X64.load_step 10 code.tail.head hm (by omega) (by omega) (load 80 10 rfl) ?_
    refine SnappyAsm.X64.load_step 11 code.tail.tail.head hm (by omega) (by omega) (load 88 11 rfl) ?_
    refine const_step code.tail.tail.tail.head rfl ?_
    refine cmp_const_step code.tail.tail.tail.tail.head (w := qwordAt C 11) rfl rfl ?_
    intro f _ hcf
    refine jb_step _ code.tail.tail.tail.tail.tail.head done hcf ?_ ?_
    · intro h
      change (qwordAt C 11).toNat < 128 at h
      exact Eventually.done _ ⟨by rw [ite_eq_left h], ⟨rfl, rfl⟩, rfl,
        ⟨zero _, nofun, full _⟩, rfl⟩
    · intro h
      change ¬ (qwordAt C 11).toNat < 128 at h
      exact Eventually.done _ ⟨by rw [ite_eq_right h]; rfl, ⟨rfl, rfl⟩, rfl,
        ⟨zero _, nofun, full _⟩, rfl⟩
  | true =>
    refine label_step code.head ?_
    refine SnappyAsm.X64.load_step 10 code.tail.head hm (by omega) (by omega) (load 80 10 rfl) ?_
    refine SnappyAsm.X64.load_step 11 code.tail.tail.head hm (by omega) (by omega) (load 88 11 rfl) ?_
    refine SnappyAsm.X64.load_step 12 code.tail.tail.tail.head hm (by omega) (by omega) (load 96 12 rfl) ?_
    refine const_step code.tail.tail.tail.tail.head rfl ?_
    refine cmp_const_step code.tail.tail.tail.tail.tail.head (w := qwordAt C 11) rfl rfl ?_
    intro f _ hcf
    refine jb_step _ code.tail.tail.tail.tail.tail.tail.head done hcf ?_ ?_
    · intro h
      change (qwordAt C 11).toNat < 128 at h
      exact Eventually.done _ ⟨by rw [ite_eq_left h], ⟨rfl, rfl⟩, rfl,
        ⟨zero _, fun _ => zero _, full _⟩, rfl⟩
    · intro h
      change ¬ (qwordAt C 11).toNat < 128 at h
      exact Eventually.done _ ⟨by rw [ite_eq_right h]; rfl, ⟨rfl, rfl⟩, rfl,
        ⟨zero _, fun _ => zero _, full _⟩, rfl⟩

/-- All but the last lanes. -/
theorem lanes_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy O q R)
    (cursor : Cursor copy s.regs p q B.length 0) (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => (st.pc = (exe).addrOf (singleAt copy) ∧ ∃ n, Lane copy st.data s B O p q R c n) ∨
        (B.length < 16 ∧ st.pc = (exe).addrOf (wordAt copy) ∧ Done copy st.data s B O p q R c 0))
      ⟨s, (exe).addrOf (if B.length < 128 then shortAt copy else bodyAt copy)⟩ := by
  by_cases small : B.length < 128
  · rw [ite_eq_left small]
    exact short_exec s B O p q R c hO hB hm cursor hc
  rw [ite_eq_right small]
  have finish (t : MachineData) (ht : Kept t s) (n : Nat) (some : 16 ≤ n) (hn : n ≤ B.length)
      (inv : Inv copy t B O p q R c n) :
      Eventually (step1 exe)
        (fun st => (st.pc = (exe).addrOf (singleAt copy) ∧ ∃ n, Lane copy st.data s B O p q R c n) ∨
          (B.length < 16 ∧ st.pc = (exe).addrOf (wordAt copy) ∧ Done copy st.data s B O p q R c 0))
        ⟨t, (exe).addrOf (joinAt copy)⟩ := by
    refine eventually_weaken _ _ _ _ ?_ (join_exec t B O p q R c n some hn inv)
    rintro st ⟨hpc, lane⟩
    exact .inl ⟨hpc, n, ⟨⟨lane.kept.trans ht, lane.le, lane.cursor, lane.memory⟩, some, lane.constant, lane.crc⟩⟩
  refine eventually_trans _ _ _ _ (start_exec s B O p q R c hO hB (by omega) hm cursor hc) ?_
  rintro ⟨t, pc⟩ ⟨rfl, ht, inv⟩
  dsimp only at ht inv
  by_cases one : B.length - 128 < 128
  · rw [ite_eq_left one]
    exact finish t ht 128 (by decide) (by omega) inv
  · rw [ite_eq_right one]
    refine eventually_trans _ _ _ _ (loop_exec t B O p q R c hO hB 128 (by omega) inv) ?_
    rintro ⟨u, pc⟩ ⟨rfl, hu, n, some, hn, -, inv⟩
    exact finish u (hu.trans ht) n (by omega) hn inv

end
end SnappyAsm.X64.Frame.CrcFold
