import SnappyAsm.X64.Frame.CrcFold.CopyTail
import SnappyAsm.X64.Frame.CrcFold.Join

/-! # The folding part of both programs

It ends with the register in R10, the bytes still to add at RSI with their number, below 128, in
R11, and, when copying, the whole output written. -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

/-! ## Where the pieces are -/

def bodyAt (copy : Bool) : Nat := if copy then 7 else 6
def seedAt (copy : Bool) : Nat := if copy then 36 else 27
def loopAt (copy : Bool) : Nat := if copy then 43 else 33
def joinAt (copy : Bool) : Nat := if copy then 105 else 86
def doneAt (copy : Bool) : Nat := if copy then 175 else 156
def startLength (copy : Bool) : Nat := if copy then 3 else 2

theorem Here.of_eq {P : Program} {i : Nat} {code : Program}
    (h : (P.drop i).take code.length = code) : Here P i code := by
  intro j hj
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt (l := P.drop i) hj, h]

section
variable (copy : Bool)
local notation "P" => foldProgram copy

theorem head_here : Here P 0 (head copy) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem constants_here : Here P (bodyAt copy) (constants 0x6577b24500000000 0x7417153f00000000) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem start_here : ∀ j < 8, Here P (bodyAt copy + 5 + startLength copy * j) (startLane copy j) := by
  have h : ∀ j : Fin 8, ((foldProgram copy).drop (bodyAt copy + 5 + startLength copy * j)).take
      (startLane copy j).length = startLane copy j := by cases copy <;> decide +kernel
  exact fun j hj => Here.of_eq (h ⟨j, hj⟩)
theorem seed_here : Here P (seedAt copy)
    ([sse (.movToAvx .W64 (.xmm .mm9) (.reg .r10)), sse (.pxor (xmm .mm0) (xmm .mm9))] ++
      advance copy ++ [ins (.jcc .c ".Lsnappy_fold_join"), .label ".Lsnappy_fold"]) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem enter_here : Here P (seedAt copy + 2 + advanceLength copy)
    [ins (.jcc .c ".Lsnappy_fold_join"), .label ".Lsnappy_fold"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem loop_here : Here P (loopAt copy) [.label ".Lsnappy_fold"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem step_here : ∀ j < 8, Here P (loopAt copy + 1 + stepLength copy * j) (stepLane copy j) := by
  have h : ∀ j : Fin 8, ((foldProgram copy).drop (loopAt copy + 1 + stepLength copy * j)).take
      (stepLane copy j).length = stepLane copy j := by cases copy <;> decide +kernel
  exact fun j hj => Here.of_eq (h ⟨j, hj⟩)
theorem again_here : Here P (loopAt copy + 1 + stepLength copy * 8) (advance copy) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem leave_here : Here P (loopAt copy + 1 + stepLength copy * 8 + advanceLength copy)
    [ins (.jcc .nc ".Lsnappy_fold"), .label ".Lsnappy_fold_join"] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem close_here : Here P (joinAt copy)
    (.label ".Lsnappy_fold_join" :: constants 0x3743f7bd00000000 0x3171d43000000000) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem join_here : ∀ j < 7, Here P (joinAt copy + 6 + 5 * j) (joinLane (j + 1)) := by
  have h : ∀ j : Fin 7, ((foldProgram copy).drop (joinAt copy + 6 + 5 * j)).take
      (joinLane (j + 1)).length = joinLane (j + 1) := by cases copy <;> decide +kernel
  exact fun j hj => Here.of_eq (h ⟨j, hj⟩)
theorem reduce_here : Here P (joinAt copy + 6 + 5 * 7)
    (reduceCode ++ [.label ".Lsnappy_fold_done"]) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)

theorem fold_label : (P).findIdx? (·.isLabel ".Lsnappy_fold") = some (loopAt copy) := by
  cases copy <;> decide +kernel
theorem join_label : (P).findIdx? (·.isLabel ".Lsnappy_fold_join") = some (joinAt copy) := by
  cases copy <;> decide +kernel
theorem done_label : (P).findIdx? (·.isLabel ".Lsnappy_fold_done") = some (doneAt copy) := by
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
theorem done_at (copy : Bool) : joinAt copy + 6 + 5 * 7 + 29 = doneAt copy := by cases copy <;> rfl
theorem seed_at (copy : Bool) : bodyAt copy + 5 + startLength copy * 8 = seedAt copy := by
  cases copy <;> rfl
theorem loop_at (copy : Bool) : seedAt copy + 2 + advanceLength copy + 1 = loopAt copy := by
  cases copy <;> rfl

section
variable {copy : Bool} [WellFormedLayout (foldProgram copy)]
local notation "exe" => Kraken.Program.toExecutable (foldProgram copy)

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
        ∃ n', n' ≤ B.length ∧ B.length - n' < 128 ∧ Inv copy st.data B O p q R c n')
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
      rintro st ⟨hpc, hk, h⟩
      exact ⟨hpc, hk.trans kept, h⟩
    · intro small
      exact Eventually.done _ ⟨by rw [← again_at], kept, n + 128, room, small, next u.status⟩

/-- From the lanes to the register in R10. -/
theorem finish_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (n : Nat) (inv : Inv copy s B O p q R c n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (doneAt copy + 1) ∧ Kept st.data s ∧
        Cursor copy st.data.regs p q B.length n ∧
        (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O n) q R) ∧
        st.data.regs.r10.toBitVec = (crcBytes c (B.take n)).zeroExtend 64)
      ⟨s, (exe).addrOf (joinAt copy)⟩ := by
  refine label_step (close_here copy).head ?_
  refine eventually_trans _ _ _ _ (constants_exec _ _ _ (close_here copy).tail s) ?_
  rintro ⟨a, pc⟩ ⟨rfl, ra, da, ma, oa, ka⟩
  dsimp only at ra da ma oa ka
  refine eventually_trans _ _ _ _ (joins_exec _ (join_here copy) a ka 7 (Nat.le_refl 7)) ?_
  rintro ⟨b, pc⟩ ⟨rfl, hb, mb, -, -, value⟩
  dsimp only at hb mb value
  have code := reduce_here copy
  refine eventually_trans _ _ _ _ (reduce_exec _ code.left b) ?_
  rintro ⟨d, pc⟩ ⟨rfl, hd, md, sid, dxd, nd, r10⟩
  dsimp only at hd md sid dxd nd r10
  refine label_step code.right.head ?_
  have crc : lanesCrc (laneValues a.zmms) 8 = crcBytes c (B.take n) := by
    rw [← inv.crc]
    refine lanesCrc_congr ?_
    intro l hl
    exact oa _ (laneReg_ne l hl).1 (laneReg_ne l hl).2
  have ea : Kept a s := ⟨by rw [ra]; rfl, da⟩
  refine Eventually.done _ ⟨by rw [← done_at], hd.trans (hb.kept.trans ea), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · change d.regs.rsi.toBitVec = _
    rw [sid, hb.regs, ra]
    exact inv.cursor.input
  · intro h
    change d.regs.rdx.toBitVec = _
    rw [dxd, hb.regs, ra]
    exact inv.cursor.output h
  · change d.regs.r11.toBitVec = _
    rw [nd, hb.regs, ra]
    exact inv.cursor.remaining
  · dsimp only
    rw [md, mb, ma]
    exact inv.memory
  · change d.regs.r10.toBitVec = _
    rw [r10, value, crc]

/-! ## The context words, and the whole part -/

/-- The context words are loaded; short inputs go straight to the end. -/
theorem head_exec (s : MachineData) (C : List UInt8) (r : BitVec 64) (F : Mem 64 → Prop)
    (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = r) (hm : s.dmem =⋆ Eq (C.At r) ⋆ F) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf
          (if (qwordAt C 11).toNat < 128 then doneAt copy else bodyAt copy) ∧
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
  have done := done_label copy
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

/-- The folding part leaves `n` bytes added to the register, fewer than 128 to go, and the output
as far as it has been copied. -/
theorem fold_part_exec (s : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ Output copy O q R)
    (cursor : Cursor copy s.regs p q B.length 0) (hc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (doneAt copy + 1) ∧ Kept st.data s ∧
        ∃ n, n ≤ B.length ∧ B.length - n < 128 ∧ Cursor copy st.data.regs p q B.length n ∧
          (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy (copied B O n) q R) ∧
          st.data.regs.r10.toBitVec = (crcBytes c (B.take n)).zeroExtend 64)
      ⟨s, (exe).addrOf (if B.length < 128 then doneAt copy else bodyAt copy)⟩ := by
  by_cases small : B.length < 128
  · rw [ite_eq_left small]
    have code : (foldProgram copy)[doneAt copy]? = some (.label ".Lsnappy_fold_done") := by
      have h := (reduce_here copy).right.head
      rwa [show reduceCode.length = 29 from rfl, done_at] at h
    refine label_step code ?_
    refine Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, 0, Nat.zero_le _, small, cursor, ?_, hc⟩
    rw [copied, List.take_zero, List.drop_zero, List.nil_append]
    exact hm
  · rw [ite_eq_right small]
    refine eventually_trans _ _ _ _ (start_exec s B O p q R c hO hB (by omega) hm cursor hc) ?_
    rintro ⟨t, pc⟩ ⟨rfl, ht, inv⟩
    dsimp only at ht inv
    by_cases one : B.length - 128 < 128
    · rw [ite_eq_left one]
      refine eventually_weaken _ _ _ _ ?_ (finish_exec t B O p q R c 128 inv)
      rintro st ⟨hpc, hk, h⟩
      exact ⟨hpc, hk.trans ht, 128, by omega, one, h⟩
    · rw [ite_eq_right one]
      refine eventually_trans _ _ _ _ (loop_exec t B O p q R c hO hB 128 (by omega) inv) ?_
      rintro ⟨u, pc⟩ ⟨rfl, hu, n, hn, left, inv⟩
      refine eventually_weaken _ _ _ _ ?_ (finish_exec u B O p q R c n inv)
      rintro st ⟨hpc, hk, h⟩
      exact ⟨hpc, hk.trans (hu.trans ht), n, hn, left, h⟩

end
end SnappyAsm.X64.Frame.CrcFold
