import SnappyAsm.X64.Block.FastChunks
import SnappyAsm.X64.Block.FastParse
import SnappyAsm.X64.Block.Overlap
import SnappyAsm.Spec.Block.Follows

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Reading the run from the input. -/
theorem reads_input (B head data tail : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (start total : Nat) (room : start + total ≤ B.length) (bound : B.length ≤ 2 ^ 64)
    (source : data = (B.drop start).take total) (k : Nat) (small : 16 * k + 16 ≤ total)
    (m : Mem 64) (hm : m =⋆ Eq ((written head data tail (16 * k)).At q) ⋆ (Eq (B.At p) ⋆ R)) :
    Reads m (p + .ofNat 64 start + .ofNat 64 (16 * k)) ((data.drop (16 * k)).take 16) := by
  refine ⟨B, p, start + 16 * k, _, swap hm, by omega, bound, ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [source, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

/-- Reading the run from the output, sixteen or more bytes back: each chunk was written before. -/
theorem reads_output (head tail : List UInt8) (q : BitVec 64) (R : Mem 64 → Prop)
    (offset total : Nat) (valid : 0 < offset ∧ offset ≤ head.length) (wide : 16 ≤ offset)
    (room : total ≤ tail.length) (bound : head.length + tail.length ≤ 2 ^ 64)
    (k : Nat) (small : 16 * k + 16 ≤ total) (m : Mem 64)
    (hm : m =⋆ Eq ((written head (copyPattern head offset total valid) tail (16 * k)).At q) ⋆ R) :
    Reads m (q + .ofNat 64 (head.length - offset) + .ofNat 64 (16 * k))
      (((copyPattern head offset total valid).drop (16 * k)).take 16) := by
  have sized : (copyPattern head offset total valid).length = total := List.length_ofFn
  have length := written_length head (copyPattern head offset total valid) tail (16 * k)
    (by omega) (by omega)
  refine ⟨_, q, head.length - offset + 16 * k, _, hm, by omega, by omega, ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · have done : head ++ (copyPattern head offset total valid).take (16 * k) =
        copyBack (16 * k) head offset valid := by
      rw [copyPattern_take head offset total (16 * k) valid (by omega), ← copyBack_pattern]
    rw [written, done, prefix_slice _ _ _ _ (by rw [copyBack_length]; omega)]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, copyBack_length, sized]; omega
    · intro i hi hj
      have ilt : i < 16 := by simp only [List.length_take] at hi; omega
      simp only [List.getElem_take, List.getElem_drop]
      rw [copyBack_suffix (16 * k) head offset _ valid (by omega) (by omega)]
      simp only [copyPattern, List.getElem_ofFn]
      have index : head.length - offset + 16 * k + i - (head.length - offset) = 16 * k + i := by
        omega
      simp only [index]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- One whole tag was taken; the bytes behind its output, inside the declared length, are free. -/
def Taken (B head tail : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (declared offset : Nat) (st : MachineState) : Prop :=
  ∃ next rest consumed, st.pc = (exe).addrOf 417 ∧
    advanceTag (B.drop offset) declared head = some (next, consumed) ∧
    Follows head tail next rest declared ∧
    (st.data.dmem =⋆ Eq (B.At p) ⋆ (Eq ((next ++ rest).At q) ⋆ R)) ∧
    BodyRegisters st.data p q B.length next.length declared (offset + consumed)

/-- One tag taken by the fast path, or nothing written and the tag left to the slow one. -/
def FastPost (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (declared offset : Nat) (st : MachineState) : Prop :=
  bodySaved st.data = bodySaved s ∧
  ((st.pc = (exe).addrOf 49 ∧ st.data.dmem = s.dmem ∧
      BodyRegisters st.data p q B.length head.length declared offset) ∨
    Taken B head tail p q R declared offset st)

/-- The run is written; the cursors move by the tag's own length. -/
theorem advance_exec (s : MachineData) (B head data tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset consumed length done : Nat)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 B.length) (base : s.regs.r9.toBitVec = q)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r10.toBitVec = .ofNat 64 (declared - head.length))
    (count : s.regs.r11.toBitVec = .ofNat 64 length)
    (cursor : s.regs.r13.toBitVec = p + .ofNat 64 (offset + consumed))
    (short : length ≤ done) (sized : done ≤ data.length)
    (within : head.length + done ≤ declared) (room : declared - head.length ≤ tail.length)
    (advance : advanceTag (B.drop offset) declared head = some (head ++ data.take length, consumed))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((written head data tail done).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      bodySaved st.data = bodySaved s ∧ Taken B head tail p q R declared offset st)
      ⟨s, (exe).addrOf 463⟩ := by
  have total : (head ++ data.take length).length = head.length + length := by
    simp only [List.length_append, List.length_take]; omega
  refine label_step rfl ?_
  refine move_step rfl rfl ?_
  refine add_step rfl rfl ?_
  intro f1
  refine sub_step rfl rfl ?_
  intro f2
  refine jump_step 417 rfl rfl ?_
  refine Eventually.done _ ⟨rfl, _, _, consumed, rfl, advance,
    Follows.run head tail data declared length done short sized within room, ?_, ?_⟩
  · rw [written, run_split head data tail length done short] at hm
    exact hm
  · refine ⟨cursor, finish, ?_, base, ?_⟩
    · change s.regs.r8.toBitVec + s.regs.r11.toBitVec = _
      rw [output, count, total, BitVec.add_assoc, ← BitVec.ofNat_add]
    · change s.regs.r10.toBitVec - s.regs.r11.toBitVec = _
      rw [remaining, count, total]
      apply BitVec.sub_eq_iff_eq_add.mpr
      rw [← BitVec.ofNat_add]
      congr 1
      omega

omit [WellFormedLayout program] in
private theorem copy_code (first : Nat) (which : first = 0 ∨ first = 2) (j : Nat) (small : j < 2) :
    program[453 + 3 * first + 2 * j]? = some (vectorLoad .r15 (.ofNat (16 * (first + j)))) ∧
    program[453 + 3 * first + 2 * j + 1]? = some (vectorStore .r8 (.ofNat (16 * (first + j)))) := by
  have : j = 0 ∨ j = 1 := by omega
  rcases which with rfl | rfl <;> rcases this with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- From the source and the next tag's address to the end of the tag: 32 or 64 bytes. -/
theorem run_exec (s : MachineData) (B head data tail : List UInt8) (p q src : BitVec 64)
    (R : Mem 64 → Prop) (declared offset consumed length : Nat)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 B.length) (base : s.regs.r9.toBitVec = q)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r10.toBitVec = .ofNat 64 (declared - head.length))
    (count : s.regs.r11.toBitVec = .ofNat 64 length)
    (cursor : s.regs.r13.toBitVec = p + .ofNat 64 (offset + consumed))
    (source : s.regs.r15.toBitVec = src)
    (small : length ≤ 64) (sized : data.length = 64)
    (within : head.length + 80 ≤ declared) (room : declared - head.length ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64) (declaredBound : declared < 2 ^ 32)
    (advance : advanceTag (B.drop offset) declared head = some (head ++ data.take length, consumed))
    (reads : ∀ k, 16 * k + 16 ≤ 64 → ∀ m,
      (m =⋆ Eq ((written head data tail (16 * k)).At q) ⋆ (Eq (B.At p) ⋆ R)) →
      Reads m (src + .ofNat 64 (16 * k)) ((data.drop (16 * k)).take 16))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      bodySaved st.data = bodySaved s ∧ Taken B head tail p q R declared offset st)
      ⟨s, (exe).addrOf 453⟩ := by
  have start : written head data tail (16 * 0) = head ++ tail := by simp [written]
  refine eventually_trans _ _ _ _ (chunks_exec 2 453 0 .r15 s head data tail q (Eq (B.At p) ⋆ R)
    (copy_code 0 (.inl rfl)) (by omega) (by omega) bound output
    (fun k _ high m hm => by
      change Reads m (s.regs.r15.toBitVec + _) _
      rw [source]; exact reads k (by omega) m hm)
    (by rw [start]; exact swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨saved, regs, rfl, memory⟩
  dsimp only at regs memory saved ⊢
  have keep : bodySaved t = bodySaved s := by
    have h := congrArg bodySaved saved
    exact h
  refine cmp_const_step (w := .ofNat 64 length) rfl (by rw [regs]; exact count) rfl ?_
  intro f _ hc
  refine jb_step 463 rfl rfl hc ?_ ?_
  · intro less
    change (BitVec.ofNat 64 length).toNat < 33 at less
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at less
    refine eventually_weaken _ _ _ _ (fun st post => ⟨post.1.trans keep, post.2⟩)
      (advance_exec (stateOf t t.regs f t.dmem) B head data tail p q R
        declared offset consumed length 32 (by rw [regs]; exact finish) (by rw [regs]; exact base)
        (by rw [regs]; exact output) (by rw [regs]; exact remaining) (by rw [regs]; exact count)
        (by rw [regs]; exact cursor) (by omega) (by omega) (by omega) room advance
        (swap memory))
  · intro _
    refine eventually_trans _ _ _ _ (chunks_exec 2 459 2 .r15 (stateOf t t.regs f t.dmem)
      head data tail q (Eq (B.At p) ⋆ R)
      (copy_code 2 (.inr rfl)) (by omega) (by omega) bound (by rw [regs]; exact output)
      (fun k _ high m hm => by
        change Reads m (t.regs.r15.toBitVec + _) _
        rw [regs, source]; exact reads k (by omega) m hm) memory) ?_
    rintro ⟨u, pc⟩ ⟨saved', regs', rfl, memory'⟩
    dsimp only at regs' memory' saved' ⊢
    have keep' : bodySaved u = bodySaved t := by
      have h := congrArg bodySaved saved'
      exact h
    have same : u.regs = s.regs := regs'.trans regs
    exact eventually_weaken _ _ _ _ (fun st post => ⟨post.1.trans (keep'.trans keep), post.2⟩)
      (advance_exec u B head data tail p q R
        declared offset consumed length 64 (by rw [same]; exact finish) (by rw [same]; exact base)
        (by rw [same]; exact output) (by rw [same]; exact remaining) (by rw [same]; exact count)
        (by rw [same]; exact cursor) (by omega) (by omega) (by omega) room advance
        (swap memory'))

/-- The state just before the bytes are copied, for a tag this path takes. -/
theorem copy_run (t : MachineData) (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (room : offset + 80 ≤ B.length)
    (inBound : B.length < 2 ^ 64) (left : 80 ≤ declared - head.length)
    (outRoom : declared - head.length ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64) (declaredBound : declared < 2 ^ 32)
    (word : Nat) (wordName : littleEndian ((B.drop (offset + 1)).take 4) = word)
    (saved : bodySaved t = bodySaved s)
    (regs : BodyRegisters t p q B.length head.length declared offset)
    (count : t.regs.r11.toBitVec = .ofNat 64 (tagFields B[offset].toNat).length)
    (reach : 16 ≤ fastOffset B[offset].toNat word ∧ fastOffset B[offset].toNat word ≤ head.length)
    (source : t.regs.r15.toBitVec = if B[offset].toNat % 4 = 0 then p + .ofNat 64 (offset + 1)
      else q + .ofNat 64 (head.length - fastOffset B[offset].toNat word))
    (cursor : t.regs.r13.toBitVec = if B[offset].toNat % 4 = 0
      then p + .ofNat 64 (offset + (B[offset].toNat / 4 + 2))
      else p + .ofNat 64 (offset + (B[offset].toNat % 4 + 1)))
    (hm : t.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      bodySaved st.data = bodySaved s ∧ Taken B head tail p q R declared offset st)
      ⟨t, (exe).addrOf 453⟩ := by
  have small := B[offset].toNat_lt
  have split : B.drop offset = B[offset] :: B.drop (offset + 1) := List.drop_eq_getElem_cons _
  have most := tagFields_length B[offset].toNat small
  obtain ⟨wide, valid⟩ := reach
  refine eventually_weaken _ (fun st =>
    bodySaved st.data = bodySaved t ∧ Taken B head tail p q R declared offset st) _ _
    (fun st post => ⟨post.1.trans saved, post.2⟩) ?_
  by_cases literal : B[offset].toNat % 4 = 0
  · by_cases short : B[offset].toNat / 4 < 60
    · have facts := tagFields_literal B[offset] (B.drop (offset + 1)) word literal short
      have advance := advance_literal (B.drop offset) head declared
        (tagFields B[offset].toNat).length 1 (by rw [split]; exact facts.1) (by omega)
        (by simp only [List.length_drop]; omega)
      rw [List.drop_drop] at advance
      have run : ((B.drop (offset + 1)).take 64).take (tagFields B[offset].toNat).length =
          (B.drop (offset + 1)).take (tagFields B[offset].toNat).length := by
        rw [List.take_take, Nat.min_eq_left most]
      refine run_exec t B head ((B.drop (offset + 1)).take 64) tail p q
        (p + .ofNat 64 (offset + 1)) R declared offset (1 + (tagFields B[offset].toNat).length)
        (tagFields B[offset].toNat).length regs.finish regs.base regs.output regs.remaining
        count ?_ ?_ most (slice_length B _ 64 (by omega)) (by omega) outRoom bound
        declaredBound (by rw [run]; exact advance)
        (fun k small m hm => reads_input B head _ tail p q R (offset + 1) 64 (by omega) (by omega)
          rfl k small m hm) hm
      · rw [cursor, ite_eq_left literal, facts.2.2]
        congr 2; omega
      · rw [source, ite_eq_left literal]
    · have none := other_tag B[offset].toNat word (fun h => short h.2) (by omega)
      omega
  · by_cases copy : B[offset].toNat % 4 = 1 ∨ B[offset].toNat % 4 = 2
    · have parsed := tagFields_copy B[offset] (B.drop (offset + 1))
        (by simp only [List.length_drop]; omega) copy
      rw [wordName] at parsed
      have valid' : 0 < fastOffset B[offset].toNat word ∧
          fastOffset B[offset].toNat word ≤ head.length := ⟨by omega, valid⟩
      have advance := advance_copy (B.drop offset) head declared
        (tagFields B[offset].toNat).length (fastOffset B[offset].toNat word) _
        (by rw [split]; exact parsed) (by omega) valid'
      refine run_exec t B head (copyPattern head (fastOffset B[offset].toNat word) 64 valid') tail
        p q (q + .ofNat 64 (head.length - fastOffset B[offset].toNat word)) R declared offset
        (1 + B[offset].toNat % 4)
        (tagFields B[offset].toNat).length regs.finish regs.base regs.output regs.remaining
        count ?_ ?_ most List.length_ofFn (by omega) outRoom bound
        declaredBound ?_
        (fun k small m hm => reads_output head tail q _ _ 64 valid' wide (by omega) bound k small
          m hm) hm
      · rw [cursor, ite_eq_right literal, Nat.add_comm 1]
      · rw [source, ite_eq_right literal]
      · rw [copyPattern_take head _ 64 _ valid' most, ← copyBack_pattern]
        exact advance
    · have none := other_tag B[offset].toNat word (fun h => literal h.1) copy
      omega

/-- The two conditional moves: a literal reads from the input, a copy from the output. -/
theorem select_exec (s : MachineData) (kind : Nat) (small : kind < 4)
    (which : s.regs.rbx.toBitVec = .ofNat 64 kind) :
    Eventually (step1 exe) (fun st =>
      st.pc = (exe).addrOf 453 ∧ fastSaved st.data = fastSaved s ∧
      st.data.regs.r11.toBitVec = s.regs.r11.toBitVec ∧
      st.data.regs.r15.toBitVec =
        (if kind = 0 then s.regs.r14.toBitVec else s.regs.r15.toBitVec) ∧
      st.data.regs.r13.toBitVec =
        (if kind = 0 then s.regs.r12.toBitVec else s.regs.r13.toBitVec)) ⟨s, (exe).addrOf 450⟩ := by
  have kindIs : BitVec.ofNat 64 kind = Int64.toBitVec 0 ↔ kind = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  refine cmp_const_step rfl which rfl ?_
  intro f hz _
  have zero : f.zf = decide (kind = 0) := by rw [hz]; exact decide_eq_decide.mpr kindIs
  refine cmovz_step rfl zero ?_
  refine cmovz_step rfl zero ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fast_copy (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (room : offset + 80 ≤ B.length)
    (inBound : B.length < 2 ^ 64) (left : 80 ≤ declared - head.length)
    (outRoom : declared - head.length ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64) (declaredBound : declared < 2 ^ 32)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (fields : FastFields s p offset B[offset].toNat (littleEndian ((B.drop (offset + 1)).take 4)))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st => FastPost s B head tail p q R declared offset st ∨
      16 > fastOffset B[offset].toNat (littleEndian ((B.drop (offset + 1)).take 4)) ∧
        ∃ f, st = ⟨{s with status := f}, (exe).addrOf 468⟩)
      ⟨s, (exe).addrOf 442⟩ := by
  have small := B[offset].toNat_lt
  have split : B.drop offset = B[offset] :: B.drop (offset + 1) := List.drop_eq_getElem_cons _
  have wordBound := littleEndian_bound ((B.drop (offset + 1)).take 4)
  rw [slice_length B _ 4 (by omega)] at wordBound
  have most := tagFields_length B[offset].toNat small
  generalize wordName : littleEndian ((B.drop (offset + 1)).take 4) = word at *
  have distanceBound : fastOffset B[offset].toNat word < 2 ^ 64 := by
    have low := Nat.mod_le word ((tagFields B[offset].toNat).mask + 1)
    have base : (tagFields B[offset].toNat).base ≤ 2048 := by
      unfold tagFields; repeat' split
      all_goals simp only []
      all_goals omega
    unfold fastOffset; omega
  have produced : s.regs.r8.toBitVec - s.regs.r9.toBitVec = .ofNat 64 head.length := by
    rw [regs.output, regs.base, BitVec.add_comm, BitVec.add_sub_cancel]
  refine cmp_const_step rfl fields.distance rfl ?_
  intro f1 _ hc
  refine jb_step 468 rfl rfl hc ?_ ?_
  · intro near
    change (BitVec.ofNat 64 (fastOffset B[offset].toNat word)).toNat < 16 at near
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt distanceBound] at near
    exact Eventually.done _ (.inr ⟨near, f1, rfl⟩)
  intro far
  have wide : 16 ≤ fastOffset B[offset].toNat word := by
    change ¬ (BitVec.ofNat 64 (fastOffset B[offset].toNat word)).toNat < 16 at far
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt distanceBound] at far
    omega
  refine move_step rfl rfl ?_
  refine sub_step rfl produced ?_
  intro f2
  refine cmp_step rfl rfl fields.distance ?_
  intro f3 _ hc
  refine jb_step 49 rfl rfl hc ?_ ?_
  · intro _
    exact Eventually.done _ (.inl ⟨rfl, .inl ⟨rfl, rfl, regs.cursor, regs.finish, regs.output,
      regs.base, regs.remaining⟩⟩)
  intro reach
  have valid : fastOffset B[offset].toNat word ≤ head.length := by
    change ¬ (BitVec.ofNat 64 head.length).toNat <
      (BitVec.ofNat 64 (fastOffset B[offset].toNat word)).toNat at reach
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt distanceBound,
      Nat.mod_eq_of_lt (by omega)] at reach
    omega
  refine move_step rfl rfl ?_
  refine sub_step rfl (show s.regs.r8.toBitVec - s.regs.rcx.toBitVec =
    q + .ofNat 64 (head.length - fastOffset B[offset].toNat word) by
      rw [regs.output, fields.distance, address_sub q _ _ valid]) ?_
  intro f4
  refine eventually_trans _ _ _ _ (select_exec _ (B[offset].toNat % 4) (by omega) fields.kind) ?_
  rintro ⟨t, pc⟩ ⟨rfl, saved, count, source, cursor⟩
  refine eventually_weaken _ _ _ _
    (fun st post => .inl ⟨post.1, .inr post.2⟩)
    (copy_run t s B head tail p q R declared offset room inBound left outRoom bound declaredBound
      word wordName (bodySaved_of_fast saved) (regs.after_fast saved) (count.trans fields.length)
      ⟨wide, valid⟩ ?_ ?_ ?_)
  · rw [source]; congr 1; exact fields.payload
  · rw [cursor]; congr 1
    · exact fields.afterLiteral
    · exact fields.afterCopy
  · have memory := congrArg MachineData.dmem saved
    change t.dmem = s.dmem at memory
    rw [memory]; exact hm

end
end SnappyAsm.X64.Block
