import SnappyAsm.X64.Block.FastCopy

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A literal whose length is the one byte after the tag. -/
theorem readTag_long (byte count : UInt8) (rest : List UInt8) (long : byte.toNat = 240) :
    readTag (byte :: count :: rest) = some ⟨true, count.toNat + 1, 0, 2⟩ := by
  simp [readTag, long, littleEndian]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

omit [WellFormedLayout program] in
private theorem long_code (first : Nat) (which : first = 0 ∨ first = 8) (j : Nat) (small : j < 8) :
    program[496 + first / 8 * 18 + 2 * j]? =
      some (vectorLoad .rsi (.ofNat (16 * (first + j)))) ∧
    program[496 + first / 8 * 18 + 2 * j + 1]? =
      some (vectorStore .r8 (.ofNat (16 * (first + j)))) := by
  have checked : ∀ i : Fin 8,
      (program[496 + 0 / 8 * 18 + 2 * i.val]? =
          some (vectorLoad .rsi (.ofNat (16 * (0 + i.val)))) ∧
        program[496 + 0 / 8 * 18 + 2 * i.val + 1]? =
          some (vectorStore .r8 (.ofNat (16 * (0 + i.val))))) ∧
      program[496 + 8 / 8 * 18 + 2 * i.val]? =
          some (vectorLoad .rsi (.ofNat (16 * (8 + i.val)))) ∧
        program[496 + 8 / 8 * 18 + 2 * i.val + 1]? =
          some (vectorStore .r8 (.ofNat (16 * (8 + i.val)))) := by decide
  rcases which with rfl | rfl
  · exact (checked ⟨j, small⟩).1
  · exact (checked ⟨j, small⟩).2

theorem long_finish (s : MachineData) (B head data tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset length done : Nat)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 B.length) (base : s.regs.r9.toBitVec = q)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r10.toBitVec = .ofNat 64 (declared - head.length))
    (count : s.regs.r11.toBitVec = .ofNat 64 length)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 (offset + 2))
    (short : length ≤ done) (sized : done ≤ data.length)
    (within : head.length + done ≤ declared) (room : declared - head.length ≤ tail.length)
    (advance : advanceTag (B.drop offset) declared head =
      some (head ++ data.take length, 2 + length))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((written head data tail done).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      bodySaved st.data = bodySaved s ∧ Taken B head tail p q R declared offset st)
      ⟨s, (exe).addrOf 530⟩ := by
  have total : (head ++ data.take length).length = head.length + length := by
    simp only [List.length_append, List.length_take]; omega
  refine label_step rfl ?_
  refine add_step rfl rfl ?_
  intro f1
  refine add_step rfl rfl ?_
  intro f2
  refine sub_step rfl rfl ?_
  intro f3
  refine jump_step 417 rfl rfl ?_
  refine Eventually.done _ ⟨rfl, _, _, 2 + length, rfl, advance,
    Follows.run head tail data declared length done short sized within room, ?_, ?_⟩
  · rw [written, run_split head data tail length done short] at hm
    exact hm
  · refine ⟨?_, finish, ?_, base, ?_⟩
    · change s.regs.rsi.toBitVec + s.regs.r11.toBitVec = _
      rw [cursor, count, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    · change s.regs.r8.toBitVec + s.regs.r11.toBitVec = _
      rw [output, count, total, BitVec.add_assoc, ← BitVec.ofNat_add]
    · change s.regs.r10.toBitVec - s.regs.r11.toBitVec = _
      rw [remaining, count, total]
      apply BitVec.sub_eq_iff_eq_add.mpr
      rw [← BitVec.ofNat_add]
      congr 1
      omega

/-- After the length is read: 128 bytes, and 128 more when the literal is longer. -/
theorem long_copy (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset length : Nat) (room : offset + 288 ≤ B.length)
    (inBound : B.length < 2 ^ 64) (left : 288 ≤ declared - head.length)
    (outRoom : declared - head.length ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (small : length ≤ 256)
    (finish : s.regs.rdx.toBitVec = p + .ofNat 64 B.length) (base : s.regs.r9.toBitVec = q)
    (output : s.regs.r8.toBitVec = q + .ofNat 64 head.length)
    (remaining : s.regs.r10.toBitVec = .ofNat 64 (declared - head.length))
    (count : s.regs.r11.toBitVec = .ofNat 64 length)
    (cursor : s.regs.rsi.toBitVec = p + .ofNat 64 (offset + 2))
    (parsed : readTag (B.drop offset) = some ⟨true, length, 0, 2⟩)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (fun st =>
      bodySaved st.data = bodySaved s ∧ Taken B head tail p q R declared offset st)
      ⟨s, (exe).addrOf 496⟩ := by
  let data := (B.drop (offset + 2)).take 256
  have sized : data.length = 256 := slice_length B _ 256 (by omega)
  have advance := advance_literal (B.drop offset) head declared length 2 parsed (by omega)
    (by simp only [List.length_drop]; omega)
  rw [List.drop_drop, show (B.drop (offset + 2)).take length = data.take length by
    simp only [data]; rw [List.take_take, Nat.min_eq_left small]] at advance
  have reads (k : Nat) (fits : 16 * k + 16 ≤ 256) (m : Mem 64)
      (hm : m =⋆ Eq ((written head data tail (16 * k)).At q) ⋆ (Eq (B.At p) ⋆ R)) :=
    reads_input B head data tail p q R (offset + 2) 256 (by omega) (by omega) rfl k fits m hm
  have start : written head data tail (16 * 0) = head ++ tail := by simp [written]
  refine eventually_trans _ _ _ _ (chunks_exec 8 496 0 .rsi s head data tail q (Eq (B.At p) ⋆ R)
    (long_code 0 (.inl rfl)) (by omega) (by omega) bound output
    (fun k _ high m hm => by
      change Reads m (s.regs.rsi.toBitVec + _) _
      rw [cursor]; exact reads k (by omega) m hm)
    (by rw [start]; exact swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨saved, regs, rfl, memory⟩
  dsimp only at regs memory saved ⊢
  have keep : bodySaved t = bodySaved s := by
    have h := congrArg bodySaved saved
    exact h
  refine cmp_const_step (w := .ofNat 64 length) rfl (by rw [regs]; exact count) rfl ?_
  intro f _ hc
  refine jb_step 530 rfl rfl hc ?_ ?_
  · intro less
    change (BitVec.ofNat 64 length).toNat < 129 at less
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at less
    exact eventually_weaken _ _ _ _ (fun st post => ⟨post.1.trans keep, post.2⟩)
      (long_finish (stateOf t t.regs f t.dmem) B head data tail p q R
        declared offset length 128 (by rw [regs]; exact finish) (by rw [regs]; exact base)
        (by rw [regs]; exact output) (by rw [regs]; exact remaining) (by rw [regs]; exact count)
        (by rw [regs]; exact cursor) (by omega) (by omega) (by omega) outRoom advance
        (swap memory))
  · intro _
    refine eventually_trans _ _ _ _ (chunks_exec 8 514 8 .rsi (stateOf t t.regs f t.dmem)
      head data tail q (Eq (B.At p) ⋆ R)
      (long_code 8 (.inr rfl)) (by omega) (by omega) bound (by rw [regs]; exact output)
      (fun k _ high m hm => by
        change Reads m (t.regs.rsi.toBitVec + _) _
        rw [regs, cursor]; exact reads k (by omega) m hm) memory) ?_
    rintro ⟨u, pc⟩ ⟨saved', regs', rfl, memory'⟩
    dsimp only at regs' memory' saved' ⊢
    have keep' : bodySaved u = bodySaved t := by
      have h := congrArg bodySaved saved'
      exact h
    have same : u.regs = s.regs := regs'.trans regs
    exact eventually_weaken _ _ _ _ (fun st post => ⟨post.1.trans (keep'.trans keep), post.2⟩)
      (long_finish u B head data tail p q R
        declared offset length 256 (by rw [same]; exact finish) (by rw [same]; exact base)
        (by rw [same]; exact output) (by rw [same]; exact remaining) (by rw [same]; exact count)
        (by rw [same]; exact cursor) (by omega) (by omega) (by omega) outRoom advance
        (swap memory'))

theorem fast_long (s : MachineData) (B head tail : List UInt8) (p q : BitVec 64)
    (R : Mem 64 → Prop) (declared offset : Nat) (room : offset + 80 ≤ B.length)
    (inBound : B.length < 2 ^ 64) (outRoom : declared - head.length ≤ tail.length)
    (bound : head.length + tail.length ≤ 2 ^ 64)
    (regs : BodyRegisters s p q B.length head.length declared offset)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq ((head ++ tail).At q) ⋆ R)) :
    Eventually (step1 exe) (FastPost s B head tail p q R declared offset)
      ⟨s, (exe).addrOf 483⟩ := by
  have small := B[offset].toNat_lt
  have countSmall := B[offset + 1].toNat_lt
  have split : B.drop offset = B[offset] :: B[offset + 1] :: B.drop (offset + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  have slow (g : Reg64s) (f : StatusFlags) (keep : bodySaved {s with regs := g} = bodySaved s)
      (h : BodyRegisters {s with regs := g} p q B.length head.length declared offset) :
      FastPost s B head tail p q R declared offset ⟨stateOf s g f s.dmem, (exe).addrOf 49⟩ :=
    ⟨keep, .inl ⟨rfl, rfl, h.cursor, h.finish, h.output, h.base, h.remaining⟩⟩
  refine label_step rfl ?_
  refine load_byte_step offset rfl hm (by omega) (by omega)
    (by change s.regs.rsi.toBitVec + 0#64 = _; rw [BitVec.add_zero]; exact regs.cursor) ?_
  refine cmp_const_step rfl rfl rfl ?_
  intro f1 hz _
  refine jnz_step 49 rfl rfl hz ?_ ?_
  · intro _
    exact Eventually.done _ (slow _ f1 rfl
      ⟨regs.cursor, regs.finish, regs.output, regs.base, regs.remaining⟩)
  intro isLong
  have long : B[offset].toNat = 240 := by
    have h := congrArg BitVec.toNat isLong
    change (BitVec.ofNat 64 B[offset].toNat).toNat = 240 at h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    exact h
  refine move_step rfl rfl ?_
  refine sub_step rfl (show s.regs.rdx.toBitVec - s.regs.rsi.toBitVec =
    .ofNat 64 (B.length - offset) by
      rw [regs.finish, regs.cursor, address_gap p _ _ (by omega)]) ?_
  intro f2
  refine cmp_const_step rfl rfl rfl ?_
  intro f3 _ hc
  refine jb_step 49 rfl rfl hc ?_ ?_
  · intro _
    exact Eventually.done _ (slow _ f3 rfl
      ⟨regs.cursor, regs.finish, regs.output, regs.base, regs.remaining⟩)
  intro enough
  have wide : offset + 288 ≤ B.length := by
    change ¬ (BitVec.ofNat 64 (B.length - offset)).toNat < 288 at enough
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at enough
    omega
  refine cmp_const_step rfl regs.remaining rfl ?_
  intro f4 _ hc
  refine jb_step 49 rfl rfl hc ?_ ?_
  · intro _
    exact Eventually.done _ (slow _ f4 rfl
      ⟨regs.cursor, regs.finish, regs.output, regs.base, regs.remaining⟩)
  intro space
  have left : 288 ≤ declared - head.length := by
    change ¬ (BitVec.ofNat 64 (declared - head.length)).toNat < 288 at space
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at space
    omega
  refine load_byte_step (offset + 1) rfl hm (by omega) (by omega)
    (by change s.regs.rsi.toBitVec + 1#64 = _
        rw [regs.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
  refine inc_step rfl (show BitVec.ofNat 64 B[offset + 1].toNat + 1#64 =
    .ofNat 64 (B[offset + 1].toNat + 1) by rw [BitVec.ofNat_add]) ?_
  intro f5
  refine add_const_step rfl (show s.regs.rsi.toBitVec + 2#64 = p + .ofNat 64 (offset + 2) by
    rw [regs.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
  intro f6
  exact eventually_weaken _ _ _ _ (fun st post => ⟨post.1, .inr post.2⟩)
    (long_copy _ B head tail p q R declared offset (B[offset + 1].toNat + 1) wide inBound left
      outRoom bound (by omega) regs.finish regs.base regs.output regs.remaining rfl rfl
      (by rw [split]; exact readTag_long _ _ _ long) hm)

end
end SnappyAsm.X64.Block
