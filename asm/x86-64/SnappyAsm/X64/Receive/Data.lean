import SnappyAsm.X64.Receive.Compare

/-! # The data of a frame goes to the output

An uncompressed frame is copied and summed at once. A compressed one is decoded into its place in
the output and summed there. -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive SnappyAsm.Spec Std.ExtHashMap
open Frame

/-! ## Memory in pieces -/

/-- The output around the `new` bytes at `n`. -/
theorem output_split (O new : List UInt8) (o : BitVec 64) (n : Nat) (room : n + new.length ≤ O.length)
    (bound : O.length < 2 ^ 64) :
    Eq ((Block.replaceSlice O new n).At o) = Eq ((O.take n).At o) ⋆ (Eq (new.At (o + .ofNat 64 n)) ⋆
      Eq ((O.drop (n + new.length)).At (o + .ofNat 64 n + .ofNat 64 new.length))) :=
  Block.slice_split O new o n room (by omega)

theorem replace_same (O : List UInt8) (n count : Nat) (room : n + count ≤ O.length) :
    Block.replaceSlice O ((O.drop n).take count) n = O := by
  rw [Block.replaceSlice, Block.slice_length O n count room, ← List.drop_drop, List.take_append_drop,
    List.take_append_drop]

/-- The input after its checksum. -/
theorem input_split (B : List UInt8) (i : BitVec 64) (four : 4 ≤ B.length) (bound : B.length < 2 ^ 64) :
    Eq (B.At i) = Eq ((B.take 4).At i) ⋆ Eq ((B.drop 4).At (i + 4#64)) := by
  have h := Mem.At_append_sep (B.take 4) (B.drop 4) i (by simp; omega)
  rw [List.take_append_drop, show (B.take 4).length = 4 by simp; omega] at h
  exact h

/-! ## The scratch context after a call -/

theorem results_length (C : List UInt8) (a b c : BitVec 64) (h : C.length = 256) :
    (writeResults C a b c).length = 256 := by
  have l1 := length_setQword (B := C) (j := 10) a (by omega)
  have l2 := length_setQword (B := setQword C 10 a) (j := 11) b (by omega)
  rw [writeResults, length_setQword c (by omega), l2, l1, h]

theorem results_second (C : List UInt8) (a b c : BitVec 64) (h : C.length = 256) :
    qwordAt (writeResults C a b c) 11 = b := by
  have l1 := length_setQword (B := C) (j := 10) a (by omega)
  have l2 := length_setQword (B := setQword C 10 a) (j := 11) b (by omega)
  rw [writeResults, qwordAt_setQword_ne c (by omega) (by decide), qwordAt_setQword_self b (by omega)]

theorem results_third (C : List UInt8) (a b c : BitVec 64) (h : C.length = 256) :
    qwordAt (writeResults C a b c) 12 = c := by
  have l1 := length_setQword (B := C) (j := 10) a (by omega)
  have l2 := length_setQword (B := setQword C 10 a) (j := 11) b (by omega)
  rw [writeResults, qwordAt_setQword_self c (by omega)]

theorem set_other (D : List UInt8) (j i : Nat) (v : BitVec 64) (h : D.length = 256) (hj : j < 32)
    (ne : i ≠ j) : qwordAt (setQword D j v) i = qwordAt D i :=
  qwordAt_setQword_ne v (by omega) ne

theorem set_same (D : List UInt8) (j : Nat) (v : BitVec 64) (h : D.length = 256) (hj : j < 32) :
    qwordAt (setQword D j v) j = v := qwordAt_setQword_self v (by omega)

theorem set_length (D : List UInt8) (j : Nat) (v : BitVec 64) (h : D.length = 256) (hj : j < 32) :
    (setQword D j v).length = 256 := by rw [length_setQword v (by omega), h]

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The stack below the saved register, and the table of the decoder. -/
structure Stacked (e : Env) (more : Mem 64 → Prop) : Prop where
  rest : e.rest = Owned 8 (e.regs.rsp.toBitVec - 8#64) ⋆ (table exe ⋆ more)
  aligned : e.regs.rsp.toBitVec.toNat % 16 = 0

theorem Inside.stack {e : Env} {t : MachineData} {H D O : List UInt8} (h : Inside e t H D O) :
    t.regs.rsp.toBitVec = e.regs.rsp.toBitVec := by
  have : (callee t.regs).rsp = (callee e.regs).rsp := congrArg Reg64s.rsp h.regs
  exact congrArg UInt64.toBitVec this

/-- What is known where the sizes have been checked. -/
structure Sized (e : Env) (s : State) (D O : List UInt8) (count : Nat) : Prop where
  four : 4 ≤ e.bytes.length
  declared : s.declared < 2 ^ 63
  fits : s.produced + count ≤ O.length
  within : s.produced + count ≤ s.declared
  word10 : qwordAt D 10 = e.input + 4#64
  word11 : qwordAt D 11 = .ofNat 64 (e.bytes.length - 4)

/-- An uncompressed frame, from the `call` on. -/
theorem stored_exec (e : Env) (M : Mem 64 → Prop) (stack : Stacked e M) (s : State) (O : List UInt8)
    (t : MachineData) (H D : List UInt8) (fields : Fields H s) (inside : Inside e t H D O)
    (sized : Sized e s D O (e.bytes.length - 4))
    (word12 : qwordAt D 12 = e.output + .ofNat 64 s.produced)
    (rdi : t.regs.rdi.toBitVec = e.context + 96#64) :
    Eventually (step1 exe) (Answered e s O
      (if (maskedCrc32c (e.bytes.drop 4)).toNat = Spec.Block.littleEndian (e.bytes.take 4)
       then next { s with produced := s.produced + (e.bytes.length - 4) } (e.bytes.drop 4) else .rejected))
      ⟨t, (exe).addrOf 170⟩ := by
  have code : Here program 170 (dataCode.drop 18) := by
    intro j hj
    rw [show 170 + j = 152 + (18 + j) by omega, data_here (18 + j) (by simp at hj; omega), List.getElem?_drop]
  have length : (e.bytes.drop 4).length = e.bytes.length - 4 := by simp
  have size := inside.size
  have fits := sized.fits
  refine label_step code.head ?_
  have inside := inside.regs_changed t.regs t.status rfl
  generalize hold : (O.drop s.produced).take (e.bytes.length - 4) = old
  have oldLength : old.length = e.bytes.length - 4 := by rw [← hold]; exact Block.slice_length O _ _ fits
  have same : Block.replaceSlice O old s.produced = O := by rw [← hold]; exact replace_same O _ _ fits
  have words : (qwordAt D 11).toNat = e.bytes.length - 4 := by rw [sized.word11, toNat_small _ (by omega)]
  have around := output_split O old e.output s.produced (by omega) inside.room
  rw [same, oldLength] at around
  have around' := output_split O (e.bytes.drop 4) e.output s.produced (by omega) inside.room
  rw [length] at around'
  have input := input_split e.bytes e.input sized.four size
  generalize hX : (Eq (H.At e.context) ⋆ (Eq ((e.bytes.take 4).At e.input) ⋆ (Eq ((O.take s.produced).At e.output) ⋆
    (Eq ((O.drop (s.produced + (e.bytes.length - 4))).At (e.output + .ofNat 64 s.produced +
      .ofNat 64 (e.bytes.length - 4))) ⋆ (table exe ⋆ M)))) : Mem 64 → Prop) = X
  have does := copy_does D (e.bytes.drop 4) old (e.context + 96#64) X inside.scratch (by rw [length, words])
    (by rw [oldLength, words])
  rw [sized.word10, word12] at does
  have memory := inside.memory
  rw [stack.rest, around, input] at memory
  refine eventually_trans _ _ _ _ (call_exec (206 + 298) 171 code.tail.head copy_label _ _ _ _ does inside.df
    (by rw [inside.stack]; exact stack.aligned) rdi ?_) ?_
  · rw [inside.stack]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P t.dmem) ?_) memory
    rw [← hX]
    ac_rfl
  rintro ⟨u, pc⟩ ⟨rfl, regs, df, F, rfl, mem⟩
  dsimp only at regs df mem
  rw [inside.stack] at mem
  have in2 : Inside e u H (writeResults D 0#64 ((maskedCrc32c (e.bytes.drop 4)).zeroExtend 64) (qwordAt D 11))
      (Block.replaceSlice O (e.bytes.drop 4) s.produced) := by
    refine inside.replace regs df (results_length D _ _ _ inside.scratch)
      (Block.replaceSlice_length O _ _ (by omega)) ?_
    rw [stack.rest, around', input]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P u.dmem) ?_) mem
    rw [← hX]
    ac_rfl
  have := compare_exec e s O (e.bytes.drop 4) u H _ fields in2 (results_second D _ _ _ inside.scratch)
    (by rw [results_third D _ _ _ inside.scratch, sized.word11, length]) sized.four (by have := sized.declared; omega)
    (by omega) (by have := sized.within; omega)
  rw [length] at this
  exact this

end
end SnappyAsm.X64.Receive
