import SnappyAsm.X64.Receive.Data

/-! # A compressed frame: decoded into its place, then summed -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive SnappyAsm.Spec Std.ExtHashMap
open Frame

/-- What is done with the data of a frame, if it could be had. -/
def dataReply (s : State) (crc count : Nat) : Option (List UInt8) → Reply
  | none => .rejected
  | some bytes =>
    if (maskedCrc32c bytes).toNat = crc then next { s with produced := s.produced + count } bytes else .rejected

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The block is decoded: its place in the output holds `new`, which is summed there. -/
theorem decoded_exec (e : Env) (M : Mem 64 → Prop) (stack : Stacked e M) (s : State) (O new : List UInt8)
    (t : MachineData) (H D : List UInt8) (fields : Fields H s)
    (inside : Inside e t H D (Block.replaceSlice O new s.produced)) (four : 4 ≤ e.bytes.length)
    (declared : s.declared < 2 ^ 63) (fits : s.produced + new.length ≤ O.length)
    (within : s.produced + new.length ≤ s.declared) (word11 : qwordAt D 11 = .ofNat 64 new.length) :
    Eventually (step1 exe) (Answered e s O
      (dataReply s (Spec.Block.littleEndian (e.bytes.take 4)) new.length (some new))) ⟨t, (exe).addrOf 163⟩ := by
  have code : Here program 163 (dataCode.drop 11) := by
    intro j hj
    rw [show 163 + j = 152 + (11 + j) by omega, data_here (11 + j) (by simp at hj; omega), List.getElem?_drop]
  have room := inside.room
  have total : (Block.replaceSlice O new s.produced).length = O.length := Block.replaceSlice_length O new _ fits
  rw [total] at room
  refine state_load 4 (by decide) inside code.head rfl fields.produced ?_
  have in1 := inside.set (r := .rax) (.ofNat 64 s.produced) (callee_set _ _ rfl)
  refine state_load 10 (by decide) in1 code.tail.head rfl inside.word10 ?_
  have in2 := in1.set (r := .rcx) e.output (callee_set _ _ rfl)
  refine add_step (f := t.status) code.tail.tail.head (v := e.output + .ofNat 64 s.produced) rfl ?_
  intro f
  have in3 := in2.regs_changed (Reg64s.set64 _ .rcx (e.output + .ofNat 64 s.produced)) f (callee_set _ _ rfl)
  refine scratch_store 10 (by decide) in3 code.tail.tail.tail.head rfl (v := e.output + .ofNat 64 s.produced) (by rfl) ?_
  intro m in4
  refine lea_step (f := f) (m := m) code.tail.tail.tail.tail.head (v := e.context + 96#64)
    (congrArg (· + 96#64) in4.base) ?_
  have in5 := in4.set (r := .rdi) (e.context + 96#64) (callee_set _ _ rfl)
  generalize hD : setQword D 10 (e.output + .ofNat 64 s.produced) = D' at in5
  have w10 : qwordAt D' 10 = e.output + .ofNat 64 s.produced := by
    rw [← hD]; exact set_same D 10 _ inside.scratch (by decide)
  have w11 : qwordAt D' 11 = .ofNat 64 new.length := by
    rw [← hD, set_other D 10 11 _ inside.scratch (by decide) (by decide)]; exact word11
  have around := output_split O new e.output s.produced fits room
  generalize hX : (Eq (H.At e.context) ⋆ (Eq (e.bytes.At e.input) ⋆ (Eq ((O.take s.produced).At e.output) ⋆
    (Eq ((O.drop (s.produced + new.length)).At (e.output + .ofNat 64 s.produced + .ofNat 64 new.length)) ⋆
      (table exe ⋆ M)))) : Mem 64 → Prop) = X
  have does := checksum_does D' new (e.context + 96#64) X in5.scratch (by rw [w11, toNat_small _ (by omega)])
  rw [w10] at does
  have memory := in5.memory
  rw [stack.rest, around] at memory
  refine eventually_trans _ _ _ _ (call_exec 206 168 code.tail.tail.tail.tail.tail.head checksum_label _ _ _ _
    does in5.df (by rw [in5.stack]; exact stack.aligned) (by rfl) ?_) ?_
  · rw [in5.stack]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P _) ?_) memory
    rw [← hX]
    ac_rfl
  rintro ⟨u, pc⟩ ⟨rfl, regs, df, F, rfl, mem⟩
  dsimp only at df mem
  rw [in5.stack] at mem
  refine Block.jump_whole 172 code.tail.tail.tail.tail.tail.tail.head compare_label ?_
  have in6 : Inside e u H (writeResults D' 0#64 ((maskedCrc32c new).zeroExtend 64) (qwordAt D' 11))
      (Block.replaceSlice O new s.produced) := by
    refine in5.replace regs df (results_length D' _ _ _ in5.scratch) rfl ?_
    rw [stack.rest, around]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P u.dmem) ?_) mem
    rw [← hX]
    ac_rfl
  exact compare_exec e s O new u H _ fields in6 (results_second D' _ _ _ in5.scratch)
    (by rw [results_third D' _ _ _ in5.scratch, w11]) four (by omega) fits within

open SnappyAsm.Spec.Block in
theorem packed_exec (e : Env) (M : Mem 64 → Prop) (stack : Stacked e M) (s : State) (O : List UInt8)
    (t : MachineData) (H D : List UInt8) (fields : Fields H s) (inside : Inside e t H D O)
    (header : Length.Decoded) (parsed : Length.decode (e.bytes.drop 4) = .ok header)
    (sized : Sized e s D O header.value) (word12 : qwordAt D 12 = e.output + .ofNat 64 s.produced)
    (r10 : t.regs.r10.toBitVec = .ofNat 64 header.value)
    (rdi : t.regs.rdi.toBitVec = e.context + 96#64) :
    Eventually (step1 exe) (Answered e s O (dataReply s (littleEndian (e.bytes.take 4)) header.value
      (block (e.bytes.drop 4) header.value))) ⟨t, (exe).addrOf 159⟩ := by
  have code : Here program 159 (dataCode.drop 7) := by
    intro j hj
    rw [show 159 + j = 152 + (7 + j) by omega, data_here (7 + j) (by simp at hj; omega), List.getElem?_drop]
  have length : (e.bytes.drop 4).length = e.bytes.length - 4 := by simp
  have size := inside.size
  have room := inside.room
  have fits := sized.fits
  have declared := sized.declared
  have within := sized.within
  refine scratch_store 13 (by decide) inside code.head rfl r10 ?_
  intro m in1
  generalize hD : setQword D 13 (.ofNat 64 header.value) = D' at in1
  have w10 : qwordAt D' 10 = e.input + 4#64 := by
    rw [← hD, set_other D 13 10 _ inside.scratch (by decide) (by decide)]; exact sized.word10
  have w11 : (qwordAt D' 11).toNat = (e.bytes.drop 4).length := by
    rw [← hD, set_other D 13 11 _ inside.scratch (by decide) (by decide), sized.word11, toNat_small _ (by omega), length]
  have w12 : qwordAt D' 12 = e.output + .ofNat 64 s.produced := by
    rw [← hD, set_other D 13 12 _ inside.scratch (by decide) (by decide)]; exact word12
  have w13 : (qwordAt D' 13).toNat = header.value := by
    rw [← hD, set_same D 13 _ inside.scratch (by decide), toNat_small _ (by omega)]
  generalize hold : (O.drop s.produced).take header.value = old
  have oldLength : old.length = header.value := by rw [← hold]; exact Block.slice_length O _ _ fits
  have same : Block.replaceSlice O old s.produced = O := by rw [← hold]; exact replace_same O _ _ fits
  have around := output_split O old e.output s.produced (by omega) room
  rw [same, oldLength] at around
  have input := input_split e.bytes e.input sized.four size
  generalize hX : (Eq (H.At e.context) ⋆ (Eq ((e.bytes.take 4).At e.input) ⋆ (Eq ((O.take s.produced).At e.output) ⋆
    (Eq ((O.drop (s.produced + header.value)).At (e.output + .ofNat 64 s.produced + .ofNat 64 header.value)) ⋆
      M))) : Mem 64 → Prop) = X
  have does := decoder_does D' (e.bytes.drop 4) old (e.context + 96#64) X in1.scratch w11.symm (by rw [oldLength, w13])
  rw [w10, w12, w13] at does
  have memory := in1.memory
  rw [stack.rest, around, input] at memory
  refine eventually_trans _ _ _ _ (call_exec (206 + (298 + 327)) 160 code.tail.head decoder_label _ _ _ _
    does in1.df (by rw [in1.stack]; exact stack.aligned) rdi ?_) ?_
  · rw [in1.stack]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P _) ?_) memory
    rw [← hX]
    ac_rfl
  rintro ⟨u, pc⟩ ⟨rfl, regs, df, F, ⟨rax, final, out, rfl⟩, mem⟩
  dsimp only at regs df mem rax
  rw [in1.stack] at mem
  have finalLength : final.length = header.value := out.size.trans oldLength
  have around' := output_split O final e.output s.produced (by omega) room
  rw [finalLength] at around'
  have in2 : Inside e u H (Block.resultContext D' (e.bytes.drop 4)) (Block.replaceSlice O final s.produced) := by
    refine in1.replace regs df (results_length D' _ _ _ in1.scratch) (Block.replaceSlice_length O _ _ (by omega)) ?_
    rw [stack.rest, around', input]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P u.dmem) ?_) mem
    rw [← hX]
    ac_rfl
  refine test_step (s := u) (g := u.regs) (f := u.status) (m := u.dmem) code.tail.tail.head rax ?_
  intro f hz
  have in3 := in2.regs_changed u.regs f rfl
  by_cases ok : (decode (e.bytes.drop 4) header.value).status = .ok
  · have zero : f.zf = decide True := by rw [hz, ok]; rfl
    refine jnz_step 201 code.tail.tail.tail.head rejected_label zero (fun h => absurd trivial h) ?_
    intro _
    obtain ⟨header', parsed', -, outLength, -⟩ := decode_ok_value _ _ ok
    obtain rfl : header = header' := by rw [parsed] at parsed'; exact Except.ok.inj parsed'
    have exact' : final = (decode (e.bytes.drop 4) header.value).output := by
      have := out.exact ok
      rw [outputBuffer, outLength, show old.drop header.value = [] from List.drop_eq_nil_of_le (by omega),
        List.append_nil] at this
      exact this
    have got : block (e.bytes.drop 4) header.value = some final := by
      simp only [block, ok, ite_true, exact']
    rw [got, ← finalLength]
    refine decoded_exec e M stack s O final _ H _ fields in3 sized.four declared (by omega) (by omega) ?_
    rw [Block.resultContext, w13]
    exact (results_second D' _ _ _ in1.scratch).trans (by rw [outLength, finalLength])
  · have some : f.zf = decide False := by
      rw [hz]
      cases h : (decode (e.bytes.drop 4) header.value).status with
      | ok => exact absurd h ok
      | malformed => rfl
      | capacity => rfl
    refine jnz_step 201 code.tail.tail.tail.head rejected_label some ?_ (fun h => h.elim)
    intro _
    rw [show block (e.bytes.drop 4) header.value = none by simp only [block, ok, ite_false]]
    exact rejected_exec e s O _ _ _ _ in3 (untouched_slice s O final (by omega) (by omega))

/-- Where the sizes have been checked: the place in the output, and the way for the kind. -/
theorem data_exec (e : Env) (M : Mem 64 → Prop) (stack : Stacked e M) (s : State) (O : List UInt8)
    (t : MachineData) (H D : List UInt8) (fields : Fields H s) (inside : Inside e t H D O) (count : Nat)
    (got : Option (List UInt8)) (sized : Sized e s D O count) (kind : s.kind ≤ 1)
    (how : (s.kind = 1 ∧ count = e.bytes.length - 4 ∧ got = some (e.bytes.drop 4)) ∨
      (s.kind = 0 ∧ ∃ header, Spec.Block.Length.decode (e.bytes.drop 4) = .ok header ∧ header.value = count ∧
        got = block (e.bytes.drop 4) header.value))
    (rax : t.regs.rax.toBitVec = .ofNat 64 s.produced) (r10 : t.regs.r10.toBitVec = .ofNat 64 count) :
    Eventually (step1 exe) (Answered e s O
      (dataReply s (Spec.Block.littleEndian (e.bytes.take 4)) count got)) ⟨t, (exe).addrOf 152⟩ := by
  have code : Here program 152 (dataCode.take 7) := by
    intro j hj
    have short : j < 7 := by simp at hj; omega
    rw [data_here j (by simp [dataCode]; omega), List.getElem?_take_of_lt short]
  have room := inside.room
  have fits := sized.fits
  refine state_load 10 (by decide) inside code.head rfl inside.word10 ?_
  have in1 := inside.set (r := .rcx) e.output (callee_set _ _ rfl)
  refine add_step (f := t.status) code.tail.head (v := e.output + .ofNat 64 s.produced)
    (congrArg (e.output + ·) rax) ?_
  intro f
  have in2 := in1.regs_changed (Reg64s.set64 _ .rcx (e.output + .ofNat 64 s.produced)) f (callee_set _ _ rfl)
  refine scratch_store 12 (by decide) in2 code.tail.tail.head rfl (v := e.output + .ofNat 64 s.produced) (by rfl) ?_
  intro m in3
  refine lea_step (f := f) (m := m) code.tail.tail.tail.head (v := e.context + 96#64)
    (congrArg (· + 96#64) in3.base) ?_
  have in4 := in3.set (r := .rdi) (e.context + 96#64) (callee_set _ _ rfl)
  refine state_load 6 (by decide) in4 code.tail.tail.tail.tail.head rfl fields.kind ?_
  have in5 := in4.set (r := .rcx) (.ofNat 64 s.kind) (callee_set _ _ rfl)
  refine test_step (f := f) (m := m) code.tail.tail.tail.tail.tail.head (v := .ofNat 64 s.kind) rfl ?_
  intro f' hz
  replace hz : f'.zf = decide (BitVec.ofNat 64 s.kind = BitVec.ofNat 64 0) := hz
  have in6 := in5.regs_changed _ f' rfl
  generalize hD : setQword D 12 (e.output + .ofNat 64 s.produced) = D' at in6
  have w12 : qwordAt D' 12 = e.output + .ofNat 64 s.produced := by
    rw [← hD]; exact set_same D 12 _ inside.scratch (by decide)
  have sized' : Sized e s D' O count := by
    refine ⟨sized.four, sized.declared, sized.fits, sized.within, ?_, ?_⟩ <;> rw [← hD]
    · rw [set_other D 12 10 _ inside.scratch (by decide) (by decide)]; exact sized.word10
    · rw [set_other D 12 11 _ inside.scratch (by decide) (by decide)]; exact sized.word11
  rcases how with ⟨one, rfl, rfl⟩ | ⟨zero, header, parsed, rfl, rfl⟩
  · refine jnz_step 170 code.tail.tail.tail.tail.tail.tail.head stored_label hz ?_ ?_
    · intro _
      exact stored_exec e M stack s O _ H D' fields in6 sized' w12 (by rfl)
    · intro h
      rw [one] at h
      exact absurd h (by decide)
  · refine jnz_step 170 code.tail.tail.tail.tail.tail.tail.head stored_label hz ?_ ?_
    · intro h
      rw [zero] at h
      exact absurd rfl h
    · intro _
      exact packed_exec e M stack s O _ H D' fields in6 header parsed sized' w12 r10 (by rfl)

end
end SnappyAsm.X64.Receive
