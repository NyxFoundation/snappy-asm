import SnappyAsm.X64.Frame.CrcFold.Single
import SnappyAsm.X64.Block.CopyState

/-! # The last one to seven bytes

They come from the last quadword of the input, or one by one from its end when the whole input is
shorter than that. Either way the output is complete afterwards. -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

def endAt (copy : Bool) : Nat := if copy then 258 else 232
def bytesAt (copy : Bool) : Nat := if copy then 264 else 237
def byteAt (copy : Bool) : Nat := if copy then 266 else 239
def lastAt (copy : Bool) : Nat := if copy then 275 else 246
def finishAt (copy : Bool) : Nat := if copy then 311 else 282

section
variable (copy : Bool)
local notation "P" => program copy

theorem part_here : Here P (partAt copy) ([mark copy "part",
    ins (.test (.reg .r11) (.reg .r11)), branch copy .z "finish",
    ins (.mov (.reg .rcx) (.reg .r11)), ins (.shl (.reg .rcx) (.imm8 (.int64 3))),
    ins (.mov (.reg .r8) (.reg .r10)), ins (.shr (.reg .r8) .cl), ins (.neg (.reg .rcx)),
    ins (.add (.reg .rsi) (.reg .r11))] ++
    if copy then [ins (.add (.reg .rdx) (.reg .r11))] else []) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem end_here : Here P (endAt copy) ([ins (.cmp (.mem (at_ .rdi 88)) (.imm (.int64 8))),
    branch copy .c "bytes", ins (.mov (.reg .r9) (.mem (at_ .rsi (-8))))] ++ storeWord copy (-8) .r9 ++
    [ins (.shr (.reg .r9) .cl), jump copy "last"]) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem bytes_here : Here P (bytesAt copy) [mark copy "bytes", ins (.mov (.reg .r9) (.imm (.int64 0)))] := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem byte_here : Here P (byteAt copy) ([mark copy "byte", ins (.shl (.reg .r9) (.imm8 (.int64 8))),
    ins (.dec (.reg .rsi)), ins (.movzx (w' := .W8) (.reg .rax) (.mem (at_ .rsi 0)))] ++
    (if copy then [ins (.dec (.reg .rdx)),
      .instr (.regular .W64 .W8 (.mov (.mem (at_ .rdx 0)) (.reg .al)))] else []) ++
    [ins (.or (.reg .r9) (.reg .rax)), ins (.dec (.reg .r11)), branch copy .nz "byte"]) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem last_here : Here P (lastAt copy) ([mark copy "last",
    ins (.xor (.reg .r9) (.reg .r10)), ins (.shl (.reg .r9) .cl)] ++ quadCode .r9 ++
    [ins (.xor (.reg .r10) (.reg .r8))]) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem finish_here : Here P (finishAt copy) (mark copy "finish" :: Crc.publishCode) := by
  cases copy <;> exact Here.of_eq (by decide +kernel)
theorem finish_label : (P).findIdx? (·.isLabel (label copy "finish")) = some (finishAt copy) := by
  cases copy <;> decide +kernel
theorem bytes_label : (P).findIdx? (·.isLabel (label copy "bytes")) = some (bytesAt copy) := by
  cases copy <;> decide +kernel
theorem byte_label : (P).findIdx? (·.isLabel (label copy "byte")) = some (byteAt copy) := by
  cases copy <;> decide +kernel
theorem last_label : (P).findIdx? (·.isLabel (label copy "last")) = some (lastAt copy) := by
  cases copy <;> decide +kernel
end

/-! ## Shifts by a register -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- `shlq $3, %a`. -/
theorem shl3_step {a : Reg64}
    (hd : P[i]? = some (ins (.shl (.reg (.low a .W64)) (.imm8 (.int64 3)))))
    (h : ∀ f', Runs ⟨stateOf s (g.set64 a (g.get64 a <<< 3)) f' m,
      (exe).addrOf (i + 1)⟩) : Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  simpa [Kraken.Effects.All, stateOf, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

/-- `shrq %cl, %a`. -/
theorem shr_cl_step {a : Reg64} {count : Nat}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) .cl)))
    (hc : ((g.rcx.toBitVec.take 8).toNat &&& 63) = count) (_hlt : count < 64)
    (h : ∀ f' : StatusFlags, Runs
      ⟨stateOf s (g.set64 a (g.get64 a >>> count)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    ShiftCountExpr.interpMasked, ShiftCountExpr.interp, stateOf, hc, Kraken.Effects.All]
  split
  · rename_i hz
    have hz' : count = 0 := by simpa using hz
    subst hz'
    simpa [Kraken.Effects.All, MachineData.set, MachineData.setReg, Reg64s.set, get_low] using h f
  · intro af
    split
    · simpa [Kraken.Effects.All, MachineData.set, MachineData.setReg, Reg64s.set, get_low] using h _
    · intro of
      simpa [Kraken.Effects.All, MachineData.set, MachineData.setReg, Reg64s.set, get_low] using h _
end

/-- Eight times the count, and what it leaves of 64. -/
theorem shift_counts (k : Nat) (pos : 0 < k) (lt : k < 8) :
    (((BitVec.ofNat 64 k <<< 3).take 8).toNat &&& 63) = 8 * k ∧
      (((-(BitVec.ofNat 64 k <<< 3)).take 8).toNat &&& 63) = 64 - 8 * k := by
  have key : ∀ k : Fin 8, 0 < k.val → (((BitVec.ofNat 64 k.val <<< 3).take 8).toNat &&& 63) = 8 * k.val ∧
      (((-(BitVec.ofNat 64 k.val <<< 3)).take 8).toNat &&& 63) = 64 - 8 * k.val := by decide
  exact key ⟨k, lt⟩ pos

theorem shifted_register (c : BitVec 32) (k : Nat) :
    c.zeroExtend 64 >>> k = (c >>> k).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have := c.isLt
  have small : c.toNat >>> k ≤ c.toNat := Nat.shiftRight_le _ _
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Writing the last quadword over an output that lacks at most that. -/
theorem last_quadword (B O : List UInt8) (n : Nat) (hO : O.length = B.length) (eight : 8 ≤ B.length)
    (hn : n ≤ B.length) (few : B.length - n < 8) :
    Block.replaceSlice (copied B O n) ((B.drop (B.length - 8)).take 8) (B.length - 8) = B := by
  have size : ((B.drop (B.length - 8)).take 8).length = 8 := by simp; omega
  have whole : (B.drop (B.length - 8)).take 8 = B.drop (B.length - 8) :=
    List.take_of_length_le (by simp; omega)
  have front : (B.take n).length = n := by simp; omega
  have tail : (copied B O n).drop (B.length - 8 + 8) = [] :=
    List.drop_eq_nil_of_le (by rw [copied_length B O n hO hn]; omega)
  rw [Block.replaceSlice, size, tail, List.append_nil, whole, copied, List.take_append_of_le_length (by rw [front]; omega), List.take_take,
    Nat.min_eq_left (by omega), List.take_append_drop]

/-- Writing byte `j` in front of the bytes that are there. -/
theorem byte_before (B O : List UInt8) (j : Nat) (hO : O.length = B.length) (hj : j < B.length) :
    Block.replaceSlice (O.take (j + 1) ++ B.drop (j + 1)) [B[j]] j = O.take j ++ B.drop j := by
  have front : (O.take (j + 1)).length = j + 1 := by simp; omega
  rw [Block.replaceSlice, List.take_append_of_le_length (by omega), List.take_take,
    Nat.min_eq_left (by omega), List.drop_append,
    List.drop_eq_nil_of_le (by rw [front]; simp), List.nil_append, front, List.drop_drop,
    List.length_singleton, show j + 1 + (j + 1 - (j + 1)) = j + 1 by omega, List.singleton_append,
    ← List.drop_eq_getElem_cons hj]

section
variable {copy : Bool} [WellFormedLayout (program copy)]
local notation "exe" => Kraken.Program.toExecutable (program copy)

/-- The bytes `L`, in R9, join the register. -/
theorem last_exec (t : MachineData) (L : List UInt8) (c : BitVec 32) (pos : 0 < L.length)
    (few : L.length < 8) (r9 : t.regs.r9.toBitVec = value L)
    (r10 : t.regs.r10.toBitVec = c.zeroExtend 64)
    (r8 : t.regs.r8.toBitVec = (c >>> (8 * L.length)).zeroExtend 64)
    (rcx : t.regs.rcx.toBitVec = -(BitVec.ofNat 64 L.length <<< 3)) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (finishAt copy) ∧ Kept st.data t ∧ st.data.dmem = t.dmem ∧
        st.data.regs.r10.toBitVec = (crcBytes c L).zeroExtend 64) ⟨t, (exe).addrOf (lastAt copy)⟩ := by
  have code := last_here copy
  refine label_step code.left.left.head ?_
  refine xorq_step code.left.left.tail.head ?_
  intro f1
  refine shl_cl_step (count := 64 - 8 * L.length) code.left.left.tail.tail.head
    (by change ((t.regs.rcx.toBitVec.take 8).toNat &&& 63) = _
        rw [rcx]; exact (shift_counts _ pos few).2) (by omega) ?_
  intro f2
  refine eventually_trans _ _ _ _ (quad_exec .r9 _ code.left.right _) ?_
  rintro ⟨u, pc⟩ ⟨rfl, hu, mu, -, -, -, k8, v⟩
  dsimp only at hu mu k8 v
  refine xorq_step code.right.head ?_
  intro f3
  refine Eventually.done _ ⟨by cases copy <;> rfl, Kept.trans (t := u) ⟨rfl, rfl⟩ (hu.trans ⟨rfl, rfl⟩), mu, ?_⟩
  change u.regs.r10.toBitVec ^^^ u.regs.r8.toBitVec = _
  rw [v, k8]
  change (wordCrc ((t.regs.r9.toBitVec ^^^ t.regs.r10.toBitVec) <<< (64 - 8 * L.length))).zeroExtend 64 ^^^
    t.regs.r8.toBitVec = _
  rw [r9, r10, r8, ← part_step c L pos few]
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_xor]

/-- The bytes of a short input one by one, from the last. `j` of them are left. -/
theorem bytes_loop (s t : MachineData) (B O : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hO : copy = true → O.length = B.length) (few : B.length < 8) (j : Nat) (pos : 0 < j)
    (hj : j ≤ B.length) (kept : Kept t s) (rsi : t.regs.rsi.toBitVec = p + .ofNat 64 j)
    (rdx : copy = true → t.regs.rdx.toBitVec = q + .ofNat 64 j)
    (r11 : t.regs.r11.toBitVec = .ofNat 64 j) (r9 : t.regs.r9.toBitVec = value (B.drop j))
    (memory : t.dmem =⋆ Eq (B.At p) ⋆ Output copy (O.take j ++ B.drop j) q R) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (lastAt copy) ∧ Kept st.data s ∧
        st.data.regs.r9.toBitVec = value B ∧ st.data.regs.r10 = t.regs.r10 ∧
        st.data.regs.r8 = t.regs.r8 ∧ st.data.regs.rcx = t.regs.rcx ∧
        (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy B q R)) ⟨t, (exe).addrOf (byteAt copy)⟩ := by
  induction j generalizing t with
  | zero => exact absurd pos (Nat.lt_irrefl 0)
  | succ j ih =>
    have code := byte_here copy
    have back (a : BitVec 64) : a + .ofNat 64 (j + 1) - 1#64 = a + .ofNat 64 j := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    refine label_step code.left.left.head ?_
    refine shl8_step code.left.left.tail.head ?_
    intro f1
    refine dec_step code.left.left.tail.tail.head (v := p + .ofNat 64 j)
      (by change t.regs.rsi.toBitVec - 1#64 = _; rw [rsi, back]) ?_
    intro f2 _
    refine load_byte_step j code.left.left.tail.tail.tail.head memory hj (by omega)
      (by change p + BitVec.ofNat 64 j + 0#64 = _; rw [BitVec.add_zero]) ?_
    generalize hg : Reg64s.set64 _ .rax (BitVec.ofNat 64 B[j].toNat) = g
    have stored : ∀ post, (∀ g' f' m, g'.get64 .rax = g.get64 .rax → scratch g' = scratch g →
        g'.rsi = g.rsi → (copy = true → g'.rdx.toBitVec = q + .ofNat 64 j) → g'.r11 = g.r11 →
        g'.r9 = g.r9 → g'.r10 = g.r10 → g'.r8 = g.r8 → g'.rcx = g.rcx →
        (m =⋆ Eq (B.At p) ⋆ Output copy (O.take j ++ B.drop j) q R) →
        Eventually (step1 exe) post ⟨stateOf t g' f' m,
          (exe).addrOf (byteAt copy + if copy then 6 else 4)⟩) →
        Eventually (step1 exe) post ⟨stateOf t g f2 t.dmem, (exe).addrOf (byteAt copy + 4)⟩ := by
      intro post next
      cases copy with
      | false => exact next g f2 _ rfl rfl rfl nofun rfl rfl rfl rfl rfl memory
      | true =>
        have hO := hO rfl
        refine dec_step code.left.right.head (v := q + .ofNat 64 j)
          (by rw [← hg]; change t.regs.rdx.toBitVec - 1#64 = _; rw [rdx rfl, back]) ?_
        intro f3 _
        have hm := memory
        rw [Output, ite_eq_left rfl, sep_comm_l] at hm
        have size : (O.take (j + 1) ++ B.drop (j + 1)).length = B.length := by simp; omega
        refine Block.store_byte_step j B[j] code.left.right.tail.head hm (by rw [size]; exact hj)
          (by rw [size]; omega) (by change q + BitVec.ofNat 64 j + 0#64 = _; rw [BitVec.add_zero])
          (by rw [← hg]; exact Block.loaded_low_byte t.regs B[j]) ?_
        intro m hm
        rw [byte_before B O j hO hj, sep_comm_l] at hm
        exact next _ f3 m rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl hm
    refine stored _ ?_
    intro g' f' m rax' scratch' rsi' rdx' r11' r9' r10' r8' rcx' memory'
    have tail := code.right
    have tail_at : byteAt copy + 4 + (if copy then 2 else 0) = byteAt copy + if copy then 6 else 4 := by
      cases copy <;> rfl
    replace tail : Here (program copy) (byteAt copy + if copy then 6 else 4)
        [ins (.or (.reg .r9) (.reg .rax)), ins (.dec (.reg .r11)), branch copy .nz "byte"] := by
      cases copy <;> exact tail
    refine or_step tail.head ?_
    intro f4
    refine dec_step tail.tail.head (v := .ofNat 64 j) ?_ ?_
    · change g'.r11.toBitVec - 1#64 = _
      rw [r11', ← hg]
      change t.regs.r11.toBitVec - 1#64 = _
      rw [r11, show 1#64 = BitVec.ofNat 64 1 from rfl, Crc.count_sub _ _ (by omega)]
      rfl
    intro f5 zero
    have acc : (g'.get64 .r9 ||| g'.get64 .rax) = value (B.drop j) := by
      rw [rax']
      change g'.r9.toBitVec ||| _ = _
      rw [r9', ← hg]
      change (t.regs.r9.toBitVec <<< 8) ||| BitVec.ofNat 64 B[j].toNat = _
      rw [r9, value_cons B[j] (B.drop (j + 1)) (by simp; omega), ← List.drop_eq_getElem_cons hj]
    have keep : Kept (stateOf t ((g'.set64 .r9 (g'.get64 .r9 ||| g'.get64 .rax)).set64 .r11
        (.ofNat 64 j)) f5 m) s := by
      refine Kept.trans (t := t) ⟨?_, rfl⟩ kept
      change scratch g' = scratch t.regs
      rw [scratch', ← hg]
      rfl
    have same8 : g'.r8 = t.regs.r8 := by rw [r8', ← hg]; rfl
    have same10 : g'.r10 = t.regs.r10 := by rw [r10', ← hg]; rfl
    have samec : g'.rcx = t.regs.rcx := by rw [rcx', ← hg]; rfl
    have next_at : byteAt copy + (if copy then 6 else 4) + 1 + 1 + 1 = lastAt copy := by cases copy <;> rfl
    refine jnz_step (byteAt copy) tail.tail.tail.head (byte_label copy) zero ?_ ?_
    · intro more
      have left : 0 < j := by
        refine Nat.pos_of_ne_zero fun z => more ?_
        rw [z]
      refine eventually_weaken _ _ _ _ ?_ (ih _ left (by omega) keep
        (by change g'.rsi.toBitVec = _; rw [rsi', ← hg]; rfl) rdx' rfl acc memory')
      rintro st ⟨hpc, hk, a, b, d, e, hm⟩
      exact ⟨hpc, hk, a, b.trans same10, d.trans same8, e.trans samec, hm⟩
    · intro none
      have z : j = 0 := by
        have := congrArg BitVec.toNat none
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simpa using this
      subst z
      rw [next_at]
      refine Eventually.done _ ⟨rfl, keep, acc, same10, same8, samec, ?_⟩
      simpa only [List.take_zero, List.nil_append, List.drop_zero] using memory'

/-- The last piece. The context is read once more for the length of the whole input. -/
theorem part_exec (s t : MachineData) (C B O : List UInt8) (r p q : BitVec 64) (R : Mem 64 → Prop)
    (c : BitVec 32) (hC : C.length = 256) (hlen : B.length = (qwordAt C 11).toNat)
    (hdi : s.regs.rdi.toBitVec = r) (hO : copy = true → O.length = B.length) (hB : B.length < 2 ^ 64)
    (n : Nat) (few : B.length - n < 8)
    (whole : n = 0 ∨ 8 ≤ n)
    (inv : Done copy t s B O p q (Eq (C.At r) ⋆ R) c n) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (finishAt copy) ∧ Kept st.data s ∧
        (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy B q (Eq (C.At r) ⋆ R)) ∧
        st.data.regs.r10.toBitVec = (crcBytes c B).zeroExtend 64) ⟨t, (exe).addrOf (partAt copy)⟩ := by
  have code := part_here copy
  refine label_step code.left.head ?_
  refine test_step code.left.tail.head inv.cursor.remaining ?_
  intro f hz
  refine jz_step (finishAt copy) code.left.tail.tail.head (finish_label copy) hz ?_ ?_
  · intro none
    have : n = B.length := by
      have := congrArg BitVec.toNat none
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have le := inv.le
      simp at this
      omega
    subst this
    refine Eventually.done _ ⟨rfl, Kept.trans (t := t) ⟨rfl, rfl⟩ inv.kept, ?_, ?_⟩
    · have := inv.memory
      cases copy with
      | false => exact this
      | true => rwa [copied, List.take_length, List.drop_eq_nil_of_le (by rw [hO rfl]; omega), List.append_nil] at this
    · have := inv.crc
      rwa [List.take_length] at this
  intro some
  have pos : 0 < B.length - n := by
    refine Nat.pos_of_ne_zero fun z => some ?_
    rw [z]
  have length : (B.drop n).length = B.length - n := by simp
  have counts := shift_counts (B.length - n) pos few
  refine move_step code.left.tail.tail.tail.head inv.cursor.remaining ?_
  refine shl3_step code.left.tail.tail.tail.tail.head ?_
  intro f1
  refine move_step code.left.tail.tail.tail.tail.tail.head inv.crc ?_
  refine shr_cl_step (count := 8 * (B.length - n)) code.left.tail.tail.tail.tail.tail.tail.head
    counts.1 (by omega) ?_
  intro f2
  refine neg_step code.left.tail.tail.tail.tail.tail.tail.tail.head ?_
  intro f3
  refine add_step code.left.tail.tail.tail.tail.tail.tail.tail.tail.head (v := p + .ofNat 64 B.length) ?_ ?_
  · change t.regs.rsi.toBitVec + t.regs.r11.toBitVec = _
    rw [inv.cursor.input, inv.cursor.remaining, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    have := inv.le
    omega
  intro f4
  generalize hg : Reg64s.set64 _ .rsi (p + .ofNat 64 B.length) = g
  have r8 : g.r8.toBitVec = (crcBytes c (B.take n) >>> (8 * (B.length - n))).zeroExtend 64 := by
    rw [← hg, ← shifted_register]; rfl
  have rcx : g.rcx.toBitVec = -(BitVec.ofNat 64 (B.length - n) <<< 3) := by rw [← hg]; rfl
  have r10 : g.r10.toBitVec = (crcBytes c (B.take n)).zeroExtend 64 := by rw [← hg]; exact inv.crc
  have keptG : scratch g = scratch t.regs := by rw [← hg]; rfl
  have pointers : ∀ post, (∀ g' f', scratch g' = scratch g → g'.rsi = g.rsi →
      (copy = true → g'.rdx.toBitVec = q + .ofNat 64 B.length) → g'.r11 = g.r11 → g'.r10 = g.r10 →
      g'.r8 = g.r8 → g'.rcx = g.rcx →
      Eventually (step1 exe) post ⟨stateOf t g' f' t.dmem, (exe).addrOf (endAt copy)⟩) →
      Eventually (step1 exe) post ⟨stateOf t g f4 t.dmem, (exe).addrOf (partAt copy + 9)⟩ := by
    intro post next
    cases copy with
    | false => exact next g f4 rfl rfl nofun rfl rfl rfl rfl
    | true =>
      refine add_step code.right.head (v := q + .ofNat 64 B.length) ?_ ?_
      · rw [← hg]
        change t.regs.rdx.toBitVec + t.regs.r11.toBitVec = _
        rw [inv.cursor.output rfl, inv.cursor.remaining, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        have := inv.le
        omega
      intro f5
      exact next _ f5 rfl rfl (fun _ => rfl) rfl rfl rfl rfl
  refine pointers _ ?_
  intro g' f' scratch' rsi' rdx' r11' r10' r8' rcx'
  replace rsi' : g'.rsi.toBitVec = p + .ofNat 64 B.length := by rw [rsi', ← hg]; rfl
  replace r11' : g'.r11.toBitVec = .ofNat 64 (B.length - n) := by
    rw [r11', ← hg]; exact inv.cursor.remaining
  have rdi' : g'.rdi.toBitVec = r := by
    have : (scratch g').rdi = (scratch s.regs).rdi :=
      congrArg Reg64s.rdi ((scratch'.trans keptG).trans inv.kept.regs)
    exact (congrArg UInt64.toBitVec this).trans hdi
  have kept (g'' : Reg64s) (f'' : StatusFlags) (m : Mem 64) (h : scratch g'' = scratch g') :
      Kept (stateOf t g'' f'' m) s :=
    Kept.trans (t := t) ⟨h.trans (scratch'.trans keptG), rfl⟩ inv.kept
  have code := end_here copy
  have hm := inv.memory
  rw [output_frame, sep_comm_l] at hm
  refine cmp_mem_const_step 11 code.left.left.head hm (by omega) (by omega)
    (by change g'.rdi.toBitVec + 88#64 = r + 88#64; rw [rdi']) rfl ?_
  intro f6 _ hcf
  rw [← hlen] at hcf
  have finish (u : MachineData) (hu : Kept u s) (r9 : u.regs.r9.toBitVec = value (B.drop n))
      (u10 : u.regs.r10 = g.r10) (u8 : u.regs.r8 = g.r8) (uc : u.regs.rcx = g.rcx)
      (mem : u.dmem =⋆ Eq (B.At p) ⋆ Output copy B q (Eq (C.At r) ⋆ R)) :
      Eventually (step1 exe)
        (fun st => st.pc = (exe).addrOf (finishAt copy) ∧ Kept st.data s ∧
          (st.data.dmem =⋆ Eq (B.At p) ⋆ Output copy B q (Eq (C.At r) ⋆ R)) ∧
          st.data.regs.r10.toBitVec = (crcBytes c B).zeroExtend 64) ⟨u, (exe).addrOf (lastAt copy)⟩ := by
    refine eventually_weaken _ _ _ _ ?_ (last_exec u (B.drop n) (crcBytes c (B.take n))
      (by omega) (by omega) r9 (by rw [u10]; exact r10) (by rw [u8, length]; exact r8)
      (by rw [uc, length]; exact rcx))
    rintro st ⟨hpc, hk, hm, v⟩
    refine ⟨hpc, hk.trans hu, by rw [hm]; exact mem, ?_⟩
    rw [v, ← crcBytes_append, List.take_append_drop]
  refine jb_step (bytesAt copy) code.left.left.tail.head (bytes_label copy) hcf ?_ ?_
  · intro short
    change B.length < 8 at short
    obtain rfl : n = 0 := by have := inv.le; omega
    refine label_step (bytes_here copy).head ?_
    refine const_step (bytes_here copy).tail.head rfl ?_
    have start : O.take B.length ++ B.drop B.length = copied B O 0 ∨ copy = false := by
      cases copy with
      | false => exact .inr rfl
      | true =>
        left
        rw [copied, List.take_zero, List.drop_zero, List.nil_append,
          List.take_of_length_le (by rw [hO rfl]; omega), List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil]
    have at_byte : bytesAt copy + 1 + 1 = byteAt copy := by cases copy <;> rfl
    rw [at_byte]
    refine eventually_trans _ _ _ _ (bytes_loop s _ B O p q (Eq (C.At r) ⋆ R) hO short B.length
      (by omega) (Nat.le_refl _) (kept _ _ _ rfl) rsi' rdx' (by exact r11')
      (by rw [List.drop_eq_nil_of_le (Nat.le_refl _)]; rfl) ?_) ?_
    · have := inv.memory
      rcases start with e | e
      · rw [e]; exact this
      · subst e; exact this
    · rintro ⟨u, pc⟩ ⟨rfl, hu, r9, u10, u8, uc, mem⟩
      exact finish u hu (by rw [List.drop_zero]; exact r9) (u10.trans r10') (u8.trans r8') (uc.trans rcx') mem
  · intro long
    change ¬ B.length < 8 at long
    have le := inv.le
    have address (a : BitVec 64) :
        a + .ofNat 64 B.length + (-8 : Int64).toBitVec = a + .ofNat 64 (B.length - 8) := by
      have eight : (-8 : Int64).toBitVec = -8#64 := by decide
      have less := Crc.count_sub B.length 8 (by omega)
      rw [eight, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, less]
    refine Block.load_word_step (B.length - 8) code.left.left.tail.tail.head inv.memory (by omega)
      (by omega) (by change g'.rsi.toBitVec + _ = _; rw [rsi', address]) ?_
    rw [value_of]
    have eight : ((B.drop (B.length - 8)).take 8).length = 8 := by simp; omega
    have stored : ∀ post, (∀ m, (m =⋆ Eq (B.At p) ⋆ Output copy B q (Eq (C.At r) ⋆ R)) →
        Eventually (step1 exe) post ⟨stateOf t (g'.set64 .r9 (value ((B.drop (B.length - 8)).take 8))) f6 m,
          (exe).addrOf (endAt copy + if copy then 4 else 3)⟩) →
        Eventually (step1 exe) post ⟨stateOf t (g'.set64 .r9 (value ((B.drop (B.length - 8)).take 8))) f6
          t.dmem, (exe).addrOf (endAt copy + 3)⟩ := by
      intro post next
      cases copy with
      | false => exact next _ inv.memory
      | true =>
        have size := copied_length B O n (hO rfl) le
        have hm := inv.memory
        rw [Output, ite_eq_left rfl, sep_comm_l] at hm
        refine Block.store_word_step (B.length - 8) ((B.drop (B.length - 8)).take 8) code.left.right.head hm
          (by rw [size]; omega) (by rw [size]; omega) eight
          (by change g'.rdx.toBitVec + _ = _; rw [rdx' rfl, address]) (value_of _).symm ?_
        intro m hm
        refine next m ?_
        rw [last_quadword B O n (hO rfl) (by omega) le few, sep_comm_l] at hm
        exact hm
    refine stored _ ?_
    intro m mem
    have tail : Here (program copy) (endAt copy + if copy then 4 else 3)
        [ins (.shr (.reg .r9) .cl), jump copy "last"] := by
      have := code.right
      cases copy <;> exact this
    refine shr_cl_step (count := 64 - 8 * (B.length - n)) tail.head
      (by change ((g'.rcx.toBitVec.take 8).toNat &&& 63) = _
          rw [rcx', rcx]; exact counts.2) (by omega) ?_
    intro f7
    refine jump_step (lastAt copy) tail.tail.head (last_label copy) ?_
    refine finish _ (kept _ _ _ rfl) ?_ r10' r8' rcx' mem
    change value ((B.drop (B.length - 8)).take 8) >>> (64 - 8 * (B.length - n)) = _
    have parts : (B.drop (B.length - 8)).take 8 =
        (B.drop (B.length - 8)).take (n - (B.length - 8)) ++ B.drop n := by
      have cut := List.take_append_drop (n - (B.length - 8)) (B.drop (B.length - 8))
      rw [List.drop_drop, show B.length - 8 + (n - (B.length - 8)) = n by omega] at cut
      rw [cut, List.take_of_length_le (by simp; omega)]
    have before : ((B.drop (B.length - 8)).take (n - (B.length - 8))).length = 8 - (B.length - n) := by
      simp; omega
    rw [parts, show 64 - 8 * (B.length - n) = 8 * ((B.drop (B.length - 8)).take (n - (B.length - 8))).length by
      rw [before]; omega, value_shift _ _ (by rw [before, length]; omega)]

end
end SnappyAsm.X64.Frame.CrcFold
