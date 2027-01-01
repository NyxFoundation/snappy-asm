import SnappyAsm.X64.Receive.Size

/-! # The body of a frame -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive SnappyAsm.Spec Std.ExtHashMap
open Frame

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- `subq $c, %a`, with the value. -/
theorem sub_value_step {post : MachineState → Prop} {t : MachineData} {g : Reg64s} {f : StatusFlags}
    {m : Mem 64} {i : Nat} {a : Reg64} {c : Int64}
    (code : program[i]? = some (ins (.sub (.reg (.low a .W64)) (.imm (.int64 c))))) {v : BitVec 64}
    (hv : g.get64 a - c.toBitVec = v)
    (h : ∀ f', Eventually (step1 exe) post ⟨stateOf t (g.set64 a v) f' m, (exe).addrOf (i + 1)⟩) :
    Eventually (step1 exe) post ⟨stateOf t g f m, (exe).addrOf i⟩ := by
  subst hv
  exact sub_const_step code h

theorem bodyStep_data (s : State) (input : List UInt8) (capacity : Nat) (kind : s.kind ≤ 1) :
    bodyStep s input capacity =
      if s.kind = 1 then dataStep s (Spec.Block.littleEndian (input.take 4)) (input.drop 4).length capacity
        (some (input.drop 4))
      else match Spec.Block.Length.decode (input.drop 4) with
        | .error _ => .rejected
        | .ok header => dataStep s (Spec.Block.littleEndian (input.take 4)) header.value capacity
            (block (input.drop 4) header.value) := by
  rw [bodyStep, ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

/-- A frame with data. -/
theorem size_exec (e : Env) (M : Mem 64 → Prop) (stack : Stacked e M) (s : State) (O : List UInt8)
    (t : MachineData) (H D : List UInt8) (encodes : Encodes H s) (inside : Inside e t H D O)
    (kind : s.kind ≤ 1) (four : 4 ≤ e.bytes.length) (declared : s.declared < 2 ^ 63)
    (produced : s.produced ≤ s.declared) (capacity : s.produced ≤ O.length)
    (rsi : t.regs.rsi.toBitVec = e.input) (rcx : t.regs.rcx.toBitVec = .ofNat 64 s.kind) :
    Eventually (step1 exe) (Answered e s O (bodyStep s e.bytes O.length)) ⟨t, (exe).addrOf 110⟩ := by
  have code := size_here
  have size := inside.size
  have length : (e.bytes.drop 4).length = e.bytes.length - 4 := by simp
  rw [bodyStep_data s _ _ kind]
  refine label_step (code 0 (by decide)) ?_
  have inside := inside.regs_changed t.regs t.status rfl
  refine state_load 9 (by decide) inside (code 1 (by decide)) rfl inside.word9 ?_
  have in1 := inside.set (r := .r9) (.ofNat 64 e.bytes.length) (callee_set _ _ rfl)
  refine sub_value_step (f := t.status) (code 2 (by decide)) (v := .ofNat 64 (e.bytes.length - 4))
    (Crc.count_sub _ 4 four) ?_
  intro f1
  refine add_const_step (code 3 (by decide)) (w := e.input + 4#64) (congrArg (· + 4#64) rsi) ?_
  intro f2
  have in2 := in1.regs_changed (Reg64s.set64 (Reg64s.set64 _ .r9 (.ofNat 64 (e.bytes.length - 4))) .rsi
    (e.input + 4#64)) f2 (by rw [callee_set _ _ rfl, callee_set _ _ rfl])
  refine scratch_store 10 (by decide) in2 (code 4 (by decide)) rfl (v := e.input + 4#64) (by rfl) ?_
  intro m3 in3
  refine scratch_store 11 (by decide) in3 (code 5 (by decide)) rfl (v := .ofNat 64 (e.bytes.length - 4)) (by rfl) ?_
  intro m4 in4
  have l1 := set_length D 10 (e.input + 4#64) inside.scratch (by decide)
  generalize hD : setQword (setQword D 10 (e.input + 4#64)) 11 (.ofNat 64 (e.bytes.length - 4)) = D' at in4
  have w10 : qwordAt D' 10 = e.input + 4#64 := by
    rw [← hD, set_other _ 11 10 _ l1 (by decide) (by decide), set_same D 10 _ inside.scratch (by decide)]
  have w11 : qwordAt D' 11 = .ofNat 64 (e.bytes.length - 4) := by
    rw [← hD, set_same _ 11 _ l1 (by decide)]
  refine move_step (f := f2) (m := m4) (code 6 (by decide)) (v := .ofNat 64 (e.bytes.length - 4)) (by rfl) ?_
  refine test_step (code 7 (by decide)) (v := .ofNat 64 s.kind) rcx ?_
  intro f3 h3
  replace h3 : f3.zf = decide (BitVec.ofNat 64 s.kind = BitVec.ofNat 64 0) := h3
  have in5 := in4.regs_changed (Reg64s.set64 _ .r10 (.ofNat 64 (e.bytes.length - 4))) f3 (callee_set _ _ rfl)
  refine jnz_step 140 (code 8 (by decide)) sized_data_label h3 ?_ ?_
  · intro raw
    have one : s.kind = 1 := by
      refine Classical.byContradiction fun c => raw ?_
      rw [show s.kind = 0 by omega]
    rw [ite_eq_left one, length]
    exact measured_exec e M stack s O _ H D' encodes in5 _ _ kind four declared produced capacity w10 w11
      (.inl ⟨one, rfl, rfl⟩) (by omega) (by rfl)
  · intro packed
    have zero : s.kind = 0 := (number_eq _ _ (by omega) (by decide)).mp packed
    rw [ite_eq_right (by omega)]
    refine move_step (code 9 (by decide)) (v := e.input + 4#64) (by rfl) ?_
    refine add_step (code 10 (by decide)) (v := e.input + .ofNat 64 e.bytes.length) ?_ ?_
    · change e.input + 4#64 + BitVec.ofNat 64 (e.bytes.length - 4) = _
      rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    intro f4
    refine const_step (code 11 (by decide)) (c := 0#64) rfl ?_
    refine const_step (code 12 (by decide)) (c := 0#64) rfl ?_
    have in6 := in5.regs_changed (Reg64s.set64 (Reg64s.set64 (Reg64s.set64 (Reg64s.set64 _ .rdx (e.input + 4#64))
      .rdx (e.input + .ofNat 64 e.bytes.length)) .r10 0#64) .rcx 0#64) f4
      (by rw [callee_set _ _ rfl, callee_set _ _ rfl, callee_set _ _ rfl, callee_set _ _ rfl])
    refine eventually_trans _ _ _ _ (varint_exec 5 0 0 e.bytes e.input _ _ (by decide) rfl (by decide) four size
      (by rfl) (by rfl) (by rfl) (by rfl) in6.input_first) ?_
    rintro ⟨u, pc⟩ ⟨g, f, rfl, keep, result⟩
    have in7 := in6.regs_changed g f keep
    change (match Spec.Block.Length.decode (e.bytes.drop 4) with
      | .error _ => pc = (exe).addrOf 201
      | .ok header => pc = (exe).addrOf 140 ∧ g.r10.toBitVec = .ofNat 64 header.value) at result
    cases parsed : Spec.Block.Length.decode (e.bytes.drop 4) with
    | error error =>
      rw [parsed] at result
      dsimp only at result ⊢
      subst result
      exact rejected_exec e s O _ _ _ _ in7 (Untouched.refl _ _)
    | ok header =>
      rw [parsed] at result
      obtain ⟨rfl, r10⟩ := result
      have bound : header.value < 2 ^ 32 :=
        Block.Length.decoded_value_bound 5 0 0 _ header (by decide) rfl (by decide) parsed
      exact measured_exec e M stack s O _ H D' encodes in7 _ _ kind four declared produced capacity w10 w11
        (.inr ⟨zero, header, parsed, rfl, rfl⟩) (by omega) r10

theorem magic_word (B : List UInt8) (six : B.length = 6) :
    B = magic ↔ Nat.ofBytes (B.take 4) = 0x50614e73 ∧ (B[4]'(by omega)).toNat = 0x70 ∧ (B[5]'(by omega)).toNat = 0x59 := by
  match B, six with
  | [a, b, c, d, x, y], _ =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    have value : Nat.ofBytes [a, b, c, d] = a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
      simp only [Nat.ofBytes_cons, show Nat.ofBytes [] = 0 from rfl]
      omega
    simp only [magic, List.cons.injEq, and_true, List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
      List.getElem_cons_zero, value, ← UInt8.toNat_inj]
    simp only [UInt8.reduceToNat]
    omega

/-- After the header of a frame. -/
theorem body_exec (e : Env) (M : Mem 64 → Prop) (stack : Stacked e M) (s : State) (O : List UInt8)
    (t : MachineData) (H D : List UInt8) (valid : Valid s e.bytes.length) (phase : s.phase = .body)
    (capacity : s.produced ≤ O.length) (encodes : Encodes H s) (inside : Inside e t H D O)
    (rsi : t.regs.rsi.toBitVec = e.input) :
    Eventually (step1 exe) (Answered e s O (step s e.bytes O.length)) ⟨t, (exe).addrOf 94⟩ := by
  obtain ⟨cap, produced, shape⟩ := valid
  rw [phase] at shape
  obtain ⟨-, -, fits, -, byte, data, identifier⟩ := shape
  have reply : step s e.bytes O.length = bodyStep s e.bytes O.length := by
    unfold step; rw [phase]
  rw [reply]
  have fields := encodes.2
  have code := body_here
  refine label_step (code 0 (by decide)) ?_
  have inside := inside.regs_changed t.regs t.status rfl
  refine state_load 6 (by decide) inside (code 1 (by decide)) rfl fields.kind ?_
  have in1 := inside.set (r := .rcx) (.ofNat 64 s.kind) (callee_set _ _ rfl)
  refine cmp_const_step (f := t.status) (code 2 (by decide)) (w := .ofNat 64 s.kind) rfl rfl ?_
  intro f1 _ h1
  rw [toNat_small _ (by omega)] at h1
  refine jb_step 110 (code 3 (by decide)) data_label h1 ?_ ?_
  · intro low
    change s.kind < 2 at low
    exact size_exec e M stack s O _ H D encodes (in1.regs_changed _ f1 rfl) (by omega) (data (by omega))
      (by omega) produced capacity rsi (by rfl)
  intro high
  change ¬ s.kind < 2 at high
  refine cmp_const_step (code 4 (by decide)) (w := .ofNat 64 s.kind) rfl rfl ?_
  intro f2 h2 _
  replace h2 : f2.zf = decide (BitVec.ofNat 64 s.kind = BitVec.ofNat 64 255) := h2
  have in2 := in1.regs_changed _ f2 rfl
  have skip (u : MachineData) (inside : Inside e u H D O) :
      Eventually (step1 exe) (Answered e s O (next s [])) ⟨u, (exe).addrOf 182⟩ :=
    next_exec e s s O [] u H D O inside fields (by omega) (by omega) (Untouched.refl _ _) (written_empty _ _)
  unfold bodyStep
  refine jnz_step 182 (code 5 (by decide)) next_label h2 ?_ ?_
  · intro other
    rw [ite_eq_right (fun h => other (by rw [h])), ite_eq_left (by omega)]
    exact skip _ in2
  intro is
  have is := (number_eq _ _ (by omega) (by decide)).mp is
  have six := identifier is
  rw [ite_eq_left is]
  have known := magic_word e.bytes six
  have small : Nat.ofBytes (e.bytes.take 4) < 2 ^ 32 := by
    have := ofBytes_bound (e.bytes.take 4)
    rw [show (e.bytes.take 4).length = 4 by simp; omega] at this
    exact this
  refine Block.load_dword_step 0 (code 6 (by decide)) in2.input_first (by omega) (by omega)
    ((congrArg (· + 0#64) rsi).trans (congrArg (e.input + ·) (by decide))) ?_
  rw [List.drop_zero, dword_nat _ (by simp; omega)]
  have in3 := in2.set (r := .rax) (.ofNat 64 (Nat.ofBytes (e.bytes.take 4))) (callee_set _ _ rfl)
  refine cmp_const_step (f := f2) (code 7 (by decide)) (w := .ofNat 64 (Nat.ofBytes (e.bytes.take 4))) rfl rfl ?_
  intro f3 h3 _
  replace h3 : f3.zf = decide (BitVec.ofNat 64 (Nat.ofBytes (e.bytes.take 4)) = BitVec.ofNat 64 0x50614e73) := h3
  have in4 := in3.regs_changed _ f3 rfl
  refine jnz_step 201 (code 8 (by decide)) rejected_label h3 ?_ ?_
  · intro wrong
    rw [ite_eq_right (fun h => wrong (by rw [(known.mp h).1]))]
    exact rejected_exec e s O _ _ _ _ in4 (Untouched.refl _ _)
  intro first
  have first := (number_eq _ _ (by omega) (by decide)).mp first
  refine load_byte_step 4 (code 9 (by decide)) in4.input_first (by omega) (by omega) (congrArg (· + 4#64) rsi) ?_
  have b4 := (e.bytes[4]'(by omega)).toNat_lt
  refine cmp_const_step (code 10 (by decide)) (w := .ofNat 64 (e.bytes[4]'(by omega)).toNat) rfl rfl ?_
  intro f4 h4 _
  replace h4 : f4.zf = decide (BitVec.ofNat 64 (e.bytes[4]'(by omega)).toNat = BitVec.ofNat 64 0x70) := h4
  have in5 := in4.regs_changed (Reg64s.set64 _ .rax (.ofNat 64 (e.bytes[4]'(by omega)).toNat)) f4 (callee_set _ _ rfl)
  refine jnz_step 201 (code 11 (by decide)) rejected_label h4 ?_ ?_
  · intro wrong
    rw [ite_eq_right (fun h => wrong (by rw [(known.mp h).2.1]))]
    exact rejected_exec e s O _ _ _ _ in5 (Untouched.refl _ _)
  intro second
  have second := (number_eq _ _ (by omega) (by decide)).mp second
  refine load_byte_step 5 (code 12 (by decide)) in5.input_first (by omega) (by omega) (congrArg (· + 5#64) rsi) ?_
  have b5 := (e.bytes[5]'(by omega)).toNat_lt
  refine cmp_const_step (code 13 (by decide)) (w := .ofNat 64 (e.bytes[5]'(by omega)).toNat) rfl rfl ?_
  intro f5 h5 _
  replace h5 : f5.zf = decide (BitVec.ofNat 64 (e.bytes[5]'(by omega)).toNat = BitVec.ofNat 64 0x59) := h5
  have in6 := in5.regs_changed (Reg64s.set64 _ .rax (.ofNat 64 (e.bytes[5]'(by omega)).toNat)) f5 (callee_set _ _ rfl)
  refine jnz_step 201 (code 14 (by decide)) rejected_label h5 ?_ ?_
  · intro wrong
    rw [ite_eq_right (fun h => wrong (by rw [(known.mp h).2.2]))]
    exact rejected_exec e s O _ _ _ _ in6 (Untouched.refl _ _)
  intro third
  have third := (number_eq _ _ (by omega) (by decide)).mp third
  rw [ite_eq_left (known.mpr ⟨first, second, third⟩)]
  refine jump_step 182 (code 15 (by decide)) next_label ?_
  exact skip _ in6

end
end SnappyAsm.X64.Receive
