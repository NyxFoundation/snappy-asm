import SnappyAsm.X64.Receive.Length

/-! # The header of a frame -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive SnappyAsm.Spec Std.ExtHashMap
open Frame

/-! ## The four bytes -/

theorem readU24_nat (a b c : UInt8) :
    (readU24 a b c).toNat = a.toNat + 256 * (b.toNat + 256 * c.toNat) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  simp only [readU24, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_append,
    UInt8.toNat_toBitVec]
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem dword_nat (bytes : List UInt8) (h : bytes.length = 4) :
    ((BitVec.ofInt 32 (Int.ofBytes bytes)).zeroExtend 64) = .ofNat 64 (Nat.ofBytes bytes) := by
  have bound := ofBytes_bound bytes
  rw [h] at bound
  apply BitVec.eq_of_toNat_eq
  rw [int_ofBytes_nat, BitVec.ofInt_natCast, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : Nat.ofBytes bytes < 2 ^ 32)]

theorem header_word (k a b c : UInt8) :
    Nat.ofBytes [k, a, b, c] = k.toNat + 256 * (readU24 a b c).toNat := by
  simp only [Nat.ofBytes_cons, readU24_nat, show Nat.ofBytes [] = 0 from rfl]
  omega

theorem header_kind (k : UInt8) (n : Nat) (h : k.toNat + 256 * n < 2 ^ 64) :
    ((BitVec.ofNat 64 (k.toNat + 256 * n)).setWidth 8).zeroExtend 64 = .ofNat 64 k.toNat := by
  have := k.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_small _ h,
    toNat_small _ (by omega)]
  omega

theorem header_size (k : UInt8) (n : Nat) (h : k.toNat + 256 * n < 2 ^ 64) :
    BitVec.ofNat 64 (k.toNat + 256 * n) >>> 8 = .ofNat 64 n := by
  have := k.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_small _ h, toNat_small _ (by omega), Nat.shiftRight_eq_div_pow]
  omega

theorem number_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_small _ ha, toNat_small _ hb] at this
  · intro h; rw [h]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64}
local notation "exe" => Kraken.Program.toExecutable P

/-- `subq %b, %a`, with the borrow. -/
theorem sub_borrow_step {a b : Reg64}
    (hd : P[i]? = some (ins (.sub (.reg (.low a .W64)) (.reg (.low b .W64)))))
    {v w : BitVec 64} (hv : g.get64 a = v) (hw : g.get64 b = w)
    (h : ∀ f' : StatusFlags, f'.cf = decide (v.toNat < w.toNat) →
      Eventually (step1 exe) post ⟨stateOf s (g.set64 a (v - w)) f' m, (exe).addrOf (i + 1)⟩) :
    Eventually (step1 exe) post ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv hw
  refine step_at hd ?_
  rw [← get_low, ← get_low] at h
  exact h _ (cf_sub _ _)
end

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The three last parts of `headerStep`, from the back. -/
def acceptedReply (s : State) (kind size : Nat) : Reply :=
  let after := { s with total := s.total + 4 + size, kind := kind, phase := Phase.body }
  if size = 0 then next after [] else .input after size []

def kindReply (s : State) (kind size : Nat) : Reply :=
  if (kind ≤ 1 ∧ size < 4) ∨ (1 < kind ∧ kind < 128) ∨ (kind = 255 ∧ size ≠ 6) then .rejected
  else acceptedReply s kind size

def sizedReply (s : State) (kind size : Nat) : Reply :=
  if maxBody < size ∨ limit s.declared < s.total + 4 + size then .rejected else kindReply s kind size

theorem header_replies (s : State) (kind size : Nat) :
    headerStep s kind size = if s.total = 0 ∧ kind ≠ 255 then .rejected else sizedReply s kind size := rfl

/-- An accepted header is stored, and its body wanted if it has one. -/
theorem accepted_exec (e : Env) (s : State) (O : List UInt8) (t : MachineData) (H D : List UInt8)
    (kind size : Nat) (fields : Fields H s) (inside : Inside e t H D O)
    (produced : s.produced < 2 ^ 64) (declared : s.declared < 2 ^ 64) (small : size < 2 ^ 64)
    (r8 : t.regs.r8.toBitVec = .ofNat 64 (s.total + 4 + size))
    (rcx : t.regs.rcx.toBitVec = .ofNat 64 kind) (rdx : t.regs.rdx.toBitVec = .ofNat 64 size) :
    Eventually (step1 exe) (Answered e s O
      (acceptedReply s kind size)) ⟨t, (exe).addrOf 84⟩ := by
  have code : Here program 84 (headerCode.drop 40) := by
    intro j hj
    rw [show 84 + j = 44 + (40 + j) by omega, header_here (40 + j) (by simp at hj; omega), List.getElem?_drop]
  refine label_step code.head ?_
  refine state_store 5 (by decide) (inside.regs_changed t.regs t.status rfl) code.tail.head rfl r8 ?_
  intro m1 in1
  refine state_store 6 (by decide) in1 code.tail.tail.head rfl rcx ?_
  intro m2 in2
  have fields2 := (fields.set_total inside.head (s.total + 4 + size)).set_kind in1.head kind
  refine test_step (s := t) (g := t.regs) (f := t.status) (m := m2) code.tail.tail.tail.head rdx ?_
  intro f hz
  replace hz : f.zf = decide (BitVec.ofNat 64 size = BitVec.ofNat 64 0) := hz
  unfold acceptedReply
  dsimp only
  refine jz_step 182 code.tail.tail.tail.tail.head next_label hz ?_ ?_
  · intro empty
    rw [ite_eq_left ((number_eq _ _ small (by decide)).mp empty)]
    exact next_exec e s _ O [] _ _ _ _ (in2.regs_changed t.regs f rfl) ⟨fields2.cap, fields2.declared,
      fields2.index, fields2.produced, fields2.total, fields2.kind⟩ produced declared (Untouched.refl _ _)
      (written_empty _ _)
  · intro some
    rw [ite_eq_right (fun h => some ((number_eq _ _ small (by decide)).mpr h))]
    refine set_const code.tail.tail.tail.tail.tail.head rfl ?_
    refine state_store 0 (by decide) (in2.regs_changed _ f rfl) code.tail.tail.tail.tail.tail.tail.head rfl rfl ?_
    intro m3 in3
    refine state_store 7 (by decide) in3 code.tail.tail.tail.tail.tail.tail.tail.head rfl (v := .ofNat 64 size) rdx ?_
    intro m4 in4
    refine set_const code.tail.tail.tail.tail.tail.tail.tail.tail.head rfl ?_
    refine Block.jump_whole 203 code.tail.tail.tail.tail.tail.tail.tail.tail.tail.head return_label ?_
    have words := want_words (phase := .body) (need := size) in2.head fields2
    exact Eventually.done _ ⟨rfl, _, _, _, in4.set (r := .rax) _ rfl, Untouched.refl _ _, rfl, words.1,
      words.2, written_empty _ _⟩

set_option maxHeartbeats 2000000 in
/-- Which kinds there are, and how long their bodies are. -/
theorem kinds_exec (e : Env) (s : State) (O : List UInt8) (t : MachineData) (H D : List UInt8)
    (kind size : Nat) (fields : Fields H s) (inside : Inside e t H D O)
    (produced : s.produced < 2 ^ 64) (declared : s.declared < 2 ^ 64) (small : size < 2 ^ 64)
    (byte : kind < 256)
    (r8 : t.regs.r8.toBitVec = .ofNat 64 (s.total + 4 + size))
    (rcx : t.regs.rcx.toBitVec = .ofNat 64 kind) (rdx : t.regs.rdx.toBitVec = .ofNat 64 size) :
    Eventually (step1 exe) (Answered e s O
      (kindReply s kind size)) ⟨t, (exe).addrOf 71⟩ := by
  have code : Here program 71 (headerCode.drop 27) := by
    intro j hj
    rw [show 71 + j = 44 + (27 + j) by omega, header_here (27 + j) (by simp at hj; omega), List.getElem?_drop]
  have reject (f : StatusFlags)
      (bad : (kind ≤ 1 ∧ size < 4) ∨ (1 < kind ∧ kind < 128) ∨ (kind = 255 ∧ size ≠ 6)) :
      Eventually (step1 exe) (Answered e s O (kindReply s kind size))
        ⟨stateOf t t.regs f t.dmem, (exe).addrOf 201⟩ := by
    rw [kindReply, ite_eq_left bad]
    exact rejected_exec e s O _ _ _ _ (inside.regs_changed _ f rfl) (Untouched.refl _ _)
  have accept (f : StatusFlags)
      (fine : ¬ ((kind ≤ 1 ∧ size < 4) ∨ (1 < kind ∧ kind < 128) ∨ (kind = 255 ∧ size ≠ 6))) :
      Eventually (step1 exe) (Answered e s O (kindReply s kind size))
        ⟨stateOf t t.regs f t.dmem, (exe).addrOf 84⟩ := by
    rw [kindReply, ite_eq_right fine]
    exact accepted_exec e s O _ H D kind size fields (inside.regs_changed _ f rfl) produced declared small r8 rcx rdx
  refine label_step code.head ?_
  refine cmp_const_step code.tail.head rcx rfl ?_
  intro f1 _ h1
  rw [toNat_small _ (by omega)] at h1
  refine jae_step 77 code.tail.tail.head other_label h1 ?_ ?_
  · intro big
    change ¬ kind < 2 at big
    have code : Here program 77 (headerCode.drop 33) := by
      intro j hj
      rw [show 77 + j = 44 + (33 + j) by omega, header_here (33 + j) (by simp at hj; omega), List.getElem?_drop]
    refine label_step code.head ?_
    refine cmp_const_step code.tail.head rcx rfl ?_
    intro f2 _ h2
    rw [toNat_small _ (by omega)] at h2
    refine jb_step 201 code.tail.tail.head rejected_label h2 ?_ ?_
    · intro low
      change kind < 128 at low
      exact reject f2 (.inr (.inl ⟨by omega, low⟩))
    intro high
    change ¬ kind < 128 at high
    refine cmp_const_step code.tail.tail.tail.head rcx rfl ?_
    intro f3 h3 _
    replace h3 : f3.zf = decide (BitVec.ofNat 64 kind = BitVec.ofNat 64 255) := h3
    refine jnz_step 84 code.tail.tail.tail.tail.head accepted_label h3 ?_ ?_
    · intro other
      exact accept f3 (by
        have : kind ≠ 255 := fun h => other ((number_eq _ _ (by omega) (by decide)).mpr h)
        omega)
    intro identifier
    have identifier := (number_eq _ _ (by omega) (by decide)).mp identifier
    refine cmp_const_step code.tail.tail.tail.tail.tail.head rdx rfl ?_
    intro f4 h4 _
    replace h4 : f4.zf = decide (BitVec.ofNat 64 size = BitVec.ofNat 64 6) := h4
    refine jnz_step 201 code.tail.tail.tail.tail.tail.tail.head rejected_label h4 ?_ ?_
    · intro wrong
      exact reject f4 (.inr (.inr ⟨identifier, fun h => wrong ((number_eq _ _ small (by decide)).mpr h)⟩))
    · intro six
      have six := (number_eq _ _ small (by decide)).mp six
      exact accept f4 (by omega)
  · intro data
    change kind < 2 at data
    refine cmp_const_step code.tail.tail.tail.head rdx rfl ?_
    intro f2 _ h2
    rw [toNat_small _ small] at h2
    refine jb_step 201 code.tail.tail.tail.tail.head rejected_label h2 ?_ ?_
    · intro few
      change size < 4 at few
      exact reject f2 (.inl ⟨by omega, few⟩)
    · intro enough
      change ¬ size < 4 at enough
      refine jump_step 84 code.tail.tail.tail.tail.tail.head accepted_label ?_
      exact accept f2 (by omega)

set_option maxHeartbeats 2000000 in
/-- The size of the body, and of all frames with it. -/
theorem sized_exec (e : Env) (s : State) (O : List UInt8) (t : MachineData) (H D : List UInt8)
    (kind size : Nat) (fields : Fields H s) (inside : Inside e t H D O)
    (produced : s.produced < 2 ^ 64) (declared : s.declared < 2 ^ 63) (small : size < 2 ^ 64)
    (total : s.total ≤ limit s.declared) (byte : kind < 256)
    (r8 : t.regs.r8.toBitVec = .ofNat 64 s.total)
    (rcx : t.regs.rcx.toBitVec = .ofNat 64 kind) (rdx : t.regs.rdx.toBitVec = .ofNat 64 size) :
    Eventually (step1 exe) (Answered e s O
      (sizedReply s kind size)) ⟨t, (exe).addrOf 54⟩ := by
  have code : Here program 54 (headerCode.drop 10) := by
    intro j hj
    rw [show 54 + j = 44 + (10 + j) by omega, header_here (10 + j) (by simp at hj; omega), List.getElem?_drop]
  unfold limit at total
  refine label_step code.head ?_
  refine cmp_const_step code.tail.head rdx rfl ?_
  intro f1 _ h1
  rw [toNat_small _ small] at h1
  refine jae_step 201 code.tail.tail.head rejected_label h1 ?_ ?_
  · intro big
    change ¬ size < 76491 at big
    rw [sizedReply, ite_eq_left (.inl (by unfold maxBody; omega))]
    exact rejected_exec e s O _ _ _ _ (inside.regs_changed _ f1 rfl) (Untouched.refl _ _)
  intro fits
  change size < 76491 at fits
  refine add_const_step code.tail.tail.tail.head (w := .ofNat 64 (s.total + 4))
    (by change t.regs.r8.toBitVec + 4#64 = _; rw [r8]; exact (BitVec.ofNat_add _ _).symm) ?_
  intro f2
  refine add_step code.tail.tail.tail.tail.head (v := .ofNat 64 (s.total + 4 + size))
    (by change BitVec.ofNat 64 (s.total + 4) + t.regs.rdx.toBitVec = _; rw [rdx]; exact (BitVec.ofNat_add _ _).symm) ?_
  intro f3
  refine state_load 2 (by decide) (inside.regs_changed _ f3 rfl) code.tail.tail.tail.tail.tail.head rfl
    fields.declared ?_
  refine move_step code.tail.tail.tail.tail.tail.tail.head (v := .ofNat 64 (s.total + 4 + size)) rfl ?_
  refine move_step code.tail.tail.tail.tail.tail.tail.tail.head (v := .ofNat 64 s.declared) rfl ?_
  refine add_const_step code.tail.tail.tail.tail.tail.tail.tail.tail.head (w := .ofNat 64 (s.declared + 1024))
    (BitVec.ofNat_add _ _).symm ?_
  intro f4
  refine sub_borrow_step code.tail.tail.tail.tail.tail.tail.tail.tail.tail.head
    (v := .ofNat 64 (s.total + 4 + size)) (w := .ofNat 64 (s.declared + 1024)) rfl rfl ?_
  intro f5 h5
  rw [toNat_small _ (by omega), toNat_small _ (by omega)] at h5
  have go (g : Reg64s) (f : StatusFlags) (within : s.total + 4 + size ≤ limit s.declared)
      (keep : callee g = callee t.regs) (r8 : g.r8.toBitVec = .ofNat 64 (s.total + 4 + size))
      (c : g.rcx = t.regs.rcx) (d : g.rdx = t.regs.rdx) :
      Eventually (step1 exe) (Answered e s O (sizedReply s kind size))
        ⟨stateOf t g f t.dmem, (exe).addrOf 71⟩ := by
    rw [sizedReply, ite_eq_right (by unfold maxBody; omega)]
    exact kinds_exec e s O _ H D kind size fields (inside.regs_changed g f keep) produced (by omega) small byte
      r8 ((congrArg UInt64.toBitVec c).trans rcx) ((congrArg UInt64.toBitVec d).trans rdx)
  refine jb_step 71 code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.head within_label h5 ?_ ?_
  · intro less
    exact go _ f5 (by unfold limit; omega) (by lost_only) (by simp only [Reg64s.set64]) (by simp only [Reg64s.set64]) (by simp only [Reg64s.set64])
  intro more
  have tail := code.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail
  obtain ⟨x, hx⟩ : ∃ x, s.total + 4 + size = s.declared + 1024 + x := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  have excess : BitVec.ofNat 64 (s.total + 4 + size) - .ofNat 64 (s.declared + 1024) = .ofNat 64 x := by
    rw [hx, Nat.add_comm _ x, BitVec.ofNat_add, BitVec.add_sub_cancel]
  rw [excess]
  refine move_step tail.head (v := .ofNat 64 x) rfl ?_
  refine add_step tail.tail.head (v := .ofNat 64 (x + x)) (BitVec.ofNat_add _ _).symm ?_
  intro f6
  refine add_step tail.tail.tail.head (v := .ofNat 64 (x + x + x)) (BitVec.ofNat_add _ _).symm ?_
  intro f7
  refine add_step tail.tail.tail.tail.head (v := .ofNat 64 (x + x + x + (x + x + x))) (BitVec.ofNat_add _ _).symm ?_
  intro f8
  refine cmp_step tail.tail.tail.tail.tail.head (v := .ofNat 64 s.declared) (w := .ofNat 64 (x + x + x + (x + x + x)))
    rfl rfl ?_
  intro f9 _ h9
  rw [toNat_small _ (by omega), toNat_small _ (by omega)] at h9
  refine jb_step 201 tail.tail.tail.tail.tail.tail.head rejected_label h9 ?_ ?_
  · intro over
    rw [sizedReply, ite_eq_left (.inr (by unfold limit; omega))]
    exact rejected_exec e s O _ _ _ _ (inside.regs_changed _ f9 (by lost_only)) (Untouched.refl _ _)
  · intro fine
    exact go _ f9 (by unfold limit; omega) (by lost_only) (by simp only [Reg64s.set64]) (by simp only [Reg64s.set64]) (by simp only [Reg64s.set64])

set_option maxHeartbeats 2000000 in
theorem header_exec (e : Env) (s : State) (O : List UInt8) (t : MachineData) (H D : List UInt8)
    (valid : Valid s e.bytes.length) (phase : s.phase = .header) (inside : Inside e t H D O)
    (fields : Fields H s) (rsi : t.regs.rsi.toBitVec = e.input) :
    Eventually (step1 exe) (Answered e s O (step s e.bytes O.length)) ⟨t, (exe).addrOf 44⟩ := by
  obtain ⟨cap, room, shape⟩ := valid
  rw [phase] at shape
  obtain ⟨four, fits, total⟩ := shape
  obtain ⟨k, a, b, c, hb⟩ : ∃ k a b c, e.bytes = [k, a, b, c] := by
    match h : e.bytes, four with
    | [k, a, b, c], _ => exact ⟨k, a, b, c, rfl⟩
  have reply : step s e.bytes O.length = headerStep s k.toNat (readU24 a b c).toNat := by
    unfold step; rw [phase, hb]
  rw [reply]
  have byte := k.toNat_lt
  have size := readU24_bound a b c
  generalize hn : (readU24 a b c).toNat = n at size
  have word : ((BitVec.ofInt 32 (Int.ofBytes ((e.bytes.drop 0).take 4))).zeroExtend 64) =
      .ofNat 64 (k.toNat + 256 * n) := by
    rw [hb, ← hn, ← header_word]
    exact dword_nat _ rfl
  have totals : s.total < 2 ^ 64 := by unfold limit at total; omega
  have code := header_here
  refine label_step code.head ?_
  refine Block.load_dword_step 0 code.tail.head inside.input_first (by omega) (by omega)
    (by change t.regs.rsi.toBitVec + 0#64 = _; rw [rsi]) ?_
  rw [word]
  refine movzx_al_step code.tail.tail.head ?_
  rw [show ((t.regs.set64 .rax (.ofNat 64 (k.toNat + 256 * n))).get64 .rax) = .ofNat 64 (k.toNat + 256 * n) from rfl,
    header_kind k n (by omega)]
  refine move_step code.tail.tail.tail.head (v := .ofNat 64 (k.toNat + 256 * n)) rfl ?_
  refine shr8_step code.tail.tail.tail.tail.head ?_
  intro f1
  rw [get64_set64_self, header_size k n (by omega)]
  refine state_load 5 (by decide) (inside.regs_changed _ f1 rfl) code.tail.tail.tail.tail.tail.head rfl
    fields.total ?_
  refine test_step code.tail.tail.tail.tail.tail.tail.head (v := .ofNat 64 s.total) rfl ?_
  intro f2 h2
  replace h2 : f2.zf = decide (BitVec.ofNat 64 s.total = BitVec.ofNat 64 0) := h2
  rw [header_replies]
  have go (f : StatusFlags) (fine : ¬ (s.total = 0 ∧ k.toNat ≠ 255)) :
      Eventually (step1 exe) (Answered e s O
        (if s.total = 0 ∧ k.toNat ≠ 255 then .rejected else sizedReply s k.toNat n))
        ⟨stateOf t ((((t.regs.set64 .rax (.ofNat 64 (k.toNat + 256 * n))).set64 .rcx
          (.ofNat 64 k.toNat)).set64 .rdx (.ofNat 64 n)).set64 .r8 (.ofNat 64 s.total)) f t.dmem,
          (exe).addrOf 54⟩ := by
    rw [ite_eq_right fine]
    exact sized_exec e s O _ H D k.toNat n fields (inside.regs_changed _ f rfl) (by omega) (by omega)
      (by omega) total byte rfl rfl rfl
  refine jnz_step 54 code.tail.tail.tail.tail.tail.tail.tail.head sized_label h2 ?_ ?_
  · intro later
    exact go f2 (fun h => later ((number_eq _ _ totals (by decide)).mpr h.1))
  intro first
  have first := (number_eq _ _ totals (by decide)).mp first
  refine cmp_const_step code.tail.tail.tail.tail.tail.tail.tail.tail.head (w := .ofNat 64 k.toNat) rfl rfl ?_
  intro f3 h3 _
  replace h3 : f3.zf = decide (BitVec.ofNat 64 k.toNat = BitVec.ofNat 64 255) := h3
  refine jnz_step 201 code.tail.tail.tail.tail.tail.tail.tail.tail.tail.head rejected_label h3 ?_ ?_
  · intro wrong
    rw [ite_eq_left ⟨first, fun h => wrong ((number_eq _ _ (by omega) (by decide)).mpr h)⟩]
    exact rejected_exec e s O _ _ _ _ (inside.regs_changed _ f3 rfl) (Untouched.refl _ _)
  · intro right
    have right := (number_eq _ _ (by omega) (by decide)).mp right
    exact go f3 (fun h => h.2 right)

end
end SnappyAsm.X64.Receive
