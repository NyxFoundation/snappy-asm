import SnappyAsm.X64.Receive.Body

/-! # The program does one step

For every valid state, unit of input and output, the program answers as `Spec.Receive.step` does. -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive SnappyAsm.Spec Std.ExtHashMap
open Frame

/-! ## The context in two parts -/

theorem qword_take (C : List UInt8) (j : Nat) (hj : j < 12) : qwordAt (C.take 96) j = qwordAt C j := by
  have : ((C.take 96).drop (8 * j)).take 8 = (C.drop (8 * j)).take 8 := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [qwordAt, qwordAt, this]

theorem qword_front (H D : List UInt8) (h : H.length = 96) (j : Nat) (hj : j < 12) :
    qwordAt (H ++ D) j = qwordAt H j := by
  have := qword_take (H ++ D) j hj
  rw [List.take_left' h] at this
  exact this.symm

theorem encodes_of (C C' : List UInt8) (s : State) (same : ∀ j < 12, qwordAt C' j = qwordAt C j)
    (h : Encodes C s) : Encodes C' s :=
  ⟨(same 0 (by decide)).trans h.1, ⟨(same 1 (by decide)).trans h.2.cap, (same 2 (by decide)).trans h.2.declared,
    (same 3 (by decide)).trans h.2.index, (same 4 (by decide)).trans h.2.produced,
    (same 5 (by decide)).trans h.2.total, (same 6 (by decide)).trans h.2.kind⟩⟩

theorem answers_of (C C' O O' : List UInt8) (s : State) (reply : Reply) (v : BitVec 64)
    (same : ∀ j < 12, qwordAt C' j = qwordAt C j) (h : Answers s O reply v C O') : Answers s O reply v C' O' := by
  cases reply with
  | input next need bytes =>
    exact ⟨h.1, encodes_of C C' next same h.2.1, (same 7 (by decide)).trans h.2.2.1, h.2.2.2⟩
  | room need => exact ⟨h.1, encodes_of C C' s same h.2.1, (same 7 (by decide)).trans h.2.2.1, h.2.2.2⟩
  | done next bytes => exact ⟨h.1, (same 4 (by decide)).trans h.2.1, h.2.2⟩
  | rejected => exact h

theorem below (r : BitVec 64) : r - 16#64 + .ofNat 64 8 = r - 8#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

theorem below_twice (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- The sixteen bytes the step uses below its return address. -/
theorem reserve_split (r : BitVec 64) :
    Reserve 16 r = Owned 8 (r - 8#64 - 8#64) ⋆ Owned 8 (r - 8#64) := by
  have h := Owned.split 8 8 (r - 16#64) (by decide)
  rw [below] at h
  rw [below_twice]
  exact h

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The registers while the step runs. -/
def running (g : Reg64s) (p : BitVec 64) : Reg64s := (g.set64 .rsp (g.rsp.toBitVec - 8#64)).set64 .rbx p

/-- Everything of the caller that the step only carries. -/
def environment (C B : List UInt8) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (t : MachineData) : Env where
  context := p
  input := qwordAt C 8
  output := qwordAt C 10
  bytes := B
  regs := running t.regs p
  rest := Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (table exe ⋆
    (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8#64)) ⋆
      (RetCell ra t.regs.rsp.toBitVec ⋆ R)))

/-- Saves RBX and goes where the phase says. -/
theorem entry_exec (C B O : List UInt8) (s : State) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (t : MachineData) (hC : C.length = 352) (encodes : Encodes C s) (valid : Valid s B.length)
    (hB : B.length = (qwordAt C 9).toNat) (hO : O.length = (qwordAt C 11).toNat)
    (capacity : s.produced ≤ O.length)
    (call : SysV.Call 16 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 8)) ⋆ (Eq (O.At (qwordAt C 10)) ⋆
      (table exe ⋆ R)))) ra t) (rdi : t.regs.rdi.toBitVec = p) :
    Eventually (step1 exe) (Answered (environment C B p ra R t) s O (step s B O.length)) ⟨t, (exe).addrOf 0⟩ := by
  obtain ⟨aligned, df, memory⟩ := call
  have code := entry_here
  have room : O.length < 2 ^ 64 := by rw [hO]; exact BitVec.isLt _
  have size : B.length < 2 ^ 64 := by rw [hB]; exact BitVec.isLt _
  have split : Eq (C.At p) = Eq ((C.take 96).At p) ⋆ Eq ((C.drop 96).At (p + 96#64)) := by
    have h := Mem.At_append_sep (C.take 96) (C.drop 96) p (by simp; omega)
    rw [List.take_append_drop, show (C.take 96).length = 96 by simp; omega] at h
    exact h
  rw [reserve_split, split] at memory
  refine label_step code.head ?_
  refine push_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) (R := RetCell ra t.regs.rsp.toBitVec ⋆
    (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (Eq ((C.take 96).At p) ⋆ (Eq ((C.drop 96).At (p + 96#64)) ⋆
      (Eq (B.At (qwordAt C 8)) ⋆ (Eq (O.At (qwordAt C 10)) ⋆ (table exe ⋆ R))))))) code.tail.head ?_ ?_
  · refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P t.dmem) ?_) memory
    change _ = Owned 8 (t.regs.rsp.toBitVec - 8#64) ⋆ _
    ac_rfl
  intro m pushed
  refine move_step code.tail.tail.head (v := p) rdi ?_
  have inside : Inside (environment C B p ra R t) (stateOf t (running t.regs p) t.status m) (C.take 96) (C.drop 96) O := by
    refine ⟨rfl, rfl, df, by simp; omega, by simp; omega, size, room, qword_take C 8 (by decide), ?_,
      qword_take C 10 (by decide), ?_, ?_⟩
    · rw [qword_take C 9 (by decide)]
      change _ = BitVec.ofNat 64 B.length
      rw [hB, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [qword_take C 11 (by decide), hO, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P m) ?_) pushed
      change Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8#64)) ⋆ _ =
        Eq ((C.take 96).At p) ⋆ (Eq ((C.drop 96).At (p + 96#64)) ⋆ (Eq (B.At (qwordAt C 8)) ⋆
          (Eq (O.At (qwordAt C 10)) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (table exe ⋆
            (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8#64)) ⋆
              (RetCell ra t.regs.rsp.toBitVec ⋆ R)))))))
      ac_rfl
  have stack : Stacked (environment C B p ra R t) (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At
      (t.regs.rsp.toBitVec - 8#64)) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R)) := by
    refine ⟨rfl, ?_⟩
    change (t.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    change t.regs.rsp.toBitVec.toNat % 16 = 8 at aligned
    rw [BitVec.toNat_sub]
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  have encodes' := encodes_of C (C.take 96) s (fun j hj => qword_take C j hj) encodes
  refine state_load 0 (by decide) inside code.tail.tail.tail.head rfl encodes'.1 ?_
  have in1 := inside.set (r := .rax) (phaseCode s.phase) (callee_set _ _ rfl)
  refine state_load 8 (by decide) in1 code.tail.tail.tail.tail.head rfl in1.word8 ?_
  have in2 := in1.set (r := .rsi) (qwordAt C 8) (callee_set _ _ rfl)
  refine cmp_const_step (f := t.status) (m := m) code.tail.tail.tail.tail.tail.head (w := phaseCode s.phase) rfl rfl ?_
  intro f zero carry
  have in3 := in2.regs_changed _ f rfl
  have phases : s.phase = .length ∨ s.phase = .header ∨ s.phase = .body := by cases s.phase <;> simp
  rcases phases with phase | phase | phase
  · rw [phase] at zero carry
    refine jz_step 44 code.tail.tail.tail.tail.tail.tail.head header_label zero (fun h => absurd h (by decide)) ?_
    intro _
    refine jae_step 94 code.tail.tail.tail.tail.tail.tail.tail.head body_label carry (fun h => absurd (by decide) h) ?_
    intro _
    exact length_exec (environment C B p ra R t) s O _ _ _ valid phase in3 encodes'.2 (by rfl)
  · rw [phase] at zero
    refine jz_step 44 code.tail.tail.tail.tail.tail.tail.head header_label zero ?_ (fun h => absurd rfl h)
    intro _
    exact header_exec (environment C B p ra R t) s O _ _ _ valid phase in3 encodes'.2 (by rfl)
  · rw [phase] at zero carry
    refine jz_step 44 code.tail.tail.tail.tail.tail.tail.head header_label zero (fun h => absurd h (by decide)) ?_
    intro _
    refine jae_step 94 code.tail.tail.tail.tail.tail.tail.tail.head body_label carry ?_ (fun h => absurd h (by decide))
    intro _
    exact body_exec (environment C B p ra R t) _ stack s O _ _ _ valid phase capacity encodes' in3 (by rfl)

/-- **The step, in the machine.** Called with a context that holds a valid state, the unit of input it
asks for and an output with at least the verified bytes, the program returns what `step` replies:
the state to go on with, the bytes it needs, and the new output behind the verified bytes. It uses
sixteen bytes of stack below the return address. Nothing else has changed but the context and the
output from the verified bytes to the end of the message. -/
theorem receiveStep_spec (C B O : List UInt8) (s : State) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hC : C.length = 352) (encodes : Encodes C s) (valid : Valid s B.length)
    (hB : B.length = (qwordAt C 9).toNat) (hO : O.length = (qwordAt C 11).toNat)
    (capacity : s.produced ≤ O.length) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun t => SysV.Call 16 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 8)) ⋆ (Eq (O.At (qwordAt C 10)) ⋆
        (Eq (Spec.Block.tagTableBytes.At ((exe).addrOf 1366).toBitVec) ⋆ R)))) ra t ∧ t.regs.rdi.toBitVec = p)
      (fun t u => ∃ C' O', C'.length = 352 ∧ Untouched s O O' ∧
        Answers s O (step s B O.length) u.regs.rax.toBitVec C' O' ∧
        SysV.Ret 16 (Eq (C'.At p) ⋆ (Eq (B.At (qwordAt C 8)) ⋆ (Eq (O'.At (qwordAt C 10)) ⋆
          (Eq (Spec.Block.tagTableBytes.At ((exe).addrOf 1366).toBitVec) ⋆ R)))) ra t u) := by
  rintro t ⟨call, rdi⟩
  refine eventually_trans _ _ _ _ (entry_exec C B O s p ra R t hC encodes valid hB hO capacity call rdi) ?_
  rintro ⟨u, pc⟩ ⟨rfl, H, D, O', inside, untouched, answers⟩
  dsimp only at inside answers
  have code : Here program 203 [mark "return", ins (.pop (.reg .rbx)), ins .ret] :=
    here_of (Here.of_eq (by decide +kernel)) (by decide)
  have sp : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 := inside.stack
  have keep : callee u.regs = callee (running t.regs p) := inside.regs
  have joined : Eq ((H ++ D).At p) = Eq (H.At p) ⋆ Eq (D.At (p + 96#64)) := by
    have h := Mem.At_append_sep H D p (by rw [inside.head, inside.scratch]; decide)
    rw [inside.head] at h
    exact h
  have memory := inside.memory
  refine label_step code.head ?_
  refine pop_step (s := u) (g := u.regs) (f := u.status) (m := u.dmem) (v := t.regs.rbx.toBitVec)
    (R := RetCell ra t.regs.rsp.toBitVec ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (Eq ((H ++ D).At p) ⋆
      (Eq (B.At (qwordAt C 8)) ⋆ (Eq (O'.At (qwordAt C 10)) ⋆ (table exe ⋆ R)))))) code.tail.head ?_ ?_
  · change u.dmem =⋆ Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At u.regs.rsp.toBitVec) ⋆ _
    rw [sp, joined]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P u.dmem) ?_) memory
    change Eq (H.At p) ⋆ (Eq (D.At (p + 96#64)) ⋆ (Eq (B.At (qwordAt C 8)) ⋆
      (Eq (O'.At (qwordAt C 10)) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (table exe ⋆
        (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8#64)) ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ R))))))) = _
    ac_rfl
  have back : u.regs.get64 .rsp + 8#64 = t.regs.rsp.toBitVec := by
    change u.regs.rsp.toBitVec + 8#64 = _
    rw [sp, BitVec.sub_add_cancel]
  rw [back]
  refine ret_step (g := (u.regs.set64 .rsp t.regs.rsp.toBitVec).set64 .rbx t.regs.rbx.toBitVec) (ra := ra)
    (R := Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8#64)) ⋆
      (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (Eq ((H ++ D).At p) ⋆ (Eq (B.At (qwordAt C 8)) ⋆
        (Eq (O'.At (qwordAt C 10)) ⋆ (table exe ⋆ R)))))) code.tail.tail.head ?_ ?_
  · change u.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ _
    rw [joined]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P u.dmem) ?_) memory
    change Eq (H.At p) ⋆ (Eq (D.At (p + 96#64)) ⋆ (Eq (B.At (qwordAt C 8)) ⋆
      (Eq (O'.At (qwordAt C 10)) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (table exe ⋆
        (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8#64)) ⋆
          (RetCell ra t.regs.rsp.toBitVec ⋆ R))))))) = _
    ac_rfl
  refine ⟨rfl, H ++ D, O', by rw [List.length_append, inside.head, inside.scratch], untouched,
    answers_of H (H ++ D) O O' s _ _ (fun j hj => qword_front H D inside.head j hj) answers, rfl, inside.df, ?_, ?_⟩
  · exact ⟨rfl, (congrArg Reg64s.rbp keep : _), (congrArg Reg64s.r12 keep : _), (congrArg Reg64s.r13 keep : _),
      (congrArg Reg64s.r14 keep : _), (congrArg Reg64s.r15 keep : _)⟩
  · change u.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 16 t.regs.rsp.toBitVec ⋆ _)
    have cell : u.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆
        (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8#64)) ⋆
          (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (Eq ((H ++ D).At p) ⋆ (Eq (B.At (qwordAt C 8)) ⋆
            (Eq (O'.At (qwordAt C 10)) ⋆ (table exe ⋆ R)))))) := by
      rw [joined]
      refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P u.dmem) ?_) memory
      change Eq (H.At p) ⋆ (Eq (D.At (p + 96#64)) ⋆ (Eq (B.At (qwordAt C 8)) ⋆
        (Eq (O'.At (qwordAt C 10)) ⋆ (Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆ (table exe ⋆
          (Eq ((Int.toBytes 8 t.regs.rbx.toBitVec.toInt).At (t.regs.rsp.toBitVec - 8#64)) ⋆
            (RetCell ra t.regs.rsp.toBitVec ⋆ R))))))) = _
      ac_rfl
    have owned := Owned.intro (swap (Owned.intro cell (Int.toBytes_length _ _))) (Int.toBytes_length _ _)
    rw [reserve_split]
    refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P u.dmem) ?_) owned
    change _ = Owned 8 t.regs.rsp.toBitVec ⋆ ((Owned 8 (t.regs.rsp.toBitVec - 8#64 - 8#64) ⋆
      Owned 8 (t.regs.rsp.toBitVec - 8#64)) ⋆ (Eq ((H ++ D).At p) ⋆ (Eq (B.At (qwordAt C 8)) ⋆
        (Eq (O'.At (qwordAt C 10)) ⋆ (table exe ⋆ R)))))
    ac_rfl

end
end SnappyAsm.X64.Receive
