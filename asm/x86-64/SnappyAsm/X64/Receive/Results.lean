import SnappyAsm.X64.Receive.Layout
import SnappyAsm.X64.Receive.Model
import SnappyAsm.X64.Block.FastSteps

/-! # The results

Every way through the step ends at one place with the result in RAX (`Answered`). -/

namespace SnappyAsm.X64.Receive

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Receive Std.ExtHashMap
open Frame

/-- The registers a caller may lose, cleared. -/
def callee (g : Reg64s) : Reg64s :=
  { g with rax := 0, rcx := 0, rdx := 0, rsi := 0, rdi := 0, r8 := 0, r9 := 0, r10 := 0, r11 := 0 }

def lost : Reg64 → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r8 | .r9 | .r10 | .r11 => true
  | _ => false

theorem callee_set (g : Reg64s) {r : Reg64} (v : BitVec 64) (h : lost r = true) :
    callee (g.set64 r v) = callee g := by
  cases r <;> first | rfl | cases h

/-- Writes to lost registers, one after the other. -/
macro "lost_only" : tactic =>
  `(tactic| ((try dsimp only [stateOf]); (repeat rw [callee_set _ _ (by rfl)]); try with_reducible rfl))

/-- What does not change while the step runs: the addresses of the context, the input and the
output, the input, the registers a callee keeps, and the rest of memory. -/
structure Env where
  context : BitVec 64
  input : BitVec 64
  output : BitVec 64
  bytes : List UInt8
  regs : Reg64s
  rest : Mem 64 → Prop

/-- The step is running: RBX is the context. `H` is the first 96 bytes of the context, `D` the 256
for the programs it calls, `O` the output. -/
structure Inside (e : Env) (t : MachineData) (H D O : List UInt8) : Prop where
  regs : callee t.regs = callee e.regs
  rbx : e.regs.rbx.toBitVec = e.context
  df : t.df = false
  head : H.length = 96
  scratch : D.length = 256
  size : e.bytes.length < 2 ^ 64
  room : O.length < 2 ^ 64
  word8 : qwordAt H 8 = e.input
  word9 : qwordAt H 9 = .ofNat 64 e.bytes.length
  word10 : qwordAt H 10 = e.output
  word11 : qwordAt H 11 = .ofNat 64 O.length
  memory : t.dmem =⋆ Eq (H.At e.context) ⋆ (Eq (D.At (e.context + 96#64)) ⋆
    (Eq (e.bytes.At e.input) ⋆ (Eq (O.At e.output) ⋆ e.rest)))

theorem Inside.base {e : Env} {t : MachineData} {H D O : List UInt8} (h : Inside e t H D O) :
    t.regs.rbx.toBitVec = e.context := by
  have : (callee t.regs).rbx = (callee e.regs).rbx := congrArg Reg64s.rbx h.regs
  exact (congrArg UInt64.toBitVec this).trans h.rbx

/-- Other scratch registers and flags do not matter. -/
theorem Inside.regs_changed {e : Env} {t : MachineData} {H D O : List UInt8} (h : Inside e t H D O)
    (g : Reg64s) (f : StatusFlags) (hg : callee g = callee t.regs) :
    Inside e (stateOf t g f t.dmem) H D O :=
  ⟨hg.trans h.regs, h.rbx, h.df, h.head, h.scratch, h.size, h.room, h.word8, h.word9, h.word10,
    h.word11, h.memory⟩

/-- A word of the state is written. -/
theorem Inside.stored {e : Env} {t : MachineData} {H D O : List UInt8} (h : Inside e t H D O)
    (j : Nat) (v : BitVec 64) (hj : j < 8) (g : Reg64s) (f : StatusFlags) (m : Mem 64)
    (hg : callee g = callee t.regs)
    (hm : m =⋆ Eq ((setQword H j v).At e.context) ⋆ (Eq (D.At (e.context + 96#64)) ⋆
      (Eq (e.bytes.At e.input) ⋆ (Eq (O.At e.output) ⋆ e.rest)))) :
    Inside e (stateOf t g f m) (setQword H j v) D O := by
  have room : 8 * j + 8 ≤ H.length := by rw [h.head]; omega
  refine ⟨hg.trans h.regs, h.rbx, h.df, by rw [length_setQword v room]; exact h.head, h.scratch, h.size,
    h.room, ?_, ?_, ?_, ?_, hm⟩ <;> rw [qwordAt_setQword_ne v room (by omega)]
  · exact h.word8
  · exact h.word9
  · exact h.word10
  · exact h.word11

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

/-- The step has come to its end with a reply. -/
def Answered (e : Env) (s : State) (O : List UInt8) (reply : Reply) (st : MachineState) : Prop :=
  st.pc = (exe).addrOf 203 ∧ ∃ H D O', Inside e st.data H D O' ∧ Untouched s O O' ∧
    Answers s O reply st.data.regs.rax.toBitVec H O'

/-- The address of word `j` of the state. -/
theorem word_address (p : BitVec 64) (d : Int64) (j : Nat) (h : d.toBitVec = .ofNat 64 (8 * j)) :
    p + d.toBitVec = p + .ofNat 64 (8 * j) := by rw [h]

/-- `load r d` reads a word of the state. -/
theorem state_load {post : MachineState → Prop} {e : Env} {t : MachineData} {H D O : List UInt8} {i : Nat} {r : Reg64}
    {d : Int64} (j : Nat) (hj : j < 12) (inside : Inside e t H D O) (code : program[i]? = some (load r d))
    (hd : d.toBitVec = .ofNat 64 (8 * j)) {v : BitVec 64} (hv : qwordAt H j = v)
    (h : Eventually (step1 exe) post ⟨{ t with regs := t.regs.set64 r v }, (exe).addrOf (i + 1)⟩) :
    Eventually (step1 exe) post ⟨t, (exe).addrOf i⟩ := by
  subst hv
  refine load_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) j code inside.memory
    (by rw [inside.head]; omega) (by rw [inside.head]; decide) ?_ h
  change t.regs.rbx.toBitVec + _ = _
  rw [inside.base, hd]

/-- `store d r` writes one. -/
theorem state_store {post : MachineState → Prop} {e : Env} {t : MachineData} {H D O : List UInt8} {i : Nat} {r : Reg64}
    {d : Int64} (j : Nat) (hj : j < 8) (inside : Inside e t H D O) (code : program[i]? = some (store d r))
    (hd : d.toBitVec = .ofNat 64 (8 * j)) {v : BitVec 64} (hv : t.regs.get64 r = v)
    (h : ∀ m, Inside e { t with dmem := m } (setQword H j v) D O →
      Eventually (step1 exe) post ⟨{ t with dmem := m }, (exe).addrOf (i + 1)⟩) :
    Eventually (step1 exe) post ⟨t, (exe).addrOf i⟩ := by
  refine store_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) j code inside.memory
    (by rw [inside.head]; omega) (by rw [inside.head]; decide) ?_ hv ?_
  · change t.regs.rbx.toBitVec + _ = _
    rw [inside.base, hd]
  · intro m hm
    exact h m (inside.stored j v hj t.regs t.status m rfl hm)

/-- `const r v`. -/
theorem set_const {post : MachineState → Prop} {t : MachineData} {i : Nat} {r : Reg64} {c : Int64}
    (code : program[i]? = some (const r c)) {v : BitVec 64} (hv : c.toBitVec = v)
    (h : Eventually (step1 exe) post ⟨{ t with regs := t.regs.set64 r v }, (exe).addrOf (i + 1)⟩) :
    Eventually (step1 exe) post ⟨t, (exe).addrOf i⟩ :=
  const_step (s := t) (g := t.regs) (f := t.status) (m := t.dmem) code hv h

theorem Inside.set {e : Env} {t : MachineData} {H D O : List UInt8} (h : Inside e t H D O) {r : Reg64}
    (v : BitVec 64) (hr : callee (t.regs.set64 r v) = callee t.regs) :
    Inside e { t with regs := t.regs.set64 r v } H D O :=
  h.regs_changed _ t.status hr

theorem written_empty (O : List UInt8) (n : Nat) : Written O n [] := rfl

/-- The state after `want`. -/
theorem want_words {H : List UInt8} {s : State} {need : Nat} {phase : Phase} (size : H.length = 96)
    (fields : Fields H s) :
    Encodes (setQword (setQword H 0 (phaseCode phase)) 7 (.ofNat 64 need)) { s with phase := phase } ∧
      qwordAt (setQword (setQword H 0 (phaseCode phase)) 7 (.ofNat 64 need)) 7 = .ofNat 64 need := by
  have l0 : 8 * 0 + 8 ≤ H.length := by omega
  have l7 : 8 * 7 + 8 ≤ (setQword H 0 (phaseCode phase)).length := by rw [length_setQword _ l0]; omega
  have other (j : Nat) (h0 : j ≠ 0) (h7 : j ≠ 7) :
      qwordAt (setQword (setQword H 0 (phaseCode phase)) 7 (.ofNat 64 need)) j = qwordAt H j := by
    rw [qwordAt_setQword_ne _ l7 h7, qwordAt_setQword_ne _ l0 h0]
  refine ⟨⟨by rw [qwordAt_setQword_ne _ l7 (by decide), qwordAt_setQword_self _ l0], ?_⟩,
    qwordAt_setQword_self _ l7⟩
  constructor <;> rw [other _ (by decide) (by decide)]
  · exact fields.cap
  · exact fields.declared
  · exact fields.index
  · exact fields.produced
  · exact fields.total
  · exact fields.kind

/-- `want`: the state for the next step, and the result for more input. -/
theorem want_exec (e : Env) (s s' : State) (O bytes : List UInt8) (phase : Phase) (need : Nat)
    (a b : Int64) (ha : a.toBitVec = phaseCode phase) (hb : b.toBitVec = .ofNat 64 need) (i : Nat)
    (code : Here program i (want a b)) (t : MachineData) (H D O' : List UInt8)
    (inside : Inside e t H D O') (fields : Fields H s') (untouched : Untouched s O O')
    (written : Written O' s.produced bytes) :
    Eventually (step1 exe) (Answered e s O (.input { s' with phase := phase } need bytes))
      ⟨t, (exe).addrOf i⟩ := by
  refine set_const code.head ha ?_
  refine state_store 0 (by decide) (inside.set (r := .rcx) _ rfl) code.tail.head rfl rfl ?_
  intro m1 in1
  refine set_const code.tail.tail.head hb ?_
  refine state_store 7 (by decide) (in1.set (r := .rcx) _ rfl) code.tail.tail.tail.head rfl rfl ?_
  intro m2 in2
  refine set_const code.tail.tail.tail.tail.head rfl ?_
  refine Block.jump_whole 203 code.tail.tail.tail.tail.tail.head return_label ?_
  have words := want_words (phase := phase) (need := need) inside.head fields
  exact Eventually.done _ ⟨rfl, _, _, _, in2.set (r := .rax) _ rfl, untouched, rfl, words.1, words.2, written⟩

theorem rejected_exec (e : Env) (s : State) (O : List UInt8) (t : MachineData) (H D O' : List UInt8)
    (inside : Inside e t H D O') (untouched : Untouched s O O') :
    Eventually (step1 exe) (Answered e s O .rejected) ⟨t, (exe).addrOf 201⟩ := by
  have code : Here program 201 [mark "rejected", const .rax 3] :=
    here_of (Here.of_eq (by decide +kernel)) (by decide)
  refine label_step code.head ?_
  refine const_step code.tail.head rfl ?_
  exact Eventually.done _ ⟨rfl, _, _, _, inside.regs_changed _ _ rfl, untouched, rfl⟩

/-- After a frame: the message is complete, or the next header is wanted. -/
theorem next_exec (e : Env) (s s' : State) (O bytes : List UInt8) (t : MachineData)
    (H D O' : List UInt8) (inside : Inside e t H D O') (fields : Fields H s')
    (small : s'.produced < 2 ^ 64) (size : s'.declared < 2 ^ 64) (untouched : Untouched s O O')
    (written : Written O' s.produced bytes) :
    Eventually (step1 exe) (Answered e s O (next s' bytes)) ⟨t, (exe).addrOf 182⟩ := by
  have code := results_here
  refine label_step code.left.left.head ?_
  refine state_load 4 (by decide) (inside.regs_changed t.regs t.status rfl) code.left.left.tail.head rfl
    fields.produced ?_
  refine state_load 2 (by decide) ((inside.regs_changed t.regs t.status rfl).set (r := .rax) _ rfl)
    code.left.left.tail.tail.head rfl fields.declared ?_
  refine cmp_step code.left.left.tail.tail.tail.head rfl rfl ?_
  intro f hz _
  have same : (BitVec.ofNat 64 s'.produced = BitVec.ofNat 64 s'.declared) ↔ s'.produced = s'.declared := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt size] at this
    · intro h; rw [h]
  refine jz_step 193 code.left.left.tail.tail.tail.tail.head done_label hz ?_ ?_
  · intro full
    rw [next, ite_eq_left (same.mp full)]
    have last : Here program 193 [mark "done", const .rax 0, jump "return"] :=
      here_of (Here.of_eq (by decide +kernel)) (by decide)
    refine label_step last.head ?_
    refine const_step last.tail.head rfl ?_
    refine jump_step 203 last.tail.tail.head return_label ?_
    exact Eventually.done _ ⟨rfl, _, _, _, inside.regs_changed _ _ rfl, untouched, rfl, fields.produced, written⟩
  · intro more
    rw [next, ite_eq_right (fun h => more (same.mpr h))]
    exact want_exec e s s' O bytes .header 4 1 4 rfl rfl _ code.left.right _ _ _ _
      (inside.regs_changed _ f rfl) fields untouched written

end
end SnappyAsm.X64.Receive
