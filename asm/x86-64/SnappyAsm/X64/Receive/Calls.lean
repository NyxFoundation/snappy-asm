import SnappyAsm.X64.Receive.Correctness

/-! # One call after the other

The premises of `receiveStep_spec` hold for the first call of a message, and after an answer that asks
for more they hold for the next one. In between the caller writes words 8 to 11 of the context. -/

namespace SnappyAsm.X64.Receive

open SnappyAsm.Spec.Receive

/-- The state is in words 0 to 6. What the caller writes behind them does not matter. -/
theorem encodes_same {C C' : List UInt8} {s : State} (same : ∀ j < 8, qwordAt C' j = qwordAt C j)
    (encodes : Encodes C s) : Encodes C' s :=
  ⟨(same 0 (by decide)).trans encodes.1, ⟨(same 1 (by decide)).trans encodes.2.cap,
    (same 2 (by decide)).trans encodes.2.declared, (same 3 (by decide)).trans encodes.2.index,
    (same 4 (by decide)).trans encodes.2.produced, (same 5 (by decide)).trans encodes.2.total,
    (same 6 (by decide)).trans encodes.2.kind⟩⟩

/-- **The first call.** A context with the cap in word 1 and zeros in the other words of the state is
valid for one byte of input and any output. -/
theorem first_call (C : List UInt8) (cap : Nat) (hcap : cap < 2 ^ 63) (word : qwordAt C 1 = .ofNat 64 cap)
    (zeros : ∀ j < 7, j ≠ 1 → qwordAt C j = 0#64) :
    Encodes C (start cap) ∧ Valid (start cap) 1 ∧ (start cap).produced = 0 :=
  ⟨⟨zeros 0 (by decide) (by decide), ⟨word, zeros 2 (by decide) (by decide), zeros 3 (by decide) (by decide),
    zeros 4 (by decide) (by decide), zeros 5 (by decide) (by decide), zeros 6 (by decide) (by decide)⟩⟩,
    start_valid cap hcap, rfl⟩

/-- **The next call.** `C` is the context after a call, and `C'` the one for the call that follows,
with the same words 0 to 7. Result 1: it holds a state that is valid for as many bytes of input as
word 7 says, and the output has room for what is verified. Result 2: it holds the state from before. -/
theorem next_call (C C' O O' B : List UInt8) (s : State) (code : BitVec 64)
    (valid : Valid s B.length) (room : s.produced ≤ O.length) (untouched : Untouched s O O')
    (answers : Answers s O (step s B O.length) code C O')
    (same : ∀ j < 8, qwordAt C' j = qwordAt C j) :
    (code = 1#64 → ∃ s', Encodes C' s' ∧ Valid s' (qwordAt C 7).toNat ∧ s'.produced ≤ O'.length) ∧
      (code = 2#64 → Encodes C' s) := by
  have promise := receive_step s B O.length valid room
  cases reply : step s B O.length with
  | input s' need bytes =>
    rw [reply] at promise answers
    obtain ⟨one, encodes, word, -⟩ := answers
    obtain ⟨valid', -, produced, fits, -⟩ := promise
    refine ⟨fun _ => ⟨s', encodes_same same encodes, ?_, ?_⟩, fun two => absurd (one.symm.trans two) (by decide)⟩
    · have bound := valid'.need.2
      rw [word, toNat_small _ (by unfold maxBody at bound; omega)]
      exact valid'
    · rw [untouched.size, produced]
      exact fits
  | room need =>
    rw [reply] at answers
    exact ⟨fun one => absurd (answers.1.symm.trans one) (by decide), fun _ => encodes_same same answers.2.1⟩
  | done s' bytes =>
    rw [reply] at answers
    exact ⟨fun one => absurd (answers.1.symm.trans one) (by decide),
      fun two => absurd (answers.1.symm.trans two) (by decide)⟩
  | rejected =>
    rw [reply] at answers
    have three : code = 3#64 := answers
    exact ⟨fun one => absurd (three.symm.trans one) (by decide), fun two => absurd (three.symm.trans two) (by decide)⟩

end SnappyAsm.X64.Receive
