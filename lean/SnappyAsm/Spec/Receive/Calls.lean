import SnappyAsm.Spec.Receive.Limits

/-! # The step as its caller uses it

The caller gives each step the output it has, which may be too small, and makes the same step again
once there is more. `Calls` describes every way to do that. -/

namespace SnappyAsm.Spec.Receive

/-- Calls of `step` over a stream, from a state that needs `need` bytes and with `output` so far,
can end in the outcome. The caller chooses the room, `capacity`, anew for each call. -/
inductive Calls : State → Nat → List UInt8 → List UInt8 → Outcome → Prop where
  /-- The unit is not there, so the caller waits. -/
  | wait {s need output stream} (short : stream.length < need) :
      Calls s need output stream (.waiting s need output stream)
  /-- The step took the unit, and its bytes follow the output. -/
  | input {s need output stream s' need' bytes outcome} (capacity : Nat)
      (unit : need ≤ stream.length)
      (reply : step s (stream.take need) capacity = .input s' need' bytes)
      (rest : Calls s' need' (output ++ bytes) (stream.drop need) outcome) :
      Calls s need output stream outcome
  /-- There was too little room. State, output and stream stay, and the caller tries again. -/
  | room {s need output stream more outcome} (capacity : Nat) (unit : need ≤ stream.length)
      (reply : step s (stream.take need) capacity = .room more)
      (again : Calls s need output stream outcome) :
      Calls s need output stream outcome
  | done {s need output stream s' bytes} (capacity : Nat) (unit : need ≤ stream.length)
      (reply : step s (stream.take need) capacity = .done s' bytes) :
      Calls s need output stream (.done (output ++ bytes) (stream.drop need))
  | rejected {s need output stream} (capacity : Nat) (unit : need ≤ stream.length)
      (reply : step s (stream.take need) capacity = .rejected) :
      Calls s need output stream .rejected

theorem run_of_calls {s : State} {need : Nat} {output stream : List UInt8} {outcome : Outcome}
    (calls : Calls s need output stream outcome) (valid : Valid s need) :
    run s need output stream = outcome := by
  have split (need : Nat) (stream : List UInt8) (unit : need ≤ stream.length) :
      (stream.take need).length = need ∧ stream = stream.take need ++ stream.drop need :=
    ⟨by simp; omega, (List.take_append_drop need stream).symm⟩
  induction calls with
  | wait short => exact run_dry _ _ _ _ short
  | @input s need output stream s' need' bytes outcome capacity unit reply rest ih =>
    obtain ⟨size, both⟩ := split need stream unit
    have same := step_enough (s := s) (capacity := capacity) (input := stream.take need)
      (fun n h => by rw [reply] at h; cases h)
    rw [both, run_step s need output _ _ size valid.need.1, ← same, reply]
    exact ih (step_input valid size reply).valid
  | room capacity unit reply again ih => exact ih valid
  | @done s need output stream s' bytes capacity unit reply =>
    obtain ⟨size, both⟩ := split need stream unit
    have same := step_enough (s := s) (capacity := capacity) (input := stream.take need)
      (fun n h => by rw [reply] at h; cases h)
    conv => lhs; rw [both]
    rw [run_step s need output _ _ size valid.need.1, ← same, reply]
    rfl
  | @rejected s need output stream capacity unit reply =>
    obtain ⟨size, both⟩ := split need stream unit
    have same := step_enough (s := s) (capacity := capacity) (input := stream.take need)
      (fun n h => by rw [reply] at h; cases h)
    rw [both, run_step s need output _ _ size valid.need.1, ← same, reply]
    rfl

/-- There is a way to the end: room for the whole message, every time. -/
theorem calls_of_run (s : State) (need : Nat) (output stream : List UInt8) (valid : Valid s need) :
    Calls s need output stream (run s need output stream) := by
  induction len : stream.length using Nat.strongRecOn generalizing s need output stream with
  | ind len ih =>
    have pos := valid.need.1
    by_cases short : stream.length < need
    · rw [run_dry _ _ _ _ short]
      exact .wait short
    have unit : need ≤ stream.length := by omega
    have size : (stream.take need).length = need := by simp; omega
    have run : run s need output stream = follow output (stream.drop need) (step s (stream.take need) s.declared) := by
      conv => lhs; rw [← List.take_append_drop need stream]
      exact run_step s need output _ _ size pos
    rw [run]
    cases reply : step s (stream.take need) s.declared with
    | input s' need' bytes =>
      exact .input s.declared unit reply
        (ih (stream.drop need).length (by rw [← len]; simp; omega) s' need' _ _ (step_input valid size reply).valid rfl)
    | done s' bytes => exact .done s.declared unit reply
    | room n =>
      have := step_room valid.produced reply
      omega
    | rejected => exact .rejected s.declared unit reply

end SnappyAsm.Spec.Receive
