import SnappyAsm.Spec.Receive.Calls

/-! # What is promised about receiving

The final statements, each on its own, so that the audit can take one away. -/

namespace SnappyAsm.Spec.Receive

/-- **Exactly the messages.** A run over a stream ends with `data` and `rest` if and only if the
stream is a message that says `data`, followed by `rest`. -/
theorem receive_done (cap : Nat) (hcap : cap < 2 ^ 64) (stream data rest : List UInt8) :
    receive cap stream = .done data rest ↔ ∃ wire, stream = wire ++ rest ∧ Message cap data wire :=
  done_iff cap hcap stream data rest

/-- **The next message is left alone.** Where a run waits for `need` bytes, of which `pending` are
there, every message that starts like this stream has at least those bytes. -/
theorem receive_waiting (cap : Nat) (hcap : cap < 2 ^ 64) (stream output pending : List UInt8)
    (s : State) (need : Nat) (h : receive cap stream = .waiting s need output pending)
    (data more : List UInt8) (message : Message cap data (stream ++ more)) :
    need ≤ pending.length + more.length :=
  waiting_needs cap hcap stream output pending s need h data more message

/-- **Refused means no message.** No message starts with what has been refused, and none is at the
start of it. -/
theorem receive_rejected (cap : Nat) (hcap : cap < 2 ^ 64) (stream : List UInt8)
    (h : receive cap stream = .rejected) (data wire more rest : List UInt8)
    (same : stream ++ more = wire ++ rest) : ¬ Message cap data wire :=
  rejected_none cap hcap stream h data wire more rest same

/-- **Limits.** A run that waits lacks part of one unit, which is no longer than a frame body, and
has no more output than the message declares. -/
theorem receive_limits (cap : Nat) (hcap : cap < 2 ^ 63) (stream output pending : List UInt8)
    (s : State) (need : Nat) (h : receive cap stream = .waiting s need output pending) :
    Valid s need ∧ pending.length < need ∧ output.length ≤ s.declared :=
  waiting_limits cap hcap stream output pending s need h

/-- **Room and retries do not matter.** However much room the caller gives each step, and however
often it has to repeat one, the outcome is that of `receive`; and it can get there. -/
theorem receive_calls (cap : Nat) (hcap : cap < 2 ^ 63) (stream : List UInt8) (outcome : Outcome) :
    Calls (start cap) 1 [] stream outcome ↔ receive cap stream = outcome :=
  ⟨fun calls => run_of_calls calls (start_valid cap hcap),
    fun h => h ▸ calls_of_run _ _ _ _ (start_valid cap hcap)⟩

/-- **One call.** From a valid state and its unit, a step that asks for room wants more than it was
given and no more than the message, and with that much it does not ask again. Any other step keeps
the state valid and adds exactly the new output, and a message ends complete. -/
theorem receive_step (s : State) (input : List UInt8) (capacity : Nat) (valid : Valid s input.length) :
    match step s input capacity with
    | .input s' need bytes => Valid s' need ∧ s'.cap = s.cap ∧ s'.produced = s.produced + bytes.length
    | .room need => capacity < need ∧ s.produced < need ∧ need ≤ s.declared ∧
        ∀ more, need ≤ more → ∀ n, step s input more ≠ .room n
    | .done _ bytes => s.produced + bytes.length = s.declared ∧ s.declared ≤ s.cap
    | .rejected => True := by
  cases reply : step s input capacity with
  | input s' need bytes =>
    have kept := step_input valid rfl reply
    exact ⟨kept.valid, kept.cap, kept.produced⟩
  | room need =>
    have bounds := step_room valid.produced reply
    refine ⟨bounds.1, bounds.2.1, bounds.2.2, fun more enough n h => ?_⟩
    rw [step_again valid.produced reply enough] at h
    have := step_room valid.produced h
    omega
  | done s' bytes => exact step_done valid reply
  | rejected => trivial

end SnappyAsm.Spec.Receive
