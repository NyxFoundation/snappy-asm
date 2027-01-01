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

/-- **The length first.** Once a run has read the length it waits for the first four bytes of a frame,
in a state whose declared length is that of the message, with no output yet. Every message that starts
like this stream has that length, so a caller can look at it before any frame. -/
theorem receive_length (cap : Nat) (hcap : cap < 2 ^ 64) (size : List UInt8) (n : Nat)
    (length : Length size n) (fits : n ≤ cap) (more : List UInt8) :
    ∃ s, s.phase = .header ∧ s.declared = n ∧ s.produced = 0 ∧ s.total = 0 ∧
      receive cap (size ++ more) = run s 4 [] more :=
  length_first cap hcap size n length fits more

/-- **One call.** From a valid state, its unit and an output with room for at least the verified bytes:

* More input: the state stays valid, its output has grown by exactly the new bytes, and they fit the
  room. The declared length stays once it is known.
* More room: for one frame at most, more than was given and no more than the message. With that much
  the step does not ask again.
* The end: the output is complete and fits the room, and the state counts all of it. -/
theorem receive_step (s : State) (input : List UInt8) (capacity : Nat) (valid : Valid s input.length)
    (verified : s.produced ≤ capacity) :
    match step s input capacity with
    | .input s' need bytes => Valid s' need ∧ s'.cap = s.cap ∧ s'.produced = s.produced + bytes.length ∧
        s.produced + bytes.length ≤ capacity ∧ (s.phase ≠ .length → s'.declared = s.declared)
    | .room need => capacity < need ∧ s.produced < need ∧ need ≤ s.declared ∧ need ≤ s.produced + maxBlock ∧
        ∀ more, need ≤ more → ∀ n, step s input more ≠ .room n
    | .done s' bytes => s.produced + bytes.length = s.declared ∧ s.declared ≤ s.cap ∧
        s.declared ≤ capacity ∧ s'.produced = s.declared
    | .rejected => True := by
  have fits := step_fits s input capacity verified
  cases reply : step s input capacity with
  | input s' need bytes =>
    rw [reply] at fits
    have kept := step_input valid rfl reply
    exact ⟨kept.valid, kept.cap, kept.produced, fits.1, fits.2⟩
  | room need =>
    have bounds := step_room valid.produced reply
    refine ⟨bounds.1, bounds.2.1, bounds.2.2, room_small reply, fun more enough n h => ?_⟩
    rw [step_again valid.produced reply enough] at h
    have := step_room valid.produced h
    omega
  | done s' bytes =>
    rw [reply] at fits
    have ends := step_done valid reply
    exact ⟨ends.1, ends.2, by have := fits.1; omega, fits.2⟩
  | rejected => trivial

end SnappyAsm.Spec.Receive
