import SnappyAsm.Spec.Receive.Limits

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

end SnappyAsm.Spec.Receive
