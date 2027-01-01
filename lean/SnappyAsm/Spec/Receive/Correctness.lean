import SnappyAsm.Spec.Receive.Prefix

/-! # The steps receive exactly the messages

`receive` runs the step over a stream. It returns a message where there is one, at once and with
the stream right after it, refuses exactly what no message starts with, and never asks for a byte
that need not belong to the message. -/

namespace SnappyAsm.Spec.Receive

/-- More of the stream continues a run that waited, and changes nothing about one that ended. -/
theorem run_append (s : State) (need : Nat) (out stream more : List UInt8) :
    run s need out (stream ++ more) = match run s need out stream with
      | .waiting s' need' out' pending => run s' need' out' (pending ++ more)
      | .done data rest => .done data (rest ++ more)
      | .rejected => .rejected := by
  induction len : stream.length using Nat.strongRecOn generalizing s need out stream with
  | ind len ih =>
    by_cases h : 0 < need ∧ need ≤ stream.length
    · have size : (stream.take need).length = need := by simp; omega
      have both := List.take_append_drop need stream
      rw [← both, List.append_assoc, run_step s need out _ _ size h.1, run_step s need out _ _ size h.1]
      cases step s (stream.take need) s.declared with
      | input s' need' bytes =>
        exact ih (stream.drop need).length (by rw [← len]; simp; omega) s' need' _ _ rfl
      | done => rfl
      | room => rfl
      | rejected => rfl
    · rw [show run s need out stream = .waiting s need out stream by
        rw [run, dite_eq_right h]]

/-- A run that waits lacks bytes of the unit it waits for. -/
theorem waiting_dry (s s' : State) (need need' : Nat) (out out' stream pending : List UInt8)
    (h : run s need out stream = .waiting s' need' out' pending) :
    ¬ (0 < need' ∧ need' ≤ pending.length) := by
  induction len : stream.length using Nat.strongRecOn generalizing s need out stream with
  | ind len ih =>
    by_cases e : 0 < need ∧ need ≤ stream.length
    · have size : (stream.take need).length = need := by simp; omega
      rw [← List.take_append_drop need stream, run_step s need out _ _ size e.1] at h
      cases r : step s (stream.take need) s.declared with
      | input s'' need'' bytes =>
        rw [r] at h
        exact ih (stream.drop need).length (by rw [← len]; simp; omega) s'' need'' _ _ h rfl
      | done => rw [r] at h; cases h
      | room => rw [r] at h; cases h
      | rejected => rw [r] at h; cases h
    · rw [run, dite_eq_right e] at h
      cases h
      exact e

/-- The state after the length, before any frame. -/
theorem length_first (cap : Nat) (hcap : cap < 2 ^ 64) (size : List UInt8) (n : Nat) (length : Length size n)
    (fits : n ≤ cap) (more : List UInt8) :
    ∃ s, s.phase = .header ∧ s.declared = n ∧ s.produced = 0 ∧ s.total = 0 ∧
      receive cap (size ++ more) = run s 4 [] more := by
  have value := length.value
  obtain ⟨index, h⟩ := run_length size (start cap) [] more rfl
    ⟨by simpa [start] using length.size, length.more, length.last⟩
    (by simpa [start, value] using Nat.lt_of_le_of_lt fits hcap) (by simpa [start, value] using fits)
  exact ⟨_, rfl, by simp [State.sized, start, value], rfl, rfl, h⟩

theorem magic_bytes : Frame.bytes ⟨255, magic⟩ = [0xff, 6, 0, 0, 0x73, 0x4e, 0x61, 0x50, 0x70, 0x59] := by
  decide

/-- A run over a stream ends with `data` and `rest` if and only if the
stream is a message that says `data`, followed by `rest`. -/
theorem done_iff (cap : Nat) (hcap : cap < 2 ^ 64) (stream data rest : List UInt8) :
    receive cap stream = .done data rest ↔
      ∃ wire, stream = wire ++ rest ∧ Message cap data wire := by
  constructor
  · intro h
    obtain ⟨bytes, tail, index, rfl, ending, fits, h⟩ :=
      length_of_run (start cap) [] stream data rest rfl (Nat.zero_le 9) h
    simp only [start, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at ending fits h
    obtain ⟨frames, rfl, rfl, chain⟩ := chain_of_run _ [] tail data rest rfl (Nat.zero_le _) h
    have flat := (chain_iff _ _).mp chain
    have size : frames.data.length = base128 bytes := (Nat.zero_add _).symm.trans flat.size
    have total : frames.bytes.length ≤ limit (base128 bytes) := by
      simpa [State.sized] using flat.total
    simp only [List.nil_append] at size ⊢
    refine ⟨bytes ++ frames.bytes, by rw [List.append_assoc], bytes, frames, rfl,
      ⟨by simpa using ending.size, ending.more, ending.last, size.symm, by omega⟩, by omega, ?_,
      flat.holds, rfl, by rw [size]; exact total, ?_⟩
    · cases frames with
      | nil => exact absurd rfl flat.some
      | cons f fs =>
        obtain ⟨⟨kind, body⟩, new⟩ := f
        obtain rfl : kind = 255 := flat.first rfl _ rfl
        have shape := (flat.holds (⟨255, body⟩, new) (by simp)).2
        rw [ite_eq_left rfl] at shape
        obtain ⟨b, n⟩ := shape
        simp only at b n
        exact ⟨fs, by rw [b, n]⟩
    · intro k pos lt
      have := flat.last k pos lt
      simp only [State.sized, Nat.zero_add] at this
      exact Nat.lt_of_lt_of_eq this size.symm
  · rintro ⟨wire, rfl, bytes, frames, rfl, length, fits, ⟨tail, identifier⟩, holds, rfl, total, last⟩
    have value := length.value
    have word := length.word
    obtain ⟨index, h⟩ := run_length bytes (start cap) [] (Frames.bytes frames ++ rest) rfl
      ⟨by simpa [start] using length.size, length.more, length.last⟩
      (by simpa [start, value] using word) (by simpa [start, value] using fits)
    rw [receive, List.append_assoc]
    refine h.trans ?_
    simp only [start, Nat.pow_zero, Nat.one_mul, Nat.zero_add, value]
    refine run_chain frames _ [] rest rfl ((chain_iff _ _).mpr ⟨?_, ?_, holds, Nat.zero_add _, ?_, ?_⟩)
    · rw [identifier]; nofun
    · intro _ f hf
      rw [identifier] at hf
      cases hf
      rfl
    · exact (Nat.zero_add _).symm ▸ total
    · intro k pos lt
      exact (Nat.zero_add _).symm ▸ last k pos lt

/-- A message has one reading. -/
theorem Message.unique {cap : Nat} (hcap : cap < 2 ^ 64) {data data' wire rest rest' wire' : List UInt8}
    (h : Message cap data wire) (h' : Message cap data' wire') (same : wire ++ rest = wire' ++ rest') :
    data = data' ∧ rest = rest' := by
  have a := (done_iff cap hcap _ data rest).mpr ⟨wire, rfl, h⟩
  have b := (done_iff cap hcap _ data' rest').mpr ⟨wire', same, h'⟩
  rw [a] at b
  cases b
  exact ⟨rfl, rfl⟩

/-- Where a run waits for `need` bytes, of which `pending` are
there, every message that starts like this stream has at least those bytes. -/
theorem waiting_needs (cap : Nat) (hcap : cap < 2 ^ 64) (stream out pending : List UInt8)
    (s : State) (need : Nat) (h : receive cap stream = .waiting s need out pending)
    (data more : List UInt8) (message : Message cap data (stream ++ more)) :
    need ≤ pending.length + more.length := by
  have whole := (done_iff cap hcap (stream ++ more) data []).mpr ⟨_, (List.append_nil _).symm, message⟩
  rw [receive, run_append] at whole
  rw [receive] at h
  rw [h] at whole
  change run s need out (pending ++ more) = _ at whole
  refine Classical.byContradiction fun short => ?_
  rw [run_dry _ _ _ _ (by simp; omega)] at whole
  cases whole

/-- No message starts with what has been refused, and none is at the
start of it. -/
theorem rejected_none (cap : Nat) (hcap : cap < 2 ^ 64) (stream : List UInt8)
    (h : receive cap stream = .rejected) (data wire more rest : List UInt8)
    (same : stream ++ more = wire ++ rest) : ¬ Message cap data wire := by
  intro message
  have whole := (done_iff cap hcap (stream ++ more) data rest).mpr ⟨wire, same, message⟩
  rw [receive, run_append, ← receive, h] at whole
  cases whole

end SnappyAsm.Spec.Receive
