import SnappyAsm.Spec.Receive.Correctness

/-! # What a step may be given, and what it keeps

`Valid` holds before every step of a message. It bounds the next unit and the output, and is all
the program of the step assumes about its state. -/

namespace SnappyAsm.Spec.Receive

structure Valid (s : State) (need : Nat) : Prop where
  cap : s.cap < 2 ^ 63
  produced : s.produced ≤ s.declared
  shape : match s.phase with
    | .length => need = 1 ∧ s.index ≤ 9 ∧ s.declared < 128 ^ s.index ∧ s.produced = 0 ∧ s.total = 0
    | .header => need = 4 ∧ s.declared ≤ s.cap ∧ s.total ≤ limit s.declared
    | .body => 0 < need ∧ need ≤ maxBody ∧ s.declared ≤ s.cap ∧ s.total ≤ limit s.declared ∧
        s.kind < 256 ∧ (s.kind ≤ 1 → 4 ≤ need) ∧ (s.kind = 255 → need = 6)

theorem start_valid (cap : Nat) (h : cap < 2 ^ 63) : Valid (start cap) 1 :=
  ⟨h, Nat.le_refl 0, rfl, Nat.zero_le 9, Nat.one_pos, rfl, rfl⟩

/-- A unit is never empty, and never longer than a frame body. -/
theorem Valid.need {s : State} {need : Nat} (h : Valid s need) : 0 < need ∧ need ≤ maxBody := by
  obtain ⟨-, -, shape⟩ := h
  split at shape
  · obtain ⟨rfl, -⟩ := shape; decide
  · obtain ⟨rfl, -⟩ := shape; decide
  · exact ⟨shape.1, shape.2.1⟩

/-- What is known after a step that asks for more input. -/
structure Kept (s s' : State) (need : Nat) (bytes : List UInt8) : Prop where
  valid : Valid s' need
  cap : s'.cap = s.cap
  produced : s'.produced = s.produced + bytes.length

theorem next_input {s s' : State} {bytes bytes' : List UInt8} {need : Nat} (cap : s.cap < 2 ^ 63)
    (fits : s.declared ≤ s.cap) (total : s.total ≤ limit s.declared) (room : s.produced ≤ s.declared)
    (h : next s bytes = .input s' need bytes') :
    Valid s' need ∧ s'.cap = s.cap ∧ s'.produced = s.produced ∧ bytes' = bytes := by
  unfold next at h
  split at h
  · cases h
  · cases h
    exact ⟨⟨cap, room, rfl, fits, total⟩, rfl, rfl, rfl⟩

theorem next_done {s s' : State} {bytes bytes' : List UInt8} (h : next s bytes = .done s' bytes') :
    s' = s ∧ bytes' = bytes ∧ s.produced = s.declared := by
  unfold next at h
  split at h
  · cases h; exact ⟨rfl, rfl, ‹_›⟩
  · cases h

theorem next_room {s : State} {bytes : List UInt8} {n : Nat} : next s bytes ≠ .room n := by
  unfold next
  split <;> nofun

/-- The data of a frame is as long as the frame says. -/
theorem block_length {input bytes : List UInt8} {header : Block.Length.Decoded}
    (h : Block.Length.decode input = .ok header) (hb : block input header.value = some bytes) :
    bytes.length = header.value := by
  have ok : (Block.decode input header.value).status = .ok := by
    refine Classical.byContradiction fun bad => ?_
    simp only [block, bad, ite_false] at hb
    cases hb
  obtain ⟨header', h', -, length, -⟩ := decode_ok_value _ _ ok
  obtain rfl : header = header' := by rw [h] at h'; exact Except.ok.inj h'
  simp only [block, ok, ite_true, Option.some.injEq] at hb
  rw [← hb, length]

/-- The three ways a data frame goes on. -/
theorem dataStep_cases (s : State) (crc count capacity : Nat) (data : Option (List UInt8))
    (length : ∀ bytes, data = some bytes → bytes.length = count) :
    dataStep s crc count capacity data = .rejected ∨
    (dataStep s crc count capacity data = .room (s.produced + count) ∧
      capacity < s.produced + count ∧ count ≤ s.declared - s.produced ∧ 0 < count) ∨
    ∃ bytes, bytes.length = count ∧ count ≤ s.declared - s.produced ∧ count ≤ capacity - s.produced ∧
      dataStep s crc count capacity data = next { s with produced := s.produced + count } bytes := by
  unfold dataStep
  by_cases big : maxBlock < count ∨ s.declared - s.produced < count
  · rw [ite_eq_left big]; exact .inl rfl
  rw [ite_eq_right big]
  by_cases full : capacity - s.produced < count
  · rw [ite_eq_left full]; exact .inr (.inl ⟨rfl, by omega, by omega, by omega⟩)
  rw [ite_eq_right full]
  cases data with
  | none => exact .inl rfl
  | some bytes =>
    dsimp only
    split
    · exact .inr (.inr ⟨bytes, length bytes rfl, by omega, by omega, rfl⟩)
    · exact .inl rfl

theorem bodyStep_cases (s : State) (input : List UInt8) (capacity : Nat) :
    bodyStep s input capacity = .rejected ∨ bodyStep s input capacity = next s [] ∨
    ∃ count,
      (bodyStep s input capacity = .room (s.produced + count) ∧
        capacity < s.produced + count ∧ count ≤ s.declared - s.produced ∧ 0 < count) ∨
      ∃ bytes, bytes.length = count ∧ count ≤ s.declared - s.produced ∧ count ≤ capacity - s.produced ∧
        bodyStep s input capacity = next { s with produced := s.produced + count } bytes := by
  unfold bodyStep
  split
  · split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  dsimp only
  split
  · rcases dataStep_cases s (Block.littleEndian (input.take 4)) (input.drop 4).length capacity
      (some (input.drop 4)) (by rintro _ ⟨⟩; rfl) with h | h | h
    · exact .inl h
    · exact .inr (.inr ⟨_, .inl h⟩)
    · exact .inr (.inr ⟨_, .inr h⟩)
  split
  · exact .inl rfl
  · rename_i header e
    rcases dataStep_cases s (Block.littleEndian (input.take 4)) header.value capacity
      (block (input.drop 4) header.value) (fun _ h => block_length e h) with h | h | h
    · exact .inl h
    · exact .inr (.inr ⟨_, .inl h⟩)
    · exact .inr (.inr ⟨_, .inr h⟩)

theorem step_input {s s' : State} {need need' capacity : Nat} {input bytes : List UInt8}
    (valid : Valid s need) (size : input.length = need)
    (h : step s input capacity = .input s' need' bytes) : Kept s s' need' bytes := by
  obtain ⟨cap, room, shape⟩ := valid
  unfold step at h
  split at h
  · rename_i e
    rw [e] at shape
    obtain ⟨-, nine, small, made, sum⟩ := shape
    unfold lengthStep at h
    split at h
    · cases h
    split at h
    · rename_i byte _ last more
      cases h
      refine ⟨⟨cap, ?_, ?_⟩, rfl, rfl⟩
      · dsimp only; omega
      · rw [e]
        have := Nat.mod_lt byte.toNat (by decide : 0 < 128)
        have bound : byte.toNat % 128 * 128 ^ s.index ≤ 127 * 128 ^ s.index := Nat.mul_le_mul_right _ (by omega)
        refine ⟨rfl, ?_, ?_, made, sum⟩
        · refine Classical.byContradiction fun c => last ⟨?_, ?_⟩ <;> dsimp only at c <;> omega
        · dsimp only
          rw [Nat.pow_succ]
          omega
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact ⟨⟨cap, by dsimp only; omega, rfl, by dsimp only; omega, by dsimp only; rw [sum]; exact Nat.zero_le _⟩, rfl, rfl⟩
  · rename_i kind a b c _ e
    rw [e] at shape
    obtain ⟨-, fits, total⟩ := shape
    unfold headerStep at h
    have := kind.toNat_lt
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i bound kinds
    dsimp only at h
    split at h
    · obtain ⟨v, c, p, rfl⟩ := next_input (s := { s with total := _, kind := _, phase := .body })
        cap fits (by dsimp only; omega) room h
      exact ⟨v, c, p⟩
    · cases h
      exact ⟨⟨cap, room, by omega, by omega, fits, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega⟩, rfl, rfl⟩
  · rename_i input _ _ e
    rw [e] at shape
    obtain ⟨-, -, fits, total, -⟩ := shape
    rcases bodyStep_cases s input capacity with r | r | ⟨count, r | ⟨new, length, le, -, r⟩⟩
    · rw [r] at h; cases h
    · rw [r] at h
      obtain ⟨v, c, p, rfl⟩ := next_input cap fits total room h
      exact ⟨v, c, p⟩
    · rw [r.1] at h; cases h
    · rw [r] at h
      obtain ⟨v, c, p, rfl⟩ := next_input (s := { s with produced := s.produced + count }) cap fits
        total (by dsimp only; omega) h
      exact ⟨v, c, by rw [p, length]⟩
  · cases h

/-- A message ends with as much output as it declared, and no more than the caller accepts. -/
theorem step_done {s s' : State} {need capacity : Nat} {input bytes : List UInt8}
    (valid : Valid s need) (h : step s input capacity = .done s' bytes) :
    s.produced + bytes.length = s.declared ∧ s.declared ≤ s.cap := by
  obtain ⟨cap, room, shape⟩ := valid
  unfold step at h
  split at h
  · unfold lengthStep at h
    split at h
    · cases h
    split at h
    · cases h
    dsimp only at h
    split at h <;> cases h
  · rename_i e
    rw [e] at shape
    unfold headerStep at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    dsimp only at h
    split at h
    · obtain ⟨-, rfl, full⟩ := next_done h
      exact ⟨full, shape.2.1⟩
    · cases h
  · rename_i input _ _ e
    rw [e] at shape
    rcases bodyStep_cases s input capacity with r | r | ⟨count, r | ⟨new, length, le, -, r⟩⟩
    · rw [r] at h; cases h
    · rw [r] at h
      obtain ⟨-, rfl, full⟩ := next_done h
      exact ⟨full, shape.2.2.1⟩
    · rw [r.1] at h; cases h
    · rw [r] at h
      obtain ⟨-, rfl, full⟩ := next_done h
      exact ⟨by rw [length]; exact full, shape.2.2.1⟩
  · cases h

/-- The room a step asks for is more than it was given, and no more than the message. -/
theorem step_room {s : State} {n capacity : Nat} {input : List UInt8}
    (room : s.produced ≤ s.declared) (h : step s input capacity = .room n) :
    capacity < n ∧ s.produced < n ∧ n ≤ s.declared := by
  unfold step at h
  split at h
  · unfold lengthStep at h
    split at h
    · cases h
    split at h
    · cases h
    dsimp only at h
    split at h <;> cases h
  · unfold headerStep at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    dsimp only at h
    split at h
    · exact absurd h next_room
    · cases h
  · rename_i input _ _ _
    rcases bodyStep_cases s input capacity with r | r | ⟨count, r | ⟨new, length, le, -, r⟩⟩
    · rw [r] at h; cases h
    · rw [r] at h; exact absurd h next_room
    · rw [r.1] at h
      cases h
      omega
    · rw [r] at h; exact absurd h next_room
  · cases h

theorem dataStep_same {s : State} {crc count capacity capacity' : Nat} {data : Option (List UInt8)}
    (h : count ≤ capacity - s.produced) (h' : count ≤ capacity' - s.produced) :
    dataStep s crc count capacity data = dataStep s crc count capacity' data := by
  unfold dataStep
  rw [ite_eq_right (c := capacity - s.produced < count) (by omega),
    ite_eq_right (c := capacity' - s.produced < count) (by omega)]

/-- With that room the step does what it would have done with all the room of the message. -/
theorem step_again {s : State} {n capacity capacity' : Nat} {input : List UInt8}
    (room : s.produced ≤ s.declared) (h : step s input capacity = .room n) (enough : n ≤ capacity') :
    step s input capacity' = step s input s.declared := by
  have bound := step_room room h
  unfold step at h ⊢
  split at h
  · rfl
  · rfl
  · unfold bodyStep at h ⊢
    by_cases k255 : s.kind = 255
    · rw [ite_eq_left k255] at h
      split at h
      · exact absurd h next_room
      · cases h
    rw [ite_eq_right k255] at h ⊢
    rw [ite_eq_right k255]
    by_cases high : 1 < s.kind
    · rw [ite_eq_left high] at h
      exact absurd h next_room
    rw [ite_eq_right high] at h ⊢
    rw [ite_eq_right high]
    dsimp only at h ⊢
    have same (crc count : Nat) (data : Option (List UInt8))
        (h : dataStep s crc count capacity data = .room n) :
        dataStep s crc count capacity' data = dataStep s crc count s.declared data := by
      have : n = s.produced + count := by
        unfold dataStep at h
        split at h
        · cases h
        split at h
        · cases h; rfl
        split at h
        · cases h
        split at h
        · exact absurd h next_room
        · cases h
      exact dataStep_same (by omega) (by omega)
    by_cases one : s.kind = 1
    · rw [ite_eq_left one] at h ⊢
      rw [ite_eq_left one]
      exact same _ _ _ h
    rw [ite_eq_right one] at h ⊢
    rw [ite_eq_right one]
    split at h
    · cases h
    · exact same _ _ _ h
  · cases h

/-- A step that does not ask for room does not depend on how much there is. -/
theorem step_enough {s : State} {capacity : Nat} {input : List UInt8}
    (h : ∀ n, step s input capacity ≠ .room n) :
    step s input capacity = step s input s.declared := by
  unfold step at h ⊢
  split at h
  · rfl
  · rfl
  · unfold bodyStep at h ⊢
    split
    · rfl
    split
    · rfl
    dsimp only at h ⊢
    have same (crc count : Nat) (data : Option (List UInt8))
        (h : ∀ n, dataStep s crc count capacity data ≠ .room n) :
        dataStep s crc count capacity data = dataStep s crc count s.declared data := by
      by_cases big : maxBlock < count ∨ s.declared - s.produced < count
      · unfold dataStep; rw [ite_eq_left big, ite_eq_left big]
      refine dataStep_same (Classical.byContradiction fun c => h (s.produced + count) ?_) (by omega)
      unfold dataStep
      rw [ite_eq_right big, ite_eq_left (by omega)]
    rw [ite_eq_right ‹_›, ite_eq_right ‹_›] at h
    split
    · rename_i k
      rw [ite_eq_left k] at h
      exact same _ _ _ h
    · rename_i k
      rw [ite_eq_right k] at h
      split
      · rfl
      · rename_i e
        rw [e] at h
        exact same _ _ _ h
  · rfl

/-- What a reply adds fits the room that was given. Once the length is known it does not change, and a
message ends with a state that counts all of it. -/
def RoomFits (s : State) (capacity : Nat) : Reply → Prop
  | .input s' _ bytes => s.produced + bytes.length ≤ capacity ∧ (s.phase ≠ .length → s'.declared = s.declared)
  | .done s' bytes => s.produced + bytes.length ≤ capacity ∧ s'.produced = s.declared
  | _ => True

theorem next_fits (s t : State) (bytes : List UInt8) (capacity : Nat) (declared : t.declared = s.declared)
    (produced : t.produced = s.produced + bytes.length) (room : t.produced ≤ capacity) :
    RoomFits s capacity (next t bytes) := by
  unfold next
  split
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, fun _ => declared⟩

theorem step_fits (s : State) (input : List UInt8) (capacity : Nat) (fits : s.produced ≤ capacity) :
    RoomFits s capacity (step s input capacity) := by
  unfold step
  split
  · rename_i phase
    unfold lengthStep
    dsimp only
    split
    · trivial
    split
    · exact ⟨by simpa using fits, fun h => absurd phase h⟩
    split
    · trivial
    · exact ⟨by simpa using fits, fun h => absurd phase h⟩
  · unfold headerStep
    dsimp only
    split
    · trivial
    split
    · trivial
    split
    · trivial
    split
    · exact next_fits _ _ _ _ rfl (by simp) fits
    · exact ⟨by simpa using fits, fun _ => rfl⟩
  · rename_i input _ _ _
    rcases bodyStep_cases s input capacity with r | r | ⟨count, r | ⟨new, length, -, room, r⟩⟩
    · rw [r]; trivial
    · rw [r]; exact next_fits _ _ _ _ rfl (by simp) fits
    · rw [r.1]; trivial
    · rw [r]; exact next_fits _ _ _ _ rfl (by simp [length]) (by dsimp only; omega)
  · trivial

theorem data_room {s : State} {crc count capacity n : Nat} {data : Option (List UInt8)}
    (h : dataStep s crc count capacity data = .room n) : n ≤ s.produced + maxBlock := by
  unfold dataStep at h
  split at h
  · cases h
  split at h
  · cases h; omega
  split at h
  · cases h
  split at h
  · exact absurd h next_room
  · cases h

/-- A step asks for room for one more frame at most, however much the message declares. -/
theorem room_small {s : State} {input : List UInt8} {capacity n : Nat} (h : step s input capacity = .room n) :
    n ≤ s.produced + maxBlock := by
  unfold step at h
  split at h
  · unfold lengthStep at h; dsimp only at h; (repeat' split at h) <;> cases h
  · unfold headerStep at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · exact absurd h next_room
    · cases h
  · unfold bodyStep at h
    split at h
    · split at h
      · exact absurd h next_room
      · cases h
    split at h
    · exact absurd h next_room
    dsimp only at h
    split at h
    · exact data_room h
    split at h
    · cases h
    · exact data_room h
  · cases h

/-- Wherever a run waits, the state is valid, and the output is what it counts. -/
theorem run_valid (s s' : State) (need need' : Nat) (out out' stream pending : List UInt8)
    (valid : Valid s need) (size : s.produced = out.length)
    (h : run s need out stream = .waiting s' need' out' pending) :
    Valid s' need' ∧ s'.produced = out'.length ∧ s'.cap = s.cap := by
  induction len : stream.length using Nat.strongRecOn generalizing s need out stream with
  | ind len ih =>
    by_cases e : need ≤ stream.length
    · have taken : (stream.take need).length = need := by simp; omega
      have pos := valid.need.1
      rw [← List.take_append_drop need stream, run_step s need out _ _ taken pos] at h
      cases r : step s (stream.take need) s.declared with
      | input s'' need'' bytes =>
        rw [r] at h
        have kept := step_input valid taken r
        obtain ⟨v, p, c⟩ := ih (stream.drop need).length (by rw [← len]; simp; omega) s'' need'' _ _
          kept.valid (by rw [kept.produced, size, List.length_append]) h rfl
        exact ⟨v, p, c.trans kept.cap⟩
      | done => rw [r] at h; cases h
      | room => rw [r] at h; cases h
      | rejected => rw [r] at h; cases h
    · rw [run_dry _ _ _ _ (by omega)] at h
      cases h
      exact ⟨valid, size, rfl⟩

theorem waiting_limits (cap : Nat) (hcap : cap < 2 ^ 63) (stream out pending : List UInt8) (s : State)
    (need : Nat) (h : receive cap stream = .waiting s need out pending) :
    Valid s need ∧ pending.length < need ∧ out.length ≤ s.declared := by
  obtain ⟨valid, size, -⟩ := run_valid _ _ _ _ _ _ _ _ (start_valid cap hcap) rfl h
  have dry := waiting_dry _ _ _ _ _ _ _ _ h
  have pos := valid.need.1
  exact ⟨valid, by omega, size ▸ valid.produced⟩

end SnappyAsm.Spec.Receive
