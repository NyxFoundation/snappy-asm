import SnappyAsm.Spec.Receive.Chain

/-! # The length in front, one byte a step -/

namespace SnappyAsm.Spec.Receive

/-- The bytes `bytes` finish a length whose first `i` bytes are read. -/
structure Ending (i : Nat) (bytes : List UInt8) : Prop where
  size : i + bytes.length ≤ 10
  more : ∀ byte ∈ bytes.dropLast, 128 ≤ byte.toNat
  last : ∃ byte, bytes.getLast? = some byte ∧ byte.toNat < 128

/-- The state once the length is there. -/
def State.sized (s : State) (value index : Nat) : State :=
  { s with phase := .header, declared := value, index := index }

theorem power_next (i m : Nat) (byte : Nat) :
    byte % 128 * 128 ^ i + 128 ^ (i + 1) * m = 128 ^ i * (byte % 128 + 128 * m) := by
  rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm (byte % 128), Nat.mul_assoc]

theorem run_length (bytes : List UInt8) (s : State) (out rest : List UInt8) (hs : s.phase = .length)
    (h : Ending s.index bytes) (word : s.declared + 128 ^ s.index * base128 bytes < 2 ^ 64)
    (fits : s.declared + 128 ^ s.index * base128 bytes ≤ s.cap) :
    ∃ index, run s 1 out (bytes ++ rest) =
      run (s.sized (s.declared + 128 ^ s.index * base128 bytes) index) 4 out rest := by
  induction bytes generalizing s with
  | nil => obtain ⟨b, h, -⟩ := h.last; cases h
  | cons b bs ih =>
    have split : (b :: bs) ++ rest = [b] ++ (bs ++ rest) := rfl
    have value : s.declared + 128 ^ s.index * base128 (b :: bs) =
        (s.declared + b.toNat % 128 * 128 ^ s.index) + 128 ^ (s.index + 1) * base128 bs := by
      rw [base128, ← power_next]; omega
    rw [split, run_step s 1 out [b] _ rfl (by decide)]
    simp only [step, hs, lengthStep]
    cases bs with
    | nil =>
      obtain ⟨b', hb, small⟩ := h.last
      obtain rfl : b = b' := by simpa using hb
      have ten : ¬ (s.index = 9 ∧ 1 < b.toNat) := by
        rintro ⟨nine, one⟩
        rw [value, nine] at word
        simp only [base128] at word
        omega
      rw [value] at fits
      simp only [base128, Nat.mul_zero, Nat.add_zero] at fits
      rw [ite_eq_right ten, ite_eq_right (by omega), ite_eq_right (by omega), value]
      exact ⟨s.index, by simp [follow, State.sized, base128]⟩
    | cons c cs =>
      have big : 128 ≤ b.toNat := h.more b (by simp)
      have size := h.size
      simp only [List.length_cons] at size
      rw [ite_eq_right (by omega), ite_eq_left big, value]
      simp only [follow, List.append_nil]
      rw [value] at word fits
      exact ih { s with phase := .length, declared := s.declared + b.toNat % 128 * 128 ^ s.index, index := s.index + 1 } rfl
        ⟨by simp only [List.length_cons]; omega, fun x hx => h.more x (by
          rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hx),
          by simpa using h.last⟩ word fits

theorem length_of_run (s : State) (out stream data rest : List UInt8) (hs : s.phase = .length)
    (nine : s.index ≤ 9) (h : run s 1 out stream = .done data rest) :
    ∃ bytes tail index, stream = bytes ++ tail ∧ Ending s.index bytes ∧
      s.declared + 128 ^ s.index * base128 bytes ≤ s.cap ∧
      run (s.sized (s.declared + 128 ^ s.index * base128 bytes) index) 4 out tail = .done data rest := by
  induction left : 9 - s.index using Nat.strongRecOn generalizing s stream with
  | ind left ih =>
    cases stream with
    | nil => rw [run_dry _ _ _ _ (by simp)] at h; cases h
    | cons b stream =>
      change run s 1 out ([b] ++ stream) = _ at h
      rw [run_step s 1 out [b] _ rfl (by decide)] at h
      simp only [step, hs, lengthStep] at h
      obtain ⟨ten, h⟩ := follow_unless h
      by_cases big : 128 ≤ b.toNat
      · rw [ite_eq_left big] at h
        simp only [follow, List.append_nil] at h
        obtain ⟨bytes, tail, index, rfl, ending, cap, h⟩ := ih (9 - (s.index + 1)) (by omega)
          { s with phase := .length, declared := s.declared + b.toNat % 128 * 128 ^ s.index, index := s.index + 1 }
          stream rfl (show s.index + 1 ≤ 9 by omega) h rfl
        have value : s.declared + 128 ^ s.index * base128 (b :: bytes) =
            (s.declared + b.toNat % 128 * 128 ^ s.index) + 128 ^ (s.index + 1) * base128 bytes := by
          rw [base128, ← power_next]; omega
        obtain ⟨size, more, last⟩ := ending
        refine ⟨b :: bytes, tail, index, rfl, ⟨by simp only [List.length_cons] at size ⊢; omega, ?_, ?_⟩,
          by rw [value]; exact cap, by rw [value]; exact h⟩
        · cases bytes with
          | nil => simp
          | cons c cs =>
            intro x hx
            rw [List.dropLast_cons_cons] at hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact big
            · exact more x hx
        · cases bytes with
          | nil => obtain ⟨_, h, _⟩ := last; cases h
          | cons c cs => simpa using last
      · rw [ite_eq_right big] at h
        obtain ⟨cap, h⟩ := follow_unless h
        have value : s.declared + 128 ^ s.index * base128 [b] = s.declared + b.toNat % 128 * 128 ^ s.index := by
          simp [base128, Nat.mul_comm]
        refine ⟨[b], stream, s.index, rfl, ⟨by simp; omega, by simp, b, rfl, by omega⟩,
          by rw [value]; omega, ?_⟩
        rw [value]
        simpa only [follow, List.append_nil, State.sized] using h

theorem base128_bound (bytes : List UInt8) : base128 bytes < 128 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons b bs ih =>
    have := Nat.mod_lt b.toNat (by decide : 0 < 128)
    rw [base128, List.length_cons, Nat.pow_succ]
    omega

end SnappyAsm.Spec.Receive
