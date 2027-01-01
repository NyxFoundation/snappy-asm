import SnappyAsm.Spec.Receive.Frames

/-! # All frames of a message -/

namespace SnappyAsm.Spec.Receive

abbrev Frames := List (Frame × List UInt8)

def Frames.bytes (frames : Frames) : List UInt8 := (frames.map (·.1.bytes)).flatten
def Frames.data (frames : Frames) : List UInt8 := (frames.map (·.2)).flatten

theorem bytes_cons (f : Frame × List UInt8) (fs : Frames) :
    Frames.bytes (f :: fs) = f.1.bytes ++ Frames.bytes fs := rfl
theorem data_cons (f : Frame × List UInt8) (fs : Frames) :
    Frames.data (f :: fs) = f.2 ++ Frames.data fs := rfl
theorem frame_length (f : Frame) : f.bytes.length = 4 + f.body.length := by
  simp [Frame.bytes]; omega

/-- From the state `s` on, `frames` are well formed, and exactly the last one completes the
declared length. -/
def Chain : State → Frames → Prop
  | _, [] => False
  | s, f :: fs => Fits s f.1 f.2 ∧
    if s.produced + f.2.length = s.declared then fs = [] else Chain (s.after f.1 f.2) fs

theorem run_chain (frames : Frames) (s : State) (out rest : List UInt8) (hs : s.phase = .header)
    (h : Chain s frames) :
    run s 4 out (frames.bytes ++ rest) = .done (out ++ frames.data) rest := by
  induction frames generalizing s out with
  | nil => exact h.elim
  | cons f fs ih =>
    obtain ⟨fits, more⟩ := h
    rw [bytes_cons, data_cons, List.append_assoc, run_frame s out _ f.2 f.1 hs fits]
    by_cases full : s.produced + f.2.length = s.declared
    · rw [ite_eq_left full] at more ⊢
      subst more
      simp [Frames.bytes, Frames.data]
    · rw [ite_eq_right full] at more ⊢
      rw [ih _ _ rfl more, List.append_assoc]

theorem chain_of_run (s : State) (out stream data rest : List UInt8) (hs : s.phase = .header)
    (room : s.produced ≤ s.declared) (h : run s 4 out stream = .done data rest) :
    ∃ frames : Frames, stream = frames.bytes ++ rest ∧ data = out ++ frames.data ∧ Chain s frames := by
  induction len : stream.length using Nat.strongRecOn generalizing s out stream with
  | ind size ih =>
    obtain ⟨f, new, tail, rfl, fits⟩ := frame_of_run s out stream data rest hs room h
    rw [run_frame s out tail new f hs fits] at h
    by_cases full : s.produced + new.length = s.declared
    · rw [ite_eq_left full] at h
      cases h
      refine ⟨[(f, new)], ?_, ?_, fits, ?_⟩
      · simp [Frames.bytes]
      · simp [Frames.data]
      · rw [ite_eq_left full]
    · rw [ite_eq_right full] at h
      have shorter : tail.length < size := by
        rw [← len, List.length_append, frame_length]; omega
      obtain ⟨frames, rfl, rfl, chain⟩ := ih tail.length shorter (s.after f new) _ tail rfl
        (show s.produced + new.length ≤ s.declared from fits.room) h rfl
      refine ⟨(f, new) :: frames, ?_, ?_, fits, ?_⟩
      · rw [bytes_cons, List.append_assoc]
      · rw [data_cons, List.append_assoc]
      · rw [ite_eq_right full]
        exact chain

/-- `Chain` without an order of reading. -/
structure Flat (s : State) (frames : Frames) : Prop where
  some : frames ≠ []
  first : s.total = 0 → ∀ f ∈ frames.head?, f.1.kind = 255
  holds : ∀ f ∈ frames, f.1.Holds f.2
  size : s.produced + frames.data.length = s.declared
  total : s.total + frames.bytes.length ≤ limit s.declared
  last : ∀ k, 0 < k → k < frames.length → s.produced + (Frames.data (frames.take k)).length < s.declared

theorem chain_iff (s : State) (frames : Frames) : Chain s frames ↔ Flat s frames := by
  induction frames generalizing s with
  | nil => exact ⟨False.elim, fun h => h.some rfl⟩
  | cons f fs ih =>
    have bytes : (Frames.bytes (f :: fs)).length = 4 + f.1.body.length + (Frames.bytes fs).length := by
      rw [bytes_cons, List.length_append, frame_length]
    have data : (Frames.data (f :: fs)).length = f.2.length + (Frames.data fs).length := by
      rw [data_cons, List.length_append]
    have taken (k : Nat) : (Frames.data ((f :: fs).take (k + 1))).length =
        f.2.length + (Frames.data (fs.take k)).length := by
      rw [List.take_succ_cons, data_cons, List.length_append]
    constructor
    · rintro ⟨fits, more⟩
      by_cases full : s.produced + f.2.length = s.declared
      · rw [ite_eq_left full] at more
        subst more
        refine ⟨nofun, ?_, ?_, ?_, ?_, ?_⟩
        · intro z g hg; cases hg; exact fits.first z
        · intro g hg; rw [List.mem_singleton.mp hg]; exact fits.holds
        · rw [data]; simpa [Frames.data] using full
        · rw [bytes]; have := fits.total; rw [show (Frames.bytes []).length = 0 from rfl]; omega
        · intro k pos lt; simp at lt; omega
      · rw [ite_eq_right full] at more
        have flat := (ih _).mp more
        have size := flat.size
        have total := flat.total
        have last := flat.last
        simp only [State.after] at size total last
        refine ⟨nofun, ?_, ?_, ?_, ?_, ?_⟩
        · intro z g hg; cases hg; exact fits.first z
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact fits.holds
          · exact flat.holds g hg
        · rw [data]; omega
        · rw [bytes]; omega
        · intro k pos lt
          obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [taken]
          cases k with
          | zero => have := fits.room; simp [Frames.data]; omega
          | succ k =>
            have := last (k + 1) (by omega) (by simpa using lt)
            omega
    · intro flat
      have size := flat.size
      have total := flat.total
      rw [data] at size
      rw [bytes] at total
      refine ⟨⟨flat.holds f (by simp), fun z => flat.first z f rfl, by omega, by omega⟩, ?_⟩
      by_cases full : s.produced + f.2.length = s.declared
      · rw [ite_eq_left full]
        refine Classical.byContradiction fun more => ?_
        have := flat.last 1 (by decide) (by
          have := List.length_pos_iff.mpr more; simp only [List.length_cons]; omega)
        rw [taken 0] at this
        omega
      · rw [ite_eq_right full, ih]
        refine ⟨?_, ?_, fun g hg => flat.holds g (List.mem_cons_of_mem _ hg), ?_, ?_, ?_⟩
        · rintro rfl
          rw [show (Frames.data []).length = 0 from rfl] at size
          omega
        · intro z; simp only [State.after] at z; omega
        · simp only [State.after]; omega
        · simp only [State.after]; omega
        · intro k pos lt
          have := flat.last (k + 1) (by omega) (by simpa using lt)
          rw [taken] at this
          simp only [State.after]; omega

end SnappyAsm.Spec.Receive
