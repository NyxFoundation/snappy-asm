import SnappyAsm.Spec.Receive.Step
import SnappyAsm.Spec.Block.Written

/-! # One frame, read by two steps -/

namespace SnappyAsm.Spec.Receive

/-- How a run goes on after a reply. -/
def follow (out rest : List UInt8) : Reply → Outcome
  | .input s need bytes => run s need (out ++ bytes) rest
  | .done _ bytes => .done (out ++ bytes) rest
  | .room _ => .rejected
  | .rejected => .rejected

theorem follow_unless {c : Prop} [Decidable c] {out rest data tail : List UInt8} {r : Reply}
    (h : follow out rest (if c then .rejected else r) = .done data tail) :
    ¬ c ∧ follow out rest r = .done data tail := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

theorem run_step (s : State) (need : Nat) (out unit rest : List UInt8) (h : unit.length = need)
    (pos : 0 < need) :
    run s need out (unit ++ rest) = follow out rest (step s unit s.declared) := by
  rw [run]
  have : 0 < need ∧ need ≤ (unit ++ rest).length := ⟨pos, by simp; omega⟩
  subst h
  rw [dite_eq_left this, List.take_left' rfl, List.drop_left' rfl]
  cases step s unit s.declared <;> rfl

theorem run_dry (s : State) (need : Nat) (out stream : List UInt8) (h : stream.length < need) :
    run s need out stream = .waiting s need out stream := by
  rw [run, dite_eq_right (by omega)]

theorem readU24_bytes (a b c : UInt8) :
    byteAt (readU24 a b c) 0 = a ∧ byteAt (readU24 a b c) 8 = b ∧ byteAt (readU24 a b c) 16 = c := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [byteAt, readU24, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and]
    have h1 : ¬ 8 + i < 8 := by omega
    have h2 : ¬ 16 + i < 8 := by omega
    have h3 : ¬ 16 + i - 8 < 8 := by omega
    have h4 : 8 + i - 8 = i := by omega
    have h5 : 16 + i - 8 - 8 = i := by omega
    have h6 : i < 64 := by omega
    have h7 : 8 + i < 64 := by omega
    have h8 : 16 + i < 64 := by omega
    simp [hi, h1, h2, h3, h4, h5, h6, h7, h8]

theorem size_bytes (n : Nat) (h : n < 2 ^ 24) :
    (readU24 (byteAt (.ofNat 64 n) 0) (byteAt (.ofNat 64 n) 8) (byteAt (.ofNat 64 n) 16)).toNat = n := by
  rw [u24_roundtrip _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem decode_ok_value (input : List UInt8) (count : Nat)
    (h : (Block.decode input count).status = .ok) :
    ∃ header, Block.Length.decode input = .ok header ∧ header.value ≤ count ∧
      (Block.decode input count).output.length = header.value ∧
      Block.decode input header.value = Block.decode input count := by
  unfold Block.decode at h ⊢
  cases e : Block.Length.decode input with
  | error x => simp [e] at h
  | ok header =>
    simp only [e] at h ⊢
    by_cases big : header.value > count
    · simp [big] at h
    · simp only [big, ite_false] at h ⊢
      exact ⟨header, rfl, by omega, Block.body_ok_length _ _ _ _ h, by simp⟩

/-- The state after a frame. -/
def State.after (s : State) (f : Frame) (data : List UInt8) : State :=
  { s with phase := .header, produced := s.produced + data.length,
           total := s.total + 4 + f.body.length, kind := f.kind.toNat }

/-- What a well-formed frame does where there is room for it. -/
structure Fits (s : State) (f : Frame) (data : List UInt8) : Prop where
  holds : f.Holds data
  first : s.total = 0 → f.kind = 255
  total : s.total + 4 + f.body.length ≤ limit s.declared
  room : s.produced + data.length ≤ s.declared

theorem kind_eq (k : UInt8) (n : Nat) (h : n < 256) : k = UInt8.ofNat n ↔ k.toNat = n := by
  constructor
  · rintro rfl; simp; omega
  · intro e; rw [← e]; simp

theorem run_frame (s : State) (out rest data : List UInt8) (f : Frame) (hs : s.phase = .header)
    (h : Fits s f data) :
    run s 4 out (f.bytes ++ rest) =
      if s.produced + data.length = s.declared then .done (out ++ data) rest
      else run (s.after f data) 4 (out ++ data) rest := by
  obtain ⟨⟨small, shape⟩, first, total, room⟩ := h
  have k255 := kind_eq f.kind 255 (by decide)
  have k0 := kind_eq f.kind 0 (by decide)
  have k1 := kind_eq f.kind 1 (by decide)
  have kb := f.kind.toNat_lt
  change f.kind = 255 ↔ _ at k255
  change f.kind = 0 ↔ _ at k0
  change f.kind = 1 ↔ _ at k1
  have small' : f.body.length < 2 ^ 24 := by unfold maxBody at small; omega
  have split : f.bytes ++ rest = [f.kind, byteAt (.ofNat 64 f.body.length) 0,
    byteAt (.ofNat 64 f.body.length) 8, byteAt (.ofNat 64 f.body.length) 16] ++ (f.body ++ rest) := rfl
  rw [split, run_step s 4 out _ _ rfl (by decide)]
  simp only [step, hs, headerStep, size_bytes _ small']
  rw [ite_eq_right (by rintro ⟨a, b⟩; exact b (k255.mp (first a))), ite_eq_right (by omega)]
  have finish (s' : State) (e : s'.produced = s.produced + data.length) (d : s'.declared = s.declared)
      (e' : { s' with phase := Phase.header } = s.after f data) :
      follow out rest (next s' data) = if s.produced + data.length = s.declared then .done (out ++ data) rest
        else run (s.after f data) 4 (out ++ data) rest := by
    by_cases c : s.produced + data.length = s.declared
    · rw [show next s' data = .done s' data by unfold next; rw [e, d, ite_eq_left c], ite_eq_left c]; rfl
    · rw [show next s' data = .input (s.after f data) 4 data by
        unfold next; rw [ite_eq_right (by rw [e, d]; exact c), e'], ite_eq_right c]; rfl
  by_cases c255 : f.kind = 255
  · rw [ite_eq_left c255] at shape
    obtain ⟨body, rfl⟩ := shape
    have n255 := k255.mp c255
    have len : f.body.length = 6 := by rw [body]; rfl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show ∀ s' n, follow out (f.body ++ rest) (.input s' n []) = run s' n out (f.body ++ rest) from
      fun _ _ => congrArg (run _ _ · _) (List.append_nil out)]
    rw [run_step _ f.body.length _ _ _ rfl (by omega)]
    simp only [step, bodyStep, n255, body, ite_true]
    rw [← body]
    exact finish ⟨.body, s.cap, s.declared, s.index, s.produced, s.total + 4 + f.body.length, 255⟩
      rfl rfl (by simp [State.after, n255])
  rw [ite_eq_right c255] at shape
  have n255 : f.kind.toNat ≠ 255 := fun h => c255 (k255.mpr h)
  have data_step (crc count : Nat) (got : Option (List UInt8)) (hg : got = some data)
      (hc : count = data.length) (hd : data.length ≤ maxBlock) (hcrc : (maskedCrc32c data).toNat = crc)
      (s' : State) (e : s'.produced = s.produced) (d : s'.declared = s.declared) :
      dataStep s' crc count s'.declared got = next { s' with produced := s'.produced + data.length } data := by
    subst hg hc
    unfold dataStep
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [hcrc, ite_true]
  by_cases c0 : f.kind = 0
  · rw [ite_eq_left c0] at shape
    obtain ⟨⟨four, block', crc⟩, consumed, decoded⟩ := shape
    have n0 := k0.mp c0
    obtain ⟨header, hv, -, hl, hsame⟩ := decode_ok_value (f.body.drop 4) data.length (congrArg Block.Result.status decoded)
    rw [decoded] at hl hsame
    simp only at hl
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show ∀ s' n, follow out (f.body ++ rest) (.input s' n []) = run s' n out (f.body ++ rest) from
      fun _ _ => congrArg (run _ _ · _) (List.append_nil out)]
    rw [run_step _ f.body.length _ _ _ rfl (by omega)]
    simp only [step, bodyStep, n0, hv]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      data_step _ _ _ (by simp [block, hsame]) hl.symm block' crc.symm ⟨.body, s.cap, s.declared, s.index, s.produced, s.total + 4 + f.body.length, 0⟩ rfl rfl]
    exact finish ⟨.body, s.cap, s.declared, s.index, s.produced + _, s.total + 4 + f.body.length, 0⟩ rfl rfl (by simp [State.after, n0])
  rw [ite_eq_right c0] at shape
  have n0 : f.kind.toNat ≠ 0 := fun h => c0 (k0.mpr h)
  by_cases c1 : f.kind = 1
  · rw [ite_eq_left c1] at shape
    obtain ⟨⟨four, block', crc⟩, rfl⟩ := shape
    have n1 := k1.mp c1
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show ∀ s' n, follow out (f.body ++ rest) (.input s' n []) = run s' n out (f.body ++ rest) from
      fun _ _ => congrArg (run _ _ · _) (List.append_nil out)]
    rw [run_step _ f.body.length _ _ _ rfl (by omega)]
    simp only [step, bodyStep, n1]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left trivial,
      data_step _ _ _ rfl rfl block' crc.symm ⟨.body, s.cap, s.declared, s.index, s.produced, s.total + 4 + f.body.length, 1⟩ rfl rfl]
    exact finish ⟨.body, s.cap, s.declared, s.index, s.produced + _, s.total + 4 + f.body.length, 1⟩ rfl rfl (by simp [State.after, n1])
  rw [ite_eq_right c1] at shape
  have n1 : f.kind.toNat ≠ 1 := fun h => c1 (k1.mpr h)
  obtain ⟨high, rfl⟩ := shape
  rw [ite_eq_right (by omega)]
  by_cases empty : f.body.length = 0
  · have none : f.body = [] := List.eq_nil_of_length_eq_zero empty
    rw [ite_eq_left empty, show f.body ++ rest = rest by rw [none]; rfl]
    have := finish ⟨.body, s.cap, s.declared, s.index, s.produced, s.total + 4 + f.body.length, f.kind.toNat⟩ rfl rfl (by simp [State.after])
    exact this
  · rw [ite_eq_right empty]
    rw [show ∀ s' n, follow out (f.body ++ rest) (.input s' n []) = run s' n out (f.body ++ rest) from
      fun _ _ => congrArg (run _ _ · _) (List.append_nil out)]
    rw [run_step _ f.body.length _ _ _ rfl (by omega)]
    simp only [step, bodyStep, n255, ite_false]
    rw [ite_eq_left (by omega)]
    exact finish ⟨.body, s.cap, s.declared, s.index, s.produced, s.total + 4 + f.body.length, f.kind.toNat⟩ rfl rfl (by simp [State.after])

/-- Only a well-formed frame lets the run go on to the end of a message. -/
theorem frame_of_run (s : State) (out stream data rest : List UInt8) (hs : s.phase = .header)
    (room : s.produced ≤ s.declared) (h : run s 4 out stream = .done data rest) :
    ∃ f new tail, stream = f.bytes ++ tail ∧ Fits s f new := by
  by_cases dry : stream.length < 4
  · rw [run_dry _ _ _ _ dry] at h; cases h
  obtain ⟨k, a, b, c, tail, rfl⟩ : ∃ k a b c tail, stream = k :: a :: b :: c :: tail := by
    match stream, dry with
    | k :: a :: b :: c :: tail, _ => exact ⟨k, a, b, c, tail, rfl⟩
    | [], h | [_], h | [_, _], h | [_, _, _], h => exact absurd (by simp) h
  have k255 := kind_eq k 255 (by decide)
  have k0 := kind_eq k 0 (by decide)
  have k1 := kind_eq k 1 (by decide)
  change k = 255 ↔ _ at k255
  change k = 0 ↔ _ at k0
  change k = 1 ↔ _ at k1
  have bytes := readU24_bytes a b c
  have sizeBound := readU24_bound a b c
  have back : BitVec.ofNat 64 (readU24 a b c).toNat = readU24 a b c := BitVec.ofNat_toNat _ _ |>.trans (by simp)
  change run s 4 out ([k, a, b, c] ++ tail) = _ at h
  rw [run_step s 4 out _ _ rfl (by decide)] at h
  simp only [step, hs, headerStep] at h
  generalize hn : (readU24 a b c).toNat = n at h sizeBound back
  obtain ⟨first, h⟩ := follow_unless h
  obtain ⟨bound, h⟩ := follow_unless h
  obtain ⟨kinds, h⟩ := follow_unless h
  have frameBytes (body tail' : List UInt8) (hl : body.length = n) (ht : tail = body ++ tail') :
      k :: a :: b :: c :: tail = (Frame.mk k body).bytes ++ tail' := by
    simp [Frame.bytes, hl, back, bytes, ht]
  have firstKind : s.total = 0 → k = 255 := fun z => k255.mpr (Classical.byContradiction fun c => first ⟨z, c⟩)
  by_cases empty : n = 0
  · refine ⟨⟨k, []⟩, [], tail, frameBytes [] tail (by simp [empty]) rfl, ⟨⟨by simp [maxBody], ?_⟩, firstKind, ?_, by simpa using room⟩⟩
    · have : ¬ k = 255 := fun e => by have := k255.mp e; omega
      have : ¬ k = 0 := fun e => by have := k0.mp e; omega
      have : ¬ k = 1 := fun e => by have := k1.mp e; omega
      rw [ite_eq_right ‹_›, ite_eq_right ‹_›, ite_eq_right ‹_›]
      have := fun e => ‹¬ k = 255› (k255.mpr e)
      have := fun e => ‹¬ k = 0› (k0.mpr e)
      have := fun e => ‹¬ k = 1› (k1.mpr e)
      exact ⟨by simp only; omega, rfl⟩
    · simp only [List.length_nil]; omega
  rw [ite_eq_right empty] at h
  simp only [follow, List.append_nil] at h
  by_cases dry : tail.length < n
  · rw [run_dry _ _ _ _ dry] at h; cases h
  have len : (tail.take n).length = n := by simp; omega
  rw [← List.take_append_drop n tail, run_step _ n _ _ _ len (by omega)] at h
  have found (new : List UInt8) (holds : (Frame.mk k (tail.take n)).Holds new)
      (fits : s.produced + new.length ≤ s.declared) :
      ∃ f new tail', k :: a :: b :: c :: tail = f.bytes ++ tail' ∧ Fits s f new :=
    ⟨⟨k, tail.take n⟩, new, tail.drop n, frameBytes _ _ len (List.take_append_drop n tail).symm,
      ⟨holds, firstKind, by simp only [len]; omega, fits⟩⟩
  have small : (Frame.mk k (tail.take n)).body.length ≤ maxBody := by simp only [len]; omega
  generalize tail.take n = body at h len found small
  simp only [step, bodyStep] at h
  by_cases c255 : k = 255
  · have := k255.mp c255
    rw [ite_eq_left this] at h
    by_cases m : body = magic
    · exact found [] ⟨small, by simp [c255, m]⟩ (by simpa using room)
    · rw [ite_eq_right m] at h; cases h
  rw [ite_eq_right (fun e => c255 (k255.mpr e))] at h
  by_cases c0 : k = 0
  · have n0 := k0.mp c0
    simp only [n0] at h kinds
    rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h
    cases hv : Block.Length.decode (body.drop 4) with
    | error e => rw [hv] at h; cases h
    | ok header =>
    rw [hv] at h
    unfold dataStep at h
    obtain ⟨size, h⟩ := follow_unless h
    dsimp only at size
    rw [ite_eq_right (by dsimp only; omega)] at h
    cases hd : block (body.drop 4) header.value with
    | none => rw [hd] at h; cases h
    | some new =>
    rw [hd] at h
    simp only at h
    by_cases crc : (maskedCrc32c new).toNat = Block.littleEndian (body.take 4)
    · have ok : (Block.decode (body.drop 4) header.value).status = .ok := by
        refine Classical.byContradiction fun bad => ?_
        simp only [block, bad, ite_false] at hd
        cases hd
      have out : (Block.decode (body.drop 4) header.value).output = new := by
        simp only [block, ok, ite_true, Option.some.injEq] at hd; exact hd
      obtain ⟨header', hv', -, hl, -⟩ := decode_ok_value _ _ ok
      obtain rfl : header = header' := by rw [hv] at hv'; exact Except.ok.inj hv'
      rw [out] at hl
      refine found new ⟨small, ?_⟩ (by omega)
      rw [ite_eq_right c255, ite_eq_left c0]
      refine ⟨⟨by simp only [len]; omega, by omega, crc.symm⟩, (Block.decode (body.drop 4) header.value).consumed, ?_⟩
      rw [hl, ← ok, ← out]
    · rw [ite_eq_right crc] at h; cases h
  by_cases c1 : k = 1
  · have n1 := k1.mp c1
    simp only [n1] at h kinds
    rw [ite_eq_right (by decide), ite_eq_left trivial] at h
    unfold dataStep at h
    obtain ⟨size, h⟩ := follow_unless h
    dsimp only at size
    rw [ite_eq_right (by dsimp only; omega)] at h
    simp only at h
    by_cases crc : (maskedCrc32c (body.drop 4)).toNat = Block.littleEndian (body.take 4)
    · refine found (body.drop 4) ⟨small, ?_⟩ (by omega)
      rw [ite_eq_right c255, ite_eq_right c0, ite_eq_left c1]
      exact ⟨⟨by simp only [len]; omega, by omega, crc.symm⟩, rfl⟩
    · rw [ite_eq_right crc] at h; cases h
  have n0 : k.toNat ≠ 0 := fun e => c0 (k0.mpr e)
  have n1 : k.toNat ≠ 1 := fun e => c1 (k1.mpr e)
  refine found [] ⟨small, ?_⟩ (by simpa using room)
  rw [ite_eq_right c255, ite_eq_right c0, ite_eq_right c1]
  exact ⟨by simp only; omega, rfl⟩

end SnappyAsm.Spec.Receive
