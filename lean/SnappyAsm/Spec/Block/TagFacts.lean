import SnappyAsm.Spec.Block.TagTable
import SnappyAsm.Spec.Block.Bounds
import SnappyAsm.Spec.CrcSerialization

/-! # What the tag table holds, and why it agrees with `readTag` -/

namespace SnappyAsm.Spec.Block

theorem tagTableBytes_entry (tag : Nat) (small : tag < 256) :
    BitVec.ofInt 64 (Int.ofBytes ((tagTableBytes.drop (8 * tag)).take 8)) = tagEntry tag := by
  unfold tagTableBytes
  rw [fixed_flatMap_chunk _ _ 8 tag (by simpa using small)
    (by intro x _; exact Int.toBytes_length _ _)]
  simp only [List.getElem_range]
  exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

set_option maxRecDepth 10000 in
/-- The three fields, cut out as the program does; checked by the kernel for every tag byte. -/
theorem tagEntry_fields (tag : Nat) (small : tag < 256) :
    tagEntry tag >>> 32 = .ofNat 64 (tagFields tag).mask ∧
    tagEntry tag &&& 65535#64 = .ofNat 64 (tagFields tag).base ∧
    (tagEntry tag >>> 16) &&& 255#64 = .ofNat 64 (tagFields tag).length := by
  have all : ∀ value : Fin 256,
      tagEntry value.val >>> 32 = .ofNat 64 (tagFields value.val).mask ∧
      tagEntry value.val &&& 65535#64 = .ofNat 64 (tagFields value.val).base ∧
      (tagEntry value.val >>> 16) &&& 255#64 = .ofNat 64 (tagFields value.val).length := by decide
  exact all ⟨tag, small⟩

/-- The offset the program computes from the tag byte and the four bytes after it. -/
def fastOffset (tag word : Nat) : Nat :=
  (tagFields tag).base + word % ((tagFields tag).mask + 1)

theorem masked_word (tag word : Nat) :
    BitVec.ofNat 64 word &&& .ofNat 64 (tagFields tag).mask =
      .ofNat 64 (word % ((tagFields tag).mask + 1)) := by
  have widths : (tagFields tag).mask = 2 ^ 0 - 1 ∨ (tagFields tag).mask = 2 ^ 8 - 1 ∨
      (tagFields tag).mask = 2 ^ 16 - 1 := by
    unfold tagFields; repeat' split
    all_goals simp
  have cut (n : Nat) (small : n ≤ 64) : BitVec.ofNat 64 word &&& .ofNat 64 (2 ^ n - 1) =
      .ofNat 64 (word % (2 ^ n - 1 + 1)) := by
    have one : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have top : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) small
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 2 ^ n - 1 < 2 ^ 64 by omega), Nat.and_two_pow_sub_one_eq_mod,
      Nat.sub_add_cancel one, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 small),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) top)]
  rcases widths with h | h | h <;> rw [h]
  · exact cut 0 (by decide)
  · exact cut 8 (by decide)
  · exact cut 16 (by decide)

theorem littleEndian_low (bytes : List UInt8) (count more : Nat) :
    littleEndian (bytes.take (count + more)) % 256 ^ count = littleEndian (bytes.take count) := by
  induction count generalizing bytes with
  | zero => simp [littleEndian, Nat.mod_one]
  | succ count ih =>
    cases bytes with
    | nil => simp [littleEndian]
    | cons byte rest =>
      have small := byte.toNat_lt
      have low := ih rest
      have bound := littleEndian_bound (rest.take count)
      rw [show count + 1 + more = (count + more) + 1 by omega, List.take_succ_cons,
        List.take_succ_cons]
      simp only [littleEndian]
      rw [← low, Nat.pow_succ, Nat.mul_comm (256 ^ count) 256, Nat.add_mod,
        Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small
          (Nat.le_mul_of_pos_right 256 (Nat.pow_pos (by decide)))), Nat.mod_eq_of_lt]
      have := Nat.mod_lt (littleEndian (rest.take (count + more)))
        (show 0 < 256 ^ count from Nat.pow_pos (by decide))
      change _ < 256 at small
      omega

theorem tagFields_literal (byte : UInt8) (rest : List UInt8) (word : Nat)
    (kind : byte.toNat % 4 = 0) (short : byte.toNat / 4 < 60) :
    readTag (byte :: rest) = some ⟨true, (tagFields byte.toNat).length, 0, 1⟩ ∧
      fastOffset byte.toNat word = 16 ∧ (tagFields byte.toNat).length = byte.toNat / 4 + 1 := by
  simp [readTag, tagFields, fastOffset, kind, short, Nat.mod_one]

theorem tagFields_copy (byte : UInt8) (rest : List UInt8) (room : 4 ≤ rest.length)
    (kind : byte.toNat % 4 = 1 ∨ byte.toNat % 4 = 2) :
    readTag (byte :: rest) = some ⟨false, (tagFields byte.toNat).length,
      fastOffset byte.toNat (littleEndian (rest.take 4)), 1 + byte.toNat % 4⟩ := by
  have one := littleEndian_low rest 1 3
  have two := littleEndian_low rest 2 2
  rcases kind with kind | kind
  · simp only [Nat.reduceAdd, Nat.pow_one] at one
    simp [readTag, tagFields, fastOffset, kind, one, Nat.add_comm, show 1 ≤ rest.length by omega]
  · simp only [Nat.reduceAdd, Nat.reducePow] at two
    simp [readTag, tagFields, fastOffset, kind, two, show 2 ≤ rest.length by omega]

theorem other_tag (tag word : Nat) (kind : ¬ (tag % 4 = 0 ∧ tag / 4 < 60))
    (notCopy : ¬ (tag % 4 = 1 ∨ tag % 4 = 2)) : fastOffset tag word = 0 := by
  unfold fastOffset tagFields
  by_cases zero : tag % 4 = 0
  · have long : ¬ tag / 4 < 60 := fun h => kind ⟨zero, h⟩
    simp [zero, long, Nat.mod_one]
  · have one : tag % 4 ≠ 1 := fun h => notCopy (.inl h)
    have two : tag % 4 ≠ 2 := fun h => notCopy (.inr h)
    simp [zero, one, two, Nat.mod_one]

/-- A tag of the fast path produces at most 64 bytes. -/
theorem tagFields_length (tag : Nat) (small : tag < 256) : (tagFields tag).length ≤ 64 := by
  unfold tagFields
  repeat' split
  all_goals simp only []
  all_goals omega

end SnappyAsm.Spec.Block
