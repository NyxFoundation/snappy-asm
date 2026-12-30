module

public import SnappyAsm.Spec.CrcTable

@[expose] public section
namespace SnappyAsm.Spec

theorem fixed_flatMap_chunk {α β : Type} (xs : List α) (f : α → List β)
    (width index : Nat) (h : index < xs.length)
    (hlen : ∀ x ∈ xs, (f x).length = width) :
    ((xs.flatMap f).drop (width * index)).take width = f xs[index] := by
  induction xs generalizing index with
  | nil => simp at h
  | cons x xs ih =>
    have hx := hlen x List.mem_cons_self
    cases index with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ index =>
      have hi : index < xs.length := by simpa using h
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [Nat.mul_succ, List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
      rw [show width * index + width - (f x).length = width * index by omega]
      exact ih index hi (fun y hy => hlen y (List.mem_cons_of_mem _ hy))

theorem crcTableBytes_entry (slice index : Nat) (hs : slice < 16) (hi : index < 256) :
    (crcTableBytes.drop (4 * (256 * slice + index))).take 4 =
      Int.toBytes 4 (crcTableEntry slice index).toInt := by
  unfold crcTableBytes
  rw [fixed_flatMap_chunk _ _ 4 (256 * slice + index) (by simp; omega)
    (by intro x hx; exact Int.toBytes_length _ _)]
  simp only [List.getElem_range]
  congr 2
  · congr 1 <;> omega

theorem crcTableBytes_word (slice index : Nat) (hs : slice < 16) (hi : index < 256) :
    BitVec.ofInt 32 (Int.ofBytes ((crcTableBytes.drop (4 * (256 * slice + index))).take 4)) =
      crcTableEntry slice index := by
  rw [crcTableBytes_entry slice index hs hi, BitVec.ofInt_ofBytes_toBytes 32 4 rfl]

end SnappyAsm.Spec
