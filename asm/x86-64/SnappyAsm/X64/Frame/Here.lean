import SnappyAsm.X64.Common.Program

/-! # A piece of a program

Rules about a piece of code at any place of any program serve every program that holds it. -/

namespace SnappyAsm.X64.Frame

open Kraken.X64

/-- The piece `code` starts at index `i` of `P`. -/
def Here (P : Program) (i : Nat) (code : Program) : Prop :=
  ∀ j, j < code.length → P[i + j]? = code[j]?

theorem Here.left {P : Program} {i : Nat} {a b : Program} (h : Here P i (a ++ b)) : Here P i a := by
  intro j hj
  rw [h j (by simp; omega), List.getElem?_append_left hj]

theorem Here.right {P : Program} {i : Nat} {a b : Program} (h : Here P i (a ++ b)) :
    Here P (i + a.length) b := by
  intro j hj
  rw [Nat.add_assoc, h (a.length + j) (by simp; omega), List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem Here.head {P : Program} {i : Nat} {d : Directive} {code : Program}
    (h : Here P i (d :: code)) : P[i]? = some d := h 0 (by simp)

theorem Here.tail {P : Program} {i : Nat} {d : Directive} {code : Program}
    (h : Here P i (d :: code)) : Here P (i + 1) code := by
  intro j hj
  have := h (j + 1) (by simp; omega)
  rw [show i + 1 + j = i + (j + 1) by omega, this]
  rfl

theorem Here.of_eq {P : Program} {i : Nat} {code : Program}
    (h : (P.drop i).take code.length = code) : Here P i code := by
  intro j hj
  rw [← List.getElem?_drop, ← List.getElem?_take_of_lt (l := P.drop i) hj, h]

end SnappyAsm.X64.Frame
