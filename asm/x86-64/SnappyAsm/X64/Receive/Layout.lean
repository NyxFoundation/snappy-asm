import SnappyAsm.X64.Receive.Steps

/-! # Where the pieces of the step are -/

namespace SnappyAsm.X64.Receive

open Kraken.X64
open Frame

theorem step_length : stepCode.length = 206 := by decide +kernel

/-- What `stepCode` holds, the whole program holds at the same place. -/
theorem here_of {i : Nat} {code : Program} (h : Here stepCode i code)
    (bound : i + code.length ≤ 206) : Here program i code := by
  intro j hj
  rw [program, List.getElem?_append_left (by rw [step_length]; omega)]
  exact h j hj

theorem entry_here : Here program 0 entry := here_of (Here.of_eq (by decide +kernel)) (by decide)
theorem length_here : Here program 8 lengthCode := here_of (Here.of_eq (by decide +kernel)) (by decide)
theorem header_here : Here program 44 headerCode := here_of (Here.of_eq (by decide +kernel)) (by decide)
theorem body_here : Here program 94 bodyCode := here_of (Here.of_eq (by decide +kernel)) (by decide)
theorem size_here : Here program 110 sizeCode := here_of (Here.of_eq (by decide +kernel)) (by decide)
theorem data_here : Here program 152 dataCode := here_of (Here.of_eq (by decide +kernel)) (by decide)
theorem results_here : Here program 182 results := here_of (Here.of_eq (by decide +kernel)) (by decide)

/-- A label of `stepCode` is where it is there. -/
theorem label_of {l : String} {k : Nat} (h : stepCode.findIdx? (·.isLabel l) = some k) :
    program.findIdx? (·.isLabel l) = some k := by
  rw [program, List.findIdx?_append, h]
  rfl

theorem digit_label : program.findIdx? (·.isLabel (label "digit")) = some 14 := label_of (by decide +kernel)
theorem digits_label : program.findIdx? (·.isLabel (label "digits")) = some 35 := label_of (by decide +kernel)
theorem header_label : program.findIdx? (·.isLabel (label "header")) = some 44 := label_of (by decide +kernel)
theorem sized_label : program.findIdx? (·.isLabel (label "sized")) = some 54 := label_of (by decide +kernel)
theorem within_label : program.findIdx? (·.isLabel (label "within")) = some 71 := label_of (by decide +kernel)
theorem other_label : program.findIdx? (·.isLabel (label "other")) = some 77 := label_of (by decide +kernel)
theorem accepted_label : program.findIdx? (·.isLabel (label "accepted")) = some 84 := label_of (by decide +kernel)
theorem body_label : program.findIdx? (·.isLabel (label "body")) = some 94 := label_of (by decide +kernel)
theorem data_label : program.findIdx? (·.isLabel (label "data")) = some 110 := label_of (by decide +kernel)
theorem varint_label : program.findIdx? (·.isLabel (label "varint")) = some 123 := label_of (by decide +kernel)
theorem varint_byte_label : program.findIdx? (·.isLabel (label "varint_byte")) = some 132 := label_of (by decide +kernel)
theorem sized_data_label : program.findIdx? (·.isLabel (label "sized_data")) = some 140 := label_of (by decide +kernel)
theorem stored_label : program.findIdx? (·.isLabel (label "stored")) = some 170 := label_of (by decide +kernel)
theorem compare_label : program.findIdx? (·.isLabel (label "compare")) = some 172 := label_of (by decide +kernel)
theorem next_label : program.findIdx? (·.isLabel (label "next")) = some 182 := label_of (by decide +kernel)
theorem done_label : program.findIdx? (·.isLabel (label "done")) = some 193 := label_of (by decide +kernel)
theorem room_label : program.findIdx? (·.isLabel (label "room")) = some 196 := label_of (by decide +kernel)
theorem rejected_label : program.findIdx? (·.isLabel (label "rejected")) = some 201 := label_of (by decide +kernel)
theorem return_label : program.findIdx? (·.isLabel (label "return")) = some 203 := label_of (by decide +kernel)

/-! ## The programs it calls -/

theorem checksum_label :
    program.findIdx? (·.isLabel (CrcFold.symbol false)) = some 206 := by decide +kernel
theorem copy_label :
    program.findIdx? (·.isLabel (CrcFold.symbol true)) = some (206 + 298) := by decide +kernel
theorem decoder_label :
    program.findIdx? (·.isLabel Block.symbol) = some (206 + (298 + 327)) := by decide +kernel

theorem checksum_closed (copy : Bool) : (CrcFold.program copy).LabelClosed := by
  cases copy <;> decide +kernel
theorem decoder_closed : Block.program.LabelClosed := by decide +kernel

theorem append_closed {a b : Program} (ha : a.LabelClosed) (hb : b.LabelClosed) : (a ++ b).LabelClosed := by
  intro l hl
  simp only [Kraken.X64.Program.usedLabels, Kraken.Program.labels, List.flatMap_append,
    List.filterMap_append, List.mem_append] at hl ⊢
  rcases hl with h | h
  · exact .inl (ha h)
  · exact .inr (hb h)

end SnappyAsm.X64.Receive
