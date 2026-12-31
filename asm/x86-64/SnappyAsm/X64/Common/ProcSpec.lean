module

public import Kraken.X64.OmniSemantics

/-! # Procedure specifications

A run of the executable `e` entered at `entry` in a state `t` with `Pre t` reaches the address `ra`
in a state `s` with `Post t s`. Kraken stated procedures this way until it moved to `CallSpec`,
which is about a program and one of its labels; the entry here is an address. -/

public section

open Kraken.X64

@[expose] def Kraken.Executable.ProcSpec (e : Kraken.X64.Executable) (entry ra : Int64)
    (Pre : MachineData → Prop) (Post : MachineData → MachineData → Prop) : Prop :=
  ∀ t : MachineData, Pre t →
    Eventually (step1 e) (fun st => st.pc = ra ∧ Post t st.data) ⟨t, entry⟩
