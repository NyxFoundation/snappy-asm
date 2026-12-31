import SnappyAsm.X64.Block.Header

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
set_option maxRecDepth 10000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem success_header_exec (s : MachineData) :
    Eventually (step1 exe)
      (fun st => Length.saved st.data = Length.saved s ∧
        st.pc = (exe).addrOf 396 ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r10 = s.regs.rax ∧
        st.data.regs.r11.toBitVec = s.regs.rsi.toBitVec - s.regs.r8.toBitVec)
      ⟨s, (exe).addrOf 28⟩ := by
  refine label_step rfl ?_
  refine move_step rfl rfl ?_
  refine move_step rfl rfl ?_
  refine sub_step rfl rfl ?_
  intro f
  refine const_step rfl rfl ?_
  refine jump_step 396 rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def HeaderPost (s : MachineData) (C B : List UInt8) (st : MachineState) : Prop :=
  Length.saved st.data = Length.saved s ∧
  match SnappyAsm.Spec.Block.Length.decode B with
  | .error _ => st.pc = (exe).addrOf 34
  | .ok header =>
    st.pc = (exe).addrOf 396 ∧
    st.data.regs.rsi.toBitVec = qwordAt C 10 + .ofNat 64 header.consumed ∧
    st.data.regs.rdx.toBitVec = qwordAt C 10 + .ofNat 64 B.length ∧
    st.data.regs.r10.toBitVec = .ofNat 64 header.value ∧
    st.data.regs.r11.toBitVec = .ofNat 64 header.consumed

/-- Reuse of the proven five-byte header loop in the exact decoder Program.
No output or context byte is written before capacity validation. -/
theorem header_exec (s : MachineData) (C B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256)
    (hB : B.length = (qwordAt C 11).toNat) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆ R)) :
    Eventually (step1 exe) (HeaderPost s C B) ⟨s, (exe).addrOf 0⟩ := by
  refine eventually_trans _ _ _ _ (Length.initialize_exec s C p _ hC hdi hm) ?_
  rintro ⟨t, pc⟩ ⟨saved, rfl, hsi, hdx, h8⟩
  have memory := congrArg MachineData.dmem saved
  change t.dmem = s.dmem at memory
  have htmem := swap (memory ▸ hm)
  have bound : B.length < 2 ^ 64 := by rw [hB]; exact BitVec.isLt _
  have hend : t.regs.rdx.toBitVec = qwordAt C 10 + .ofNat 64 B.length := by
    simpa only [hB, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hdx
  refine eventually_trans _ _ _ _
    (Length.varint_exec 0 B (qwordAt C 10) _ t (by omega) bound
      (by simpa only [BitVec.add_zero] using hsi) hend htmem) ?_
  rintro ⟨u, pc⟩ ⟨keep, result⟩
  have saved' := (Length.varint_saved keep).trans saved
  cases decoded : SnappyAsm.Spec.Block.Length.decode B with
  | error error =>
    simp only [List.drop_zero, decoded] at result
    exact Eventually.done _ ⟨saved', by simpa only [HeaderPost, decoded] using result⟩
  | ok header =>
    simp only [List.drop_zero, decoded] at result
    obtain ⟨rfl, value, cursor⟩ := result
    have hdx' : u.regs.rdx.toBitVec = qwordAt C 10 + .ofNat 64 B.length :=
      (congrArg (fun v => v.regs.rdx.toBitVec) keep).trans hend
    have h8' : u.regs.r8.toBitVec = qwordAt C 10 :=
      (congrArg (fun v => v.regs.r8.toBitVec) keep).trans h8
    refine eventually_weaken _ _ _ _ ?_ (success_header_exec u)
    rintro st ⟨saved'', pc, si, dx, v, n⟩
    refine ⟨saved''.trans saved', ?_⟩
    simp only [decoded]
    refine ⟨pc, ?_, ?_, ?_, ?_⟩
    · simpa only [si, Nat.zero_add] using cursor
    · exact (congrArg UInt64.toBitVec dx).trans hdx'
    · exact (congrArg UInt64.toBitVec v).trans value
    · rw [n, cursor, Nat.zero_add, h8']
      rw [BitVec.add_comm, BitVec.add_sub_cancel]

end
end SnappyAsm.X64.Block
