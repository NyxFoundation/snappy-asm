import SnappyAsm.X64.Block.AcceptedBody

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec.Block
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem setup_body (s : MachineData) (C B output : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (header : SnappyAsm.Spec.Block.Length.Decoded)
    (decoded : SnappyAsm.Spec.Block.Length.decode B = .ok header)
    (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat)
    (hO : output.length = (qwordAt C 13).toNat) (hdi : s.regs.rdi.toBitVec = p)
    (cursor : s.regs.rsi.toBitVec = qwordAt C 10 + .ofNat 64 header.consumed)
    (finish : s.regs.rdx.toBitVec = qwordAt C 10 + .ofNat 64 B.length)
    (value : s.regs.r10.toBitVec = .ofNat 64 header.value) (parked : Unparked s s.regs)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
      (Eq (output.At (qwordAt C 12)) ⋆ (tagTable ⋆ R)))) :
    Eventually (step1 exe) (ExecutePost s C B output p R) ⟨s, (exe).addrOf 43⟩ := by
  have bound := (Length.result_bounds B header.value header.consumed
    (by simp only [Length.result, decoded])).1
  have valueNat : s.regs.r10.toNat = header.value := by
    change s.regs.r10.toBitVec.toNat = _
    rw [value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine eventually_trans _ _ _ _ (setup_exec s C p _ hC hdi hm) ?_
  rintro st ⟨f, state⟩
  rw [valueNat] at state
  by_cases capacity : (qwordAt C 13).toNat < header.value
  · rw [ite_eq_left capacity] at state
    cases state
    refine eventually_weaken _ _ _ _ ?_ (capacity_exit _)
    rintro st ⟨saved, memory, pc, values⟩
    have model : decode B (qwordAt C 13).toNat = ⟨.capacity, [], 0⟩ := by
      simp only [decode, decoded, capacity, ↓reduceIte]
    refine ⟨saved, pc, ?_, ?_⟩
    · exact ⟨output, .untouched B output _ (by rw [model]), by rw [memory]; exact hm⟩
    · simpa [model, Status.code] using values
  · rw [ite_eq_right capacity] at state
    cases state
    let ready := stateOf s (((s.regs.set64 .rax (qwordAt C 13)).set64 .r8
      (qwordAt C 12)).set64 .r9 (qwordAt C 12)) f s.dmem
    have registers : BodyRegisters ready (qwordAt C 10) (qwordAt C 12)
        B.length 0 header.value header.consumed := by
      refine ⟨cursor, finish, ?_, rfl, ?_⟩
      · change qwordAt C 12 = qwordAt C 12 + 0#64
        exact (BitVec.add_zero _).symm
      · change s.regs.r10.toBitVec = .ofNat 64 (header.value - 0)
        simpa only [Nat.sub_zero] using value
    exact accepted_body ready C B output p R header decoded (by omega) hC hB hO hdi registers
      ⟨parked.rbx, parked.r12, parked.r13, parked.r14, parked.r15⟩ hm

end
end SnappyAsm.X64.Block
