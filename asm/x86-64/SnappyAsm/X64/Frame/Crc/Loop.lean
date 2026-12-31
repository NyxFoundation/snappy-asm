import SnappyAsm.X64.Frame.Crc.TailLoop

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

def loopStart (n : Nat) : Nat := if n < 16 then 60 else 3

theorem split_sixteen {m : Mem 64} (B : List UInt8) (p table : BitVec 64)
    (R : Mem 64 → Prop) (hl : 16 ≤ B.length) (hu : B.length ≤ 2 ^ 64)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (crcTableBytes.At table) ⋆ R)) :
    m =⋆ Eq ((B.drop 16).At (p + 16#64)) ⋆
      (Eq (crcTableBytes.At table) ⋆ (Eq ((B.take 16).At p) ⋆ R)) := by
  have hx : B = B.take 16 ++ B.drop 16 := (List.take_append_drop 16 B).symm
  rw [hx, Mem.At_append_sep _ _ _ (by rw [List.length_take, List.length_drop]; omega),
    sep_assoc, List.length_take, Nat.min_eq_left hl, sep_comm_l,
    sep_comm_l (Eq ((B.take 16).At p))] at hm
  exact hm

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem loop_exec (B : List UInt8) (p table : BitVec 64) (R : Mem 64 → Prop)
    (s : MachineData) (c : BitVec 32) (hl : B.length < 2 ^ 64)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (crcTableBytes.At table) ⋆ R))
    (hsi : s.regs.rsi.toBitVec = p) (hn : s.regs.r11.toBitVec = .ofNat 64 B.length)
    (hc : s.regs.r10.toBitVec = c.zeroExtend 64) (hp : s.regs.r8.toBitVec = table) :
    Eventually (step1 exe)
      (fun st => loopSaved st.data = loopSaved s ∧ st.pc = (exe).addrOf 71 ∧
        st.data.regs.r10.toBitVec = (crcBytes c B).zeroExtend 64)
      ⟨s, (exe).addrOf (loopStart B.length)⟩ := by
  induction hlen : B.length using Nat.strongRecOn generalizing B p R s c with
  | ind n ih =>
    subst n
    by_cases hsmall : B.length < 16
    · simpa only [loopStart, hsmall, ↓reduceIte] using
        tail_loop_exec B p table R s c hl hm hsi hn hc hp
    have hlarge : 16 ≤ B.length := by omega
    simp only [loopStart, hsmall, ↓reduceIte]
    refine eventually_trans _ _ _ _ (bulk_exec s B p table R hm hlarge (by omega) hsi hp c hc) ?_
    rintro ⟨u, pc⟩ ⟨hu, rfl, hvalue⟩
    refine eventually_trans _ _ _ _ (bulk_advance_exec u) ?_
    rintro ⟨v, pc⟩ ⟨hv, hpc, hptr, hcount, hcrc⟩
    have hk : loopSaved v = loopSaved s := hv.trans (loop_of_work hu)
    have hmem : v.dmem = s.dmem := by
      have hh := congrArg MachineData.dmem hk
      exact hh
    have htable : v.regs.r8.toBitVec = table :=
      (congrArg (fun x => x.regs.r8.toBitVec) hk).trans hp
    have ptr : v.regs.rsi.toBitVec = p + 16#64 := by
      have hi : u.regs.rsi.toBitVec = s.regs.rsi.toBitVec :=
        congrArg (fun x => x.regs.rsi.toBitVec) hu
      rw [hptr, hi, hsi]
    have originalCount : u.regs.r11.toBitVec = .ofNat 64 B.length :=
      (congrArg (fun x => x.regs.r11.toBitVec) hu).trans hn
    have remaining : u.regs.r11.toBitVec - 16#64 = .ofNat 64 (B.drop 16).length := by
      rw [originalCount, count_sub B.length 16 hlarge, List.length_drop]
    have count : v.regs.r11.toBitVec = .ofNat 64 (B.drop 16).length := hcount.trans remaining
    have hrem : (B.drop 16).length < 2 ^ 64 := by simp; omega
    dsimp only at hpc
    rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem] at hpc
    subst pc
    refine eventually_weaken _ _ _ _ ?_ (ih (B.drop 16).length (by simp; omega)
      (B.drop 16) (p + 16#64) _ v (crcBytes c (B.take 16)) hrem
      (split_sixteen B p table R hlarge (by omega) (hmem ▸ hm)) ptr count
      ((congrArg UInt64.toBitVec hcrc).trans hvalue) htable rfl)
    rintro st ⟨hkeep, hpc', hout⟩
    refine ⟨hkeep.trans hk, hpc', ?_⟩
    rw [← crcBytes_append, List.take_append_drop] at hout
    exact hout

end
end SnappyAsm.X64.Frame.Crc
