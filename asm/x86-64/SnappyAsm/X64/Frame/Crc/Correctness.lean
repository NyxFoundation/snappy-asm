import SnappyAsm.X64.Frame.Crc.TableEntry

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec Std.ExtHashMap

set_option maxRecDepth 4096

section
variable [WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem publish_exec (initial s : MachineData) (C B : List UInt8) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hc : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (hk : saved s = saved initial) (ha : s.regs.rax = 0)
    (hv : s.regs.r10.toBitVec = (maskedCrc32c B).zeroExtend 64)
    (hn : s.regs.r11.toBitVec = qwordAt C 11) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆ R)
        ra initial st.data ∧ st.data.regs.rax = 0) ⟨s, (exe).addrOf 87⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (return_exec 87 (by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl) s C p ra R hC hdi hc)
  rintro st ⟨hpc, hr, hax⟩
  refine ⟨hpc, ?_, hax.trans ha⟩
  simpa only [ha, hv, hn, show (0 : UInt64).toBitVec = 0#64 from rfl] using ret_saved hk hr

/-- All input bytes terminate with the original masked CRC, preserving input,
table and arbitrary caller memory. The caller owns the linked immutable table. -/
theorem maskedCrc32c_spec (C B : List UInt8) (p : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hB : B.length = (qwordAt C 11).toNat) :
    (exe).ProcSpec ((exe).addrOf 0) ra
      (fun s => SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At (qwordAt C 10)) ⋆
        (Eq (crcTableBytes.At ((exe).addrOf 91).toBitVec) ⋆ R))) ra s ∧
        s.regs.rdi.toBitVec = p)
      (fun s t => SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskedCrc32c B).zeroExtend 64) (qwordAt C 11)).At p) ⋆
          (Eq (B.At (qwordAt C 10)) ⋆
            (Eq (crcTableBytes.At ((exe).addrOf 91).toBitVec) ⋆ R))) ra s t ∧ t.regs.rax = 0) := by
  rintro s ⟨hc, hdi⟩
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (initialize_exec s C p _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨ht, htm, rfl, hsi, hn, hcrc, hp⟩
  have hb := hm
  rw [sep_comm_l (Eq (C.At p)), sep_comm_l (RetCell ra s.regs.rsp.toBitVec),
    sep_comm_l (Eq (C.At p)), sep_comm_l (RetCell ra s.regs.rsp.toBitVec), ← htm] at hb
  have hlen : B.length < 2 ^ 64 := by rw [hB]; exact BitVec.isLt _
  have hn' : t.regs.r11.toBitVec = .ofNat 64 B.length := by
    rw [hB, BitVec.ofNat_toNat]; exact hn
  have hcount : t.regs.r11.toNat = B.length := by
    change t.regs.r11.toBitVec.toNat = B.length
    rw [hn', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  refine eventually_trans _ _ _ _ (select_exec t) ?_
  rintro ⟨w, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  rw [hcount] at hpc
  subst pc
  refine eventually_trans _ _ _ _ (loop_exec B (qwordAt C 10) ((exe).addrOf 91).toBitVec _
    { t with status := f } 0xffffffff#32 hlen hb hsi hn' hcrc hp) ?_
  rintro ⟨u, pc⟩ ⟨hu, rfl, hvalue⟩
  have hku : saved u = saved s := (saved_of_loop hu).trans ht
  have hmu : u.dmem = s.dmem := (congrArg MachineData.dmem hu).trans htm
  have hdu : u.regs.rdi.toBitVec = p :=
    (congrArg (fun x => x.regs.rdi.toBitVec) hku).trans hdi
  refine eventually_trans _ _ _ _ (reload_exec u C p _ hC hdu (swap (hmu ▸ hm))) ?_
  rintro ⟨v, pc⟩ ⟨hv, hvm, rfl, hvc, hvn⟩
  have crc : v.regs.r10.toBitVec = (crcBytes 0xffffffff#32 B).zeroExtend 64 :=
    (congrArg UInt64.toBitVec hvc).trans hvalue
  refine eventually_trans _ _ _ _ (mask_exec v _ crc) ?_
  rintro ⟨z, pc⟩ ⟨hz, hzm, rfl, ha, hmasked, hnfinal⟩
  have hk := hz.trans (hv.trans hku)
  have hmem : z.dmem = s.dmem := hzm.trans (hvm.trans hmu)
  have hcall := call_after hk hc (hmem ▸ hm)
  have hdi' : z.regs.rdi.toBitVec = p :=
    (congrArg (fun x => x.regs.rdi.toBitVec) hk).trans hdi
  have hcount' : z.regs.r11.toBitVec = qwordAt C 11 :=
    (congrArg UInt64.toBitVec hnfinal).trans hvn
  exact publish_exec s z C B p ra _ hC hdi' hcall hk ha hmasked hcount'

end
end SnappyAsm.X64.Frame.Crc
