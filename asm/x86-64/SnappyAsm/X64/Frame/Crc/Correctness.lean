import SnappyAsm.X64.Frame.Crc.TableEntry

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open SnappyAsm.Spec Std.ExtHashMap

set_option maxRecDepth 4096

section
variable [WellFormedLayout tableProgram]
local notation "exe" => Kraken.Program.toExecutable tableProgram

theorem publish_exec (initial s : MachineData) (C : List UInt8) (v : BitVec 32) (p : BitVec 64)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256)
    (hdi : s.regs.rdi.toBitVec = p) (hc : SysV.Call 0 (Eq (C.At p) ⋆ R) ra s)
    (hk : saved s = saved initial) (ha : s.regs.rax = 0)
    (hv : s.regs.r10.toBitVec = (maskCrc v).zeroExtend 64)
    (hn : s.regs.r11.toBitVec = qwordAt C 11) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskCrc v).zeroExtend 64) (qwordAt C 11)).At p) ⋆ R)
        ra initial st.data ∧ st.data.regs.rax = 0) ⟨s, (exe).addrOf 83⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (return_exec 83 (by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl) s C p ra R hC hdi hc)
  rintro st ⟨hpc, hr, hax⟩
  refine ⟨hpc, ?_, hax.trans ha⟩
  simpa only [ha, hv, hn, show (0 : UInt64).toBitVec = 0#64 from rfl] using ret_saved hk hr

/-- From any register value the table program finishes the checksum over the bytes it is given,
publishes it with the length word of the context, and returns. -/
theorem table_exec (s : MachineData) (C B : List UInt8) (p q : BitVec 64) (c : BitVec 32)
    (ra : Int64) (R : Mem 64 → Prop) (hC : C.length = 256) (hB : B.length < 2 ^ 64)
    (hc : SysV.Call 0 (Eq (C.At p) ⋆ (Eq (B.At q) ⋆
      (Eq (crcTableBytes.At ((exe).addrOf 87).toBitVec) ⋆ R))) ra s)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hn : s.regs.r11.toBitVec = .ofNat 64 B.length) (hcrc : s.regs.r10.toBitVec = c.zeroExtend 64) :
    Eventually (step1 exe)
      (fun st => st.pc = ra ∧ SysV.Ret 0
        (Eq ((writeResults C 0#64 ((maskCrc (crcBytes c B ^^^ 0xffffffff#32)).zeroExtend 64)
          (qwordAt C 11)).At p) ⋆ (Eq (B.At q) ⋆
            (Eq (crcTableBytes.At ((exe).addrOf 87).toBitVec) ⋆ R))) ra s st.data ∧
        st.data.regs.rax = 0) ⟨s, (exe).addrOf 0⟩ := by
  have hm := hc.2.2
  simp only [Reserve, Owned.zero, emp_sep] at hm
  refine eventually_trans _ _ _ _ (table_address_exec s) ?_
  rintro ⟨t, pc⟩ ⟨ht, htm, rfl, htsi, htn, htc, hp⟩
  have hb := hm
  rw [sep_comm_l (Eq (C.At p)), sep_comm_l (RetCell ra s.regs.rsp.toBitVec),
    sep_comm_l (Eq (C.At p)), sep_comm_l (RetCell ra s.regs.rsp.toBitVec), ← htm] at hb
  have hsi' : t.regs.rsi.toBitVec = q := (congrArg UInt64.toBitVec htsi).trans hsi
  have hn' : t.regs.r11.toBitVec = .ofNat 64 B.length := (congrArg UInt64.toBitVec htn).trans hn
  have hcrc' : t.regs.r10.toBitVec = c.zeroExtend 64 :=
    (congrArg UInt64.toBitVec htc).trans hcrc
  have hcount : t.regs.r11.toNat = B.length := by
    change t.regs.r11.toBitVec.toNat = B.length
    rw [hn', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB]
  refine eventually_trans _ _ _ _ (select_exec t) ?_
  rintro ⟨w, pc⟩ ⟨f, rfl, hpc⟩
  dsimp only at hpc
  rw [hcount] at hpc
  subst pc
  refine eventually_trans _ _ _ _ (loop_exec B q ((exe).addrOf 87).toBitVec _
    { t with status := f } c hB hb hsi' hn' hcrc' hp) ?_
  rintro ⟨u, pc⟩ ⟨hu, rfl, hvalue⟩
  have hku : saved u = saved s := (saved_of_loop hu).trans ht
  have hmu : u.dmem = s.dmem := (congrArg MachineData.dmem hu).trans htm
  have hdu : u.regs.rdi.toBitVec = p :=
    (congrArg (fun x => x.regs.rdi.toBitVec) hku).trans hdi
  refine eventually_trans _ _ _ _ (reload_exec u C p _ hC hdu (swap (hmu ▸ hm))) ?_
  rintro ⟨v, pc⟩ ⟨hv, hvm, rfl, hvc, hvn⟩
  refine eventually_trans _ _ _ _ (mask_exec v _ ((congrArg UInt64.toBitVec hvc).trans hvalue)) ?_
  rintro ⟨z, pc⟩ ⟨hz, hzm, rfl, ha, hmasked, hnfinal⟩
  have hk := hz.trans (hv.trans hku)
  have hmem : z.dmem = s.dmem := hzm.trans (hvm.trans hmu)
  exact publish_exec s z C _ p ra _ hC ((congrArg (fun x => x.regs.rdi.toBitVec) hk).trans hdi)
    (call_after hk hc (hmem ▸ hm)) hk ha hmasked ((congrArg UInt64.toBitVec hnfinal).trans hvn)

end

section
variable [layout : WellFormedLayout program]
local notation "exe" => Kraken.Program.toExecutable program

theorem entry_exec (s : MachineData) (C : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hC : C.length = 256) (hdi : s.regs.rdi.toBitVec = p)
    (hm : s.dmem =⋆ Eq (C.At p) ⋆ R) :
    Eventually (step1 exe)
      (fun st => saved st.data = saved s ∧ st.data.dmem = s.dmem ∧ st.pc = (exe).addrOf 4 ∧
        st.data.regs.rsi.toBitVec = qwordAt C 10 ∧ st.data.regs.r11.toBitVec = qwordAt C 11 ∧
        st.data.regs.r10.toBitVec = (0xffffffff#32).zeroExtend 64) ⟨s, (exe).addrOf 0⟩ := by
  refine label_step rfl ?_
  refine load_step 10 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 80#64 = p + 80#64; rw [hdi]) ?_
  refine load_step 11 rfl hm (by omega) (by omega)
    (by change s.regs.rdi.toBitVec + 88#64 = p + 88#64; rw [hdi]) ?_
  refine const_step rfl rfl ?_
  exact Eventually.done _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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
  refine eventually_trans _ _ _ _ (entry_exec s C p _ hC hdi (swap hm)) ?_
  rintro ⟨t, pc⟩ ⟨ht, htm, rfl, hsi, hn, hcrc⟩
  letI whole : WellFormedLayout (entryCode ++ tableProgram) := layout
  letI := whole.drop entryCode
  have address (i : Nat) := Kraken.Program.addrOf_drop entryCode tableProgram i (l := whole.toLayout)
  have start : (exe).addrOf 4 = (Kraken.Program.toExecutable tableProgram).addrOf 0 := (address 0).symm
  have table : (exe).addrOf 91 = (Kraken.Program.toExecutable tableProgram).addrOf 87 :=
    (address 87).symm
  rw [start]
  rw [table] at hc ⊢
  refine Eventually.append_right entryCode tableProgram (by decide) _ _ ?_
  refine eventually_weaken _ _ _ _ ?_ (table_exec t C B p _ 0xffffffff#32 ra R hC
    (by rw [hB]; exact BitVec.isLt _) (call_after ht hc (by rw [htm]; simpa only [Reserve, Owned.zero, emp_sep] using hc.2.2))
    ((congrArg (fun x => x.regs.rdi.toBitVec) ht).trans hdi) hsi
    (by rw [hB, BitVec.ofNat_toNat]; exact hn) hcrc)
  rintro st ⟨hpc, hr, hax⟩
  exact ⟨hpc, ret_saved ht hr, hax⟩

end
end SnappyAsm.X64.Frame.Crc
