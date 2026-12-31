import SnappyAsm.X64.Frame.Return

namespace SnappyAsm.X64.Block

open Kraken.X64
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The block leaf uses vector registers, which SysV leaves to the caller. The published
contract still preserves every SysV callee-save register and all owned bytes. -/
def abiSaved (s : MachineData) : MachineData :=
  {Frame.saved s with zmms := {s.zmms with
    zmm0 := zmmZero, zmm1 := zmmZero, zmm2 := zmmZero, zmm3 := zmmZero, zmm4 := zmmZero,
    zmm5 := zmmZero}}

theorem ret_saved {s t u : MachineData} {R : Mem 64 → Prop} {ra : Int64}
    (h : abiSaved t = abiSaved s) (hr : SysV.Ret 0 R ra t u) : SysV.Ret 0 R ra s u := by
  have hsp : t.regs.rsp = s.regs.rsp := congrArg (fun v => v.regs.rsp) h
  obtain ⟨rsp, df, ⟨b, p, r12, r13, r14, r15⟩, mem⟩ := hr
  refine ⟨?_, df, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hsp] using rsp
  · exact b.trans (congrArg (fun v => v.regs.rbx) h)
  · exact p.trans (congrArg (fun v => v.regs.rbp) h)
  · exact r12.trans (congrArg (fun v => v.regs.r12) h)
  · exact r13.trans (congrArg (fun v => v.regs.r13) h)
  · exact r14.trans (congrArg (fun v => v.regs.r14) h)
  · exact r15.trans (congrArg (fun v => v.regs.r15) h)
  · simpa only [hsp] using mem

theorem call_after {s t : MachineData} {P Q : Mem 64 → Prop} {ra : Int64}
    (h : abiSaved t = abiSaved s) (hc : SysV.Call 0 P ra s)
    (hm : t.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ Q) : SysV.Call 0 Q ra t := by
  have hsp : t.regs.rsp = s.regs.rsp := congrArg (fun v => v.regs.rsp) h
  have hdf := congrArg MachineData.df h
  change t.df = s.df at hdf
  refine ⟨?_, hdf.trans hc.2.1, ?_⟩
  · simpa only [EntryAligned, hsp] using hc.1
  · simpa only [Reserve, Owned.zero, emp_sep, hsp] using hm

end SnappyAsm.X64.Block
