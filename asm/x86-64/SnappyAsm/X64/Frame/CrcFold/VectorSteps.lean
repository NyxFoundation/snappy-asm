import SnappyAsm.X64.Block.VectorMemory
import SnappyAsm.X64.Frame.Crc.NarrowSteps
import SnappyAsm.X64.Frame.CrcFold.Program
import SnappyAsm.Spec.CrcLanes

/-! # Vector instructions, one rule each

A state is written as its general registers, flags and memory (`stateOf`) over one whose vector
registers are given by `setX`. Only the low 128 bits of a register are ever read. -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

/-- The low 128 bits of a vector register. -/
def getX (z : RegZmms) (r : RegMm) : BitVec 128 := z.get (.xmm r)

/-- A legacy SSE write: the bits above stay. -/
def setX (z : RegZmms) (r : RegMm) (v : BitVec 128) : RegZmms := z.setLegacy (.xmm r) v

theorem get512_set512_self (z : RegZmms) (r : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r = v := by
  cases r <;> rfl

theorem get512_set512_ne (z : RegZmms) {r a : RegMm} (v : BitVec 512) (h : a ≠ r) :
    (z.set512 r v).get512 a = z.get512 a := by
  revert h
  cases r <;> cases a <;> first | (intro _; rfl) | (intro h; exact absurd rfl h)

theorem getX_setX_self (z : RegZmms) (r : RegMm) (v : BitVec 128) : getX (setX z r v) r = v := by
  simp only [getX, setX, RegZmms.setLegacy, RegZmms.get, AvxReg.base, get512_set512_self,
    BitVec.take, BitVec.replaceLow, BitVec.drop]
  exact BitVec.extractLsb'_append_eq_right

theorem getX_setX_ne (z : RegZmms) {r a : RegMm} (v : BitVec 128) (h : a ≠ r) :
    getX (setX z r v) a = getX z a := by
  simp only [getX, setX, RegZmms.setLegacy, RegZmms.get, AvxReg.base, get512_set512_ne z _ h]

theorem ofLanes_one (f : Fin 1 → BitVec 128) :
    BitVec.ofLanes .W128 .W128 f = f 0 := by
  unfold BitVec.ofLanes
  change BitVec.cast _ (BitVec.flattenList [f 0]) = f 0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.flattenList]
  rfl
theorem ofLanes_two (f : Fin 2 → BitVec 64) :
    BitVec.ofLanes .W128 .W64 f = f 1 ++ f 0 := by
  unfold BitVec.ofLanes
  change BitVec.cast _ (BitVec.flattenList [f 1, f 0]) = f 1 ++ f 0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.flattenList]
  rfl
theorem quadwords (x : BitVec 128) :
    x.toBitVec64x2 = (x.extractLsb' 0 64, x.extractLsb' 64 64) := rfl

theorem clmulQwords_eq (a b : BitVec 128) (imm : BitVec 8) :
    BitVec.clmulQwords (w := .W128) a b imm =
      BitVec.clmul (if imm.getLsbD 0 then a.extractLsb' 64 64 else a.extractLsb' 0 64)
        (if imm.getLsbD 4 then b.extractLsb' 64 64 else b.extractLsb' 0 64) := by
  have whole (x : BitVec 128) : x.lane 128 0 = x := by simp [BitVec.lane]
  unfold BitVec.clmulQwords
  dsimp only
  refine (ofLanes_one _).trans ?_
  simp only [Fin.val_zero, whole, quadwords]
theorem unpack_eq (high : Bool) (a b : BitVec 128) :
    BitVec.unpack (w := .W128) .W64 high a b =
      if high then b.extractLsb' 64 64 ++ a.extractLsb' 64 64
      else b.extractLsb' 0 64 ++ a.extractLsb' 0 64 := by
  rw [BitVec.unpack, ofLanes_two]
  cases high <;> rfl

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData}
local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- `movdqa %a, %r`. -/
theorem movdqa_step {r a : RegMm} (hd : P[i]? = some (sse (.movdqa (xmm r) (xmm a))))
    (h : Runs ⟨{ s with zmms := setX s.zmms r (getX s.zmms a) }, (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ :=
  step_at hd h

/-- `pxor %a, %r`. -/
theorem pxor_step {r a : RegMm} (hd : P[i]? = some (sse (.pxor (xmm r) (xmm a))))
    (h : Runs ⟨{ s with zmms := setX s.zmms r (getX s.zmms r ^^^ getX s.zmms a) },
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ :=
  step_at hd h

theorem pclmul_step {r a : RegMm} {imm : Int64}
    (hd : P[i]? = some (sse (.pclmulqdq (xmm r) (xmm a) (.int64 imm))))
    {v : BitVec 128}
    (hv : BitVec.clmulQwords (w := .W128) (getX s.zmms r) (getX s.zmms a)
      (imm.toBitVec.take 8) = v)
    (h : Runs ⟨{ s with zmms := setX s.zmms r v }, (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  subst hv
  exact step_at hd h

theorem punpckl_step {r a : RegMm} (hd : P[i]? = some (sse (.punpckl .W64 (xmm r) (xmm a))))
    {v : BitVec 128} (hv : BitVec.unpack (w := .W128) .W64 false (getX s.zmms r) (getX s.zmms a) = v)
    (h : Runs ⟨{ s with zmms := setX s.zmms r v }, (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  subst hv
  exact step_at hd h

theorem punpckh_step {r a : RegMm} (hd : P[i]? = some (sse (.punpckh .W64 (xmm r) (xmm a))))
    {v : BitVec 128} (hv : BitVec.unpack (w := .W128) .W64 true (getX s.zmms r) (getX s.zmms a) = v)
    (h : Runs ⟨{ s with zmms := setX s.zmms r v }, (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  subst hv
  exact step_at hd h

/-- `movq %a, %r`, general to vector. -/
theorem movq_in_step {r : RegMm} {a : Reg64}
    (hd : P[i]? = some (sse (.movToAvx .W64 (.xmm r) (.reg (.low a .W64)))))
    (h : Runs ⟨{ s with zmms := setX s.zmms r ((s.regs.get64 a).setWidth 128) },
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← get_low] at h
  exact h

/-- `movq %a, %r`, vector to general. -/
theorem movq_out_step {r : Reg64} {a : RegMm}
    (hd : P[i]? = some (sse (.movFromAvx .W64 (.reg (.low r .W64)) (.xmm a))))
    {v : BitVec 64} (hv : (getX s.zmms a).extractLsb' 0 64 = v)
    (h : Runs ⟨{ s with regs := s.regs.set64 r v }, (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  subst hv
  exact step_at hd h

/-- `movd %a, %r`, general to vector. -/
theorem movd_in_step {r : RegMm} {a : Reg64}
    (hd : P[i]? = some (sse (.movToAvx .W32 (.xmm r) (.reg (Crc.r32 a)))))
    (h : Runs ⟨{ s with zmms := setX s.zmms r (((s.regs.get64 a).setWidth 32).setWidth 128) },
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← Crc.get_low32] at h
  exact h

/-- `movd %a, %r`, vector to general; the upper half is cleared. -/
theorem movd_out_step {r : Reg64} {a : RegMm}
    (hd : P[i]? = some (sse (.movFromAvx .W32 (.reg (Crc.r32 r)) (.xmm a))))
    (h : Runs ⟨{ s with regs := s.regs.set64 r (((getX s.zmms a).setWidth 32).setWidth 64) },
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  exact h

/-- `movq $v, %r`. -/
theorem immediate_step {r : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.mov (.reg (.low r .W64)) (.imm (.int64 v)))))
    (h : Runs ⟨{ s with regs := s.regs.set64 r v.toBitVec }, (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ :=
  const_step (s := s) (g := s.regs) (f := s.status) (m := s.dmem) hd rfl h

/-- `xorq %b, %a`. -/
theorem xorq_step {a b : Reg64}
    (hd : P[i]? = some (ins (.xor (.reg (.low a .W64)) (.reg (.low b .W64)))))
    (h : ∀ f, Runs ⟨{ s with
      regs := s.regs.set64 a (s.regs.get64 a ^^^ s.regs.get64 b), status := f },
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ :=
  xor_step (s := s) (g := s.regs) (f := s.status) (m := s.dmem) hd h

/-- `shrq $32, %a`. -/
theorem shr32_step {a : Reg64}
    (hd : P[i]? = some (ins (.shr (.reg (.low a .W64)) (.imm8 (.int64 32)))))
    (h : ∀ f, Runs ⟨{ s with regs := s.regs.set64 a (s.regs.get64 a >>> 32), status := f },
      (exe).addrOf (i + 1)⟩) : Runs ⟨s, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  sym =>
  kstep 0
  tactic =>
  simp (config := { zetaDelta := true }) only
  simpa [Kraken.Effects.All, Reg64s.get64, Reg64s.set64, Reg64s.get, Reg.base, Reg.offset,
    BitVec.take, BitVec.drop] using h _

/-- `movdqu d(%a), %r`. -/
theorem load_step {r : RegMm} {a : Reg64} {d : Int64} {B : List UInt8} {p : BitVec 64}
    {R : Mem 64 → Prop} (start : Nat)
    (hd : P[i]? = some (sse (.movdqu (xmm r) (.mem (at_ a d)))))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) (room : start + 16 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (address : s.regs.get64 a + d.toBitVec = p + .ofNat 64 start)
    {v : BitVec 128} (value : BitVec.ofInt 128 (Int.ofBytes ((B.drop start).take 16)) = v)
    (h : Runs ⟨{ s with zmms := setX s.zmms r v }, (exe).addrOf (i + 1)⟩) :
    Runs ⟨s, (exe).addrOf i⟩ := by
  subst value
  refine step_at hd ?_
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp s.regs ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interp, MachineData.setAvxLegacy, Kraken.Effects.All]
  change (MachineData.loadAvx s _ .W128 _).All _
  rw [addr]
  refine Effects.All_loadAvx (by simp)
    (Mem.loadInt_sep _ _ 16 _ _ (Block.slice_sep start 16 hm room bound)
      (Block.slice_length B start 16 room) (by decide)) ?_
  exact h

/-- `movdqu %r, d(%a)`. -/
theorem store_step {r : RegMm} {a : Reg64} {d : Int64} {B : List UInt8} {p : BitVec 64}
    {R : Mem 64 → Prop} (start : Nat) (bytes : List UInt8)
    (hd : P[i]? = some (sse (.movdqu (.mem (at_ a d)) (xmm r))))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) (room : start + 16 ≤ B.length)
    (bound : B.length ≤ 2 ^ 64) (length : bytes.length = 16)
    (address : s.regs.get64 a + d.toBitVec = p + .ofNat 64 start)
    (value : getX s.zmms r = BitVec.ofInt 128 (Int.ofBytes bytes))
    (h : ∀ m, (m =⋆ Eq ((Block.replaceSlice B bytes start).At p) ⋆ R) →
      Runs ⟨{ s with dmem := m }, (exe).addrOf (i + 1)⟩) : Runs ⟨s, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  have addr := addr_eq _ _ d address
  letI := (exe).labels
  letI : AddressSize := ⟨.W64⟩
  change ((at_ a d).interp s.regs ((exe).addrOf i...(exe).addrOf (i + 1))).zeroExtend 64 = p +
    .ofNat 64 start at addr
  simp only [Directive.interp, Instr.interp, AvxOperation.interp,
    AvxRegOrMem.interp, MachineData.setAvxLegacy, Kraken.Effects.All]
  rw [show s.zmms.get (.xmm r) = _ from value]
  change (MachineData.storeAvx s _ (BitVec.ofInt 128 (Int.ofBytes bytes)) _).All _
  rw [addr]
  refine Effects.All_storeAvx (by simp)
    (Mem.loadInt_sep _ _ 16 _ _ (Block.slice_sep start 16 hm room bound)
      (Block.slice_length B start 16 room) (by decide)) ?_
  have stored := Mem.storeInt_sep _ 16 _ _ s.dmem
    ⟨Block.slice_sep start 16 hm room bound, Block.slice_length B start 16 room⟩
    (BitVec.ofInt 128 (Int.ofBytes bytes)).toInt
  have exactBytes : Int.toBytes 16 (BitVec.ofInt 128 (Int.ofBytes bytes)).toInt = bytes := by
    rw [BitVec.toInt_ofInt]
    exact Int.toBytes_bmod_ofBytes 16 bytes length
  rw [exactBytes] at stored
  exact h _ (Block.slice_join start 16 length stored room bound)

end

/- From here on only the rules above are needed; unfolding 512-bit registers is slow. -/
attribute [irreducible] getX setX

end SnappyAsm.X64.Frame.CrcFold
