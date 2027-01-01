import SnappyAsm.X64.Frame.CrcFold.Loop
import SnappyAsm.Spec.CrcTail

/-! # Constants, the join of the lanes, and the reduction to 32 bits -/

namespace SnappyAsm.X64.Frame.CrcFold

open Kraken.X64
open Kraken (WellFormedLayout)
open SnappyAsm.Spec Std.ExtHashMap

theorem low_wide (v : BitVec 64) : (v.setWidth 128).extractLsb' 0 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi]
  omega

section
variable {P : Program} [WellFormedLayout P]
local notation "exe" => Kraken.Program.toExecutable P

/-- XMM8 holds the two constants. RAX and XMM9 are lost. -/
theorem constants_exec (low high : Int64) (i : Nat) (code : Here P i (constants low high))
    (s : MachineData) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 5) ∧
        st.data.regs = s.regs.set64 .rax high.toBitVec ∧ st.data.df = s.df ∧
        st.data.dmem = s.dmem ∧
        (∀ r, r ≠ .mm8 → r ≠ .mm9 → getX st.data.zmms r = getX s.zmms r) ∧
        getX st.data.zmms .mm8 = high.toBitVec ++ low.toBitVec) ⟨s, (exe).addrOf i⟩ := by
  have h89 : RegMm.mm8 ≠ .mm9 := by decide
  refine immediate_step code.head ?_
  refine movq_in_step code.tail.head ?_
  refine immediate_step code.tail.tail.head ?_
  refine movq_in_step code.tail.tail.tail.head ?_
  refine punpckl_step code.tail.tail.tail.tail.head (v := high.toBitVec ++ low.toBitVec) ?_ ?_
  · dsimp only
    rw [getX_setX_self, getX_setX_ne _ _ h89, getX_setX_self, get64_set64_self, get64_set64_self,
      unpack_eq]
    simp only [Bool.false_eq_true, ite_false, low_wide]
  refine Eventually.done _ ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩
  · dsimp only
    rfl
  · intro r h8 h9
    dsimp only
    rw [getX_setX_ne _ _ h8, getX_setX_ne _ _ h9, getX_setX_ne _ _ h8]
  · dsimp only
    rw [getX_setX_self]

/-- Lanes 1 to `j` folded into XMM0. -/
theorem joins_exec (i : Nat) (code : ∀ j < 7, Here P (i + 5 * j) (joinLane (j + 1)))
    (s : MachineData)
    (hk : getX s.zmms .mm8 = 0x3171d43000000000#64 ++ 0x3743f7bd00000000#64)
    (j : Nat) (hj : j ≤ 7) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 5 * j) ∧ SameScalars st.data s ∧
        st.data.dmem = s.dmem ∧ getX st.data.zmms .mm8 = getX s.zmms .mm8 ∧
        (∀ l < 8, 0 < l → laneValues st.data.zmms l = laneValues s.zmms l) ∧
        laneCrc (getX st.data.zmms .mm0) = lanesCrc (laneValues s.zmms) (j + 1))
      ⟨s, (exe).addrOf i⟩ := by
  induction j with
  | zero =>
    refine Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, fun _ _ _ => rfl, ?_⟩
    simp only [lanesCrc, crcBits_zero, BitVec.zero_xor]
    rfl
  | succ j ih =>
    refine eventually_trans _ _ _ _ (ih (by omega)) ?_
    rintro ⟨t, pc⟩ ⟨rfl, ht, mem, constant, rest, value⟩
    dsimp only at ht mem constant rest value
    have here := code j (by omega)
    refine eventually_trans _ _ _ _ (fold_exec .mm0 (by decide) (by decide) here.left t _ _
      (constant.trans hk)) ?_
    rintro ⟨u, pc⟩ ⟨rfl, hu, mem', others, folded⟩
    dsimp only at hu mem' others folded
    refine pxor_step here.right.head ?_
    have lane := laneReg_ne (j + 1) (by omega)
    have lane0 : laneReg (j + 1) ≠ .mm0 := fun h =>
      absurd (laneReg_inj (j + 1) (by omega) 0 (by decide) h) (by omega)
    refine Eventually.done _ ⟨congrArg (exe).addrOf (by omega),
      ⟨hu.regs.trans ht.regs, hu.df.trans ht.df⟩,
      mem'.trans mem, ?_, ?_, ?_⟩
    · dsimp only
      rw [getX_setX_ne _ _ (by decide), others _ (by decide) (by decide), constant]
    · intro l hl hpos
      have h0 : laneReg l ≠ .mm0 := fun h => absurd (laneReg_inj l hl 0 (by decide) h) (by omega)
      rw [laneValues, getX_setX_ne _ _ h0, others _ (laneReg_ne l hl).2 h0]
      exact rest l hl hpos
    · dsimp only
      rw [getX_setX_self, folded, others _ lane.2 lane0]
      have x := rest (j + 1) (by omega) (by omega)
      rw [laneValues] at x
      rw [x]
      exact lanes_join (laneValues s.zmms) _ (j + 1) value

theorem high_word (v : BitVec 64) :
    v >>> 32 = (v.extractLsb' 32 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi,
    decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v (32 + i) (by omega)]

theorem low_narrow (v : BitVec 32) : (v.setWidth 128).extractLsb' 0 64 = v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi]
  omega

/-- R10 := the high half of a second fold of XMM0, which is congruent to the whole lane. -/
theorem reduce_high (i : Nat) (code : Here P i
    [ins (.mov (.reg .rax) (.imm (.int64 (-0x22ba554800000000)))),
     sse (.movToAvx .W64 (.xmm .mm8) (.reg .rax)),
     sse (.movdqa (xmm .mm9) (xmm .mm0)), sse (.pclmulqdq (xmm .mm9) (xmm .mm8) (.int64 0x00)),
     sse (.pxor (xmm .mm9) (xmm .mm0)), sse (.punpckh .W64 (xmm .mm9) (xmm .mm9)),
     sse (.movFromAvx .W64 (.reg .r10) (.xmm .mm9))]) (s : MachineData) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 7) ∧ Kept st.data s ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r10.toBitVec =
          (BitVec.clmul ((getX s.zmms .mm0).extractLsb' 0 64) 0xdd45aab800000000#64 ^^^
            getX s.zmms .mm0).extractLsb' 64 64)
      ⟨s, (exe).addrOf i⟩ := by
  have h09 : RegMm.mm0 ≠ .mm9 := by decide
  have h89 : RegMm.mm8 ≠ .mm9 := by decide
  have h08 : RegMm.mm0 ≠ .mm8 := by decide
  refine immediate_step code.head ?_
  refine movq_in_step code.tail.head ?_
  refine movdqa_step code.tail.tail.head ?_
  refine pclmul_step code.tail.tail.tail.head
    (v := BitVec.clmul ((getX s.zmms .mm0).extractLsb' 0 64) 0xdd45aab800000000#64) ?_ ?_
  · dsimp only
    rw [getX_setX_self, getX_setX_ne _ _ h89, getX_setX_self, getX_setX_ne _ _ h08,
      get64_set64_self, clmulQwords_eq, low_wide]
    rfl
  refine pxor_step code.tail.tail.tail.tail.head ?_
  refine punpckh_step code.tail.tail.tail.tail.tail.head rfl ?_
  refine movq_out_step code.tail.tail.tail.tail.tail.tail.head ?_
    (Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  dsimp only
  rw [getX_setX_self, getX_setX_self, getX_setX_self, getX_setX_ne _ _ h09, getX_setX_ne _ _ h09,
    getX_setX_ne _ _ h08, unpack_eq]
  simp only [ite_true]
  exact BitVec.extractLsb'_append_eq_right

/-- The Barrett quotient, its product, and the last shift. -/
theorem reduce_barrett (i : Nat) (code : Here P i
    [sse (.movToAvx .W32 (.xmm .mm9) (.reg (Crc.r32 .r10))),
     sse (.pclmulqdq (xmm .mm9) (xmm .mm8) (.int64 0x00)),
     sse (.movFromAvx .W32 (.reg (Crc.r32 .rax)) (.xmm .mm9)),
     sse (.movToAvx .W32 (.xmm .mm9) (.reg (Crc.r32 .rax))),
     sse (.pclmulqdq (xmm .mm9) (xmm .mm8) (.int64 0x10)),
     sse (.movFromAvx .W64 (.reg .rax) (.xmm .mm9)),
     ins (.xor (.reg .r10) (.reg .rax)), ins (.shr (.reg .r10) (.imm8 (.int64 32)))])
    (s : MachineData) (hk : getX s.zmms .mm8 = 0x105ec76f1#64 ++ 0xdea713f1#64) :
    let c := s.regs.r10.toBitVec
    let quotient := BitVec.clmul ((c.setWidth 32).setWidth 64) 0xdea713f1#64
    let product := BitVec.clmul ((quotient.setWidth 32).setWidth 64) 0x105ec76f1#64
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 8) ∧ Kept st.data s ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r10.toBitVec = (c ^^^ product.setWidth 64) >>> 32)
      ⟨s, (exe).addrOf i⟩ := by
  intro c quotient product
  have h89 : RegMm.mm8 ≠ .mm9 := by decide
  have kl : (0x105ec76f1#64 ++ 0xdea713f1#64).extractLsb' 0 64 = 0xdea713f1#64 :=
    BitVec.extractLsb'_append_eq_right
  have kh : (0x105ec76f1#64 ++ 0xdea713f1#64).extractLsb' 64 64 = 0x105ec76f1#64 :=
    BitVec.extractLsb'_append_eq_left
  refine movd_in_step code.head ?_
  refine pclmul_step code.tail.head (v := quotient) ?_ ?_
  · dsimp only
    rw [getX_setX_self, getX_setX_ne _ _ h89, hk, clmulQwords_eq, low_narrow]
    simp only [kl]
    rfl
  refine movd_out_step code.tail.tail.head ?_
  refine movd_in_step code.tail.tail.tail.head ?_
  refine pclmul_step code.tail.tail.tail.tail.head (v := product) ?_ ?_
  · dsimp only
    rw [getX_setX_self, getX_setX_ne _ _ h89, getX_setX_ne _ _ h89, getX_setX_ne _ _ h89, hk,
      get64_set64_self, getX_setX_self, clmulQwords_eq, low_narrow]
    simp only [kh, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rfl
  refine movq_out_step code.tail.tail.tail.tail.tail.head (v := product.setWidth 64) ?_ ?_
  · dsimp only
    rw [getX_setX_self, ← BitVec.setWidth_eq_extractLsb' (by decide)]
  generalize product.setWidth 64 = last
  refine xorq_step code.tail.tail.tail.tail.tail.tail.head ?_
  intro f1
  refine shr32_step code.tail.tail.tail.tail.tail.tail.tail.head ?_
  intro f2
  exact Eventually.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- R10 := the register the lane in XMM0 stands for. -/
theorem reduce_exec (i : Nat) (code : Here P i reduceCode) (s : MachineData) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 29) ∧ Kept st.data s ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r10.toBitVec = (laneCrc (getX s.zmms .mm0)).zeroExtend 64)
      ⟨s, (exe).addrOf i⟩ := by
  have c1 := code.left.left.left.left
  have c2 := code.left.left.left.right
  have c3 := code.left.left.right
  have c4 := code.left.right
  have c5 := code.right
  simp only [List.length_append, constants, foldCode, List.length_cons, List.length_nil] at c2 c3 c4 c5
  refine eventually_trans _ _ _ _ (constants_exec _ _ i c1 s) ?_
  rintro ⟨a, pc⟩ ⟨rfl, ra, da, ma, oa, ka⟩
  dsimp only at ra da ma oa ka
  refine eventually_trans _ _ _ _ (fold_exec .mm0 (by decide) (by decide) c2 a _ _ ka) ?_
  rintro ⟨b, pc⟩ ⟨rfl, hb, mb, ob, vb⟩
  dsimp only at hb mb ob vb
  rw [oa _ (by decide) (by decide)] at vb
  refine eventually_trans _ _ _ _ (reduce_high _ c3 b) ?_
  rintro ⟨d, pc⟩ ⟨rfl, hd, md, sid, dxd, nd, kd, vd⟩
  dsimp only at hd md sid dxd nd kd vd
  refine eventually_trans _ _ _ _ (constants_exec _ _ _ c4 d) ?_
  rintro ⟨e, pc⟩ ⟨rfl, re, de, me, oe, ke⟩
  dsimp only at re de me oe ke
  refine eventually_weaken _ _ _ _ ?_ (reduce_barrett _ c5 e ke)
  rintro st ⟨hpc, hst, mst, sist, dxst, nst, kst, vst⟩
  have ea : Kept a s := ⟨by rw [ra]; rfl, da⟩
  have ee : Kept e d := ⟨by rw [re]; rfl, de⟩
  have r10 : e.regs.r10 = d.regs.r10 := by rw [re]; rfl
  refine ⟨hpc, hst.trans (ee.trans (hd.trans (hb.kept.trans ea))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mst, me, md, mb, ma]
  · rw [sist, re]
    exact sid.trans (by rw [hb.regs, ra]; rfl)
  · rw [dxst, re]
    exact dxd.trans (by rw [hb.regs, ra]; rfl)
  · rw [nst, re]
    exact nd.trans (by rw [hb.regs, ra]; rfl)
  · rw [kst, re]
    exact kd.trans (by rw [hb.regs, ra]; rfl)
  · rw [vst, high_word, r10, vd, vb, ← reduce_eq]
    rfl

/-- R10 := the register after the quadword in `r`. -/
theorem quad_exec (r : Reg64) (i : Nat) (code : Here P i (quadCode r)) (s : MachineData) :
    Eventually (step1 exe)
      (fun st => st.pc = (exe).addrOf (i + 32) ∧ Kept st.data s ∧ st.data.dmem = s.dmem ∧
        st.data.regs.rsi = s.regs.rsi ∧ st.data.regs.rdx = s.regs.rdx ∧
        st.data.regs.r11 = s.regs.r11 ∧ st.data.regs.r8 = s.regs.r8 ∧
        st.data.regs.r10.toBitVec = (wordCrc (s.regs.get64 r)).zeroExtend 64)
      ⟨s, (exe).addrOf i⟩ := by
  have h09 : RegMm.mm0 ≠ .mm9 := by decide
  have h90 : RegMm.mm9 ≠ .mm0 := by decide
  refine movq_in_step code.left.head ?_
  refine pxor_step code.left.tail.head ?_
  refine punpckl_step code.left.tail.tail.head (v := s.regs.get64 r ++ 0#64) ?_ ?_
  · dsimp only
    rw [getX_setX_self, getX_setX_ne _ _ h90, getX_setX_self, unpack_eq, BitVec.xor_self]
    simp only [Bool.false_eq_true, ite_false, low_wide]
    rfl
  refine eventually_weaken _ _ _ _ ?_ (reduce_exec (i + 3) code.right _)
  rintro st ⟨hpc, hk, mem, si, dx, n, k, v⟩
  refine ⟨hpc, ⟨hk.regs, hk.df⟩, mem, si, dx, n, k, ?_⟩
  rw [v]
  dsimp only
  rw [getX_setX_self, wordCrc]

end
end SnappyAsm.X64.Frame.CrcFold
