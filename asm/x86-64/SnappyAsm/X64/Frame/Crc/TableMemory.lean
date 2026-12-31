import SnappyAsm.X64.Frame.Machine
import SnappyAsm.X64.Frame.Crc.Program
import SnappyAsm.Spec.CrcSerialization

namespace SnappyAsm.X64.Frame.Crc

open Kraken.X64
open SnappyAsm.Spec Std.ExtHashMap

def DwordRest (B : List UInt8) (p : BitVec 64) (offset : Nat) (R : Mem 64 → Prop) :=
  Eq ((B.take offset).At p) ⋆
    (Eq ((B.drop (offset + 4)).At (p + BitVec.ofNat 64 offset + 4#64)) ⋆ R)

theorem dword_sep {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (offset : Nat) (hm : m =⋆ Eq (B.At p) ⋆ R)
    (hi : offset + 4 ≤ B.length) (hl : B.length ≤ 2 ^ 64) :
    m =⋆ Eq (((B.drop offset).take 4).At (p + BitVec.ofNat 64 offset)) ⋆
      DwordRest B p offset R := by
  have hb : B = B.take offset ++ ((B.drop offset).take 4 ++ B.drop (offset + 4)) := by
    rw [show B.drop (offset + 4) = (B.drop offset).drop 4 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have ht : (B.take offset).length = offset := by simp only [List.length_take]; omega
  have hc : ((B.drop offset).take 4).length = 4 := by
    simp only [List.length_take, List.length_drop]; omega
  have hs : Eq (B.At p) = Eq ((B.take offset).At p) ⋆
      (Eq (((B.drop offset).take 4).At (p + BitVec.ofNat 64 offset)) ⋆
        Eq ((B.drop (offset + 4)).At (p + BitVec.ofNat 64 offset + 4#64))) := by
    calc Eq (B.At p) = Eq ((B.take offset ++ ((B.drop offset).take 4 ++ B.drop (offset + 4))).At p) :=
           congrArg (fun bytes => Eq (bytes.At p)) hb
         _ = _ := by
           have htotal : (B.take offset).length +
               (((B.drop offset).take 4) ++ B.drop (offset + 4)).length ≤ 2 ^ 64 := by
             simp only [List.length_append, ht, hc, List.length_drop]
             omega
           have hrest : ((B.drop offset).take 4).length + (B.drop (offset + 4)).length ≤
               2 ^ 64 := by simp only [hc, List.length_drop]; omega
           rw [Mem.At_append_sep _ _ _ htotal, Mem.At_append_sep _ _ _ hrest, ht, hc]
  rw [hs] at hm
  simpa only [DwordRest, sep_assoc, sep_comm_l] using hm

theorem all_table_load {s : MachineData} {p : BitVec 64} {R : Mem 64 → Prop}
    {Q : MachineState → Prop} {addr : BitVec 64}
    {ret : Width.W32.type → MachineData → Effects} (slice index : Nat)
    (hs : slice < 16) (hi : index < 256) (hm : s.dmem =⋆ Eq (crcTableBytes.At p) ⋆ R)
    (ha : addr = p + BitVec.ofNat 64 (4 * (256 * slice + index)))
    (h : (ret (crcTableEntry slice index) s).All Q) : (s.load addr .W32 ret).All Q := by
  subst ha
  have hl : 4 * (256 * slice + index) + 4 ≤ crcTableBytes.length := by
    rw [crcTableBytes_length]; omega
  have hc : ((crcTableBytes.drop (4 * (256 * slice + index))).take 4).length = 4 := by
    simp only [List.length_take, List.length_drop]; omega
  rw [load_sep s _ .W32 ret _ _ (dword_sep _ hm hl (by rw [crcTableBytes_length]; decide)) hc,
    Kraken.Effects.All_require_read_access, crcTableBytes_word slice index hs hi]
  exact h

theorem index4_eq (g b a : BitVec 64) (d : Int64) (h : g + b * 4#64 + d.toBitVec = a) :
    (BitVec.ofInt 64 ((g.extractLsb' 0 64).toInt + (b.extractLsb' 0 64).toInt *
      ((4 : Nat) : Int) + d.toInt)).zeroExtend 64 = a := by
  rw [← h]
  simp [BitVec.ofInt_add, BitVec.ofInt_mul]

end SnappyAsm.X64.Frame.Crc
