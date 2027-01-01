module

public import SnappyAsm.Spec.CrcLanes

/-! # The last bytes of a checksum without a table

A quadword is a lane whose first half is zero, since zero bytes leave a zero register alone. Fewer
than eight bytes are moved to the end of a quadword, with as much of the register as fits below
them; the rest of the register passes by. -/

@[expose] public section
namespace SnappyAsm.Spec

/-- The register after the quadword `y`, from a zero register. -/
def wordCrc (y : BitVec 64) : BitVec 32 := laneCrc (y ++ 0#64)

theorem wordCrc_additive : Additive wordCrc := by
  intro x y
  have split : (x ^^^ y) ++ 0#64 = (x ++ 0#64) ^^^ (y ++ 0#64) := by
    rw [BitVec.xor_append, BitVec.xor_self]
  rw [wordCrc, split, laneCrc_additive]
  rfl

theorem crcBytes_zeros (n : Nat) (bytes : List UInt8) :
    crcBytes 0#32 (List.replicate n 0 ++ bytes) = crcBytes 0#32 bytes := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, crcBytes, show crcByte 0#32 0 = 0#32 by decide, ih]

theorem wordCrc_bytes (y : BitVec 64) : wordCrc y = crcBytes 0#32 (wordBytes y) := by
  have low : (y ++ 0#64).extractLsb' 0 64 = 0#64 := BitVec.extractLsb'_append_eq_right
  have high : (y ++ 0#64).extractLsb' 64 64 = y := BitVec.extractLsb'_append_eq_left
  rw [wordCrc, laneCrc, slicing16_correct, low, high,
    show wordBytes 0#64 = List.replicate 8 0 by decide, crcBytes_zeros]

theorem ofBytes_bound (bytes : List UInt8) : Nat.ofBytes bytes < 256 ^ bytes.length := by
  have := Int.ofBytes_lt bytes
  rw [int_ofBytes_nat] at this
  apply Int.ofNat_lt.mp
  rw [Int.natCast_pow]
  exact this

theorem ofBytes_append (a b : List UInt8) :
    Nat.ofBytes (a ++ b) = Nat.ofBytes a + 256 ^ a.length * Nat.ofBytes b := by
  have := Int.ofBytes_append a b
  rw [int_ofBytes_nat, int_ofBytes_nat, int_ofBytes_nat] at this
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  exact this

theorem ofBytes_zeros (n : Nat) : Nat.ofBytes (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Nat.ofBytes_cons, ih]; rfl

/-- The number that up to eight bytes are. -/
def value (bytes : List UInt8) : BitVec 64 := .ofNat 64 (Nat.ofBytes bytes)

theorem pow_bytes (n : Nat) : 256 ^ n = 2 ^ (8 * n) := by rw [Nat.pow_mul]

theorem value_toNat (bytes : List UInt8) (h : bytes.length ≤ 8) :
    (value bytes).toNat = Nat.ofBytes bytes := by
  rw [value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  refine Nat.lt_of_lt_of_le (ofBytes_bound bytes) ?_
  rw [pow_bytes]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem register_additive (drop keep : Nat) :
    Additive fun c : BitVec 32 => wordCrc (c.setWidth 64 <<< drop) ^^^ (c >>> keep) := by
  intro a b
  simp only [BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib, wordCrc_additive _ _,
    BitVec.ushiftRight_xor_distrib]
  ac_rfl

set_option maxRecDepth 100000 in
/-- What moves below the bytes and what passes by give together `8 * n` zero bits. -/
theorem register_split (n : Nat) (pos : 0 < n) (lt : n < 8) (c : BitVec 32) :
    wordCrc (c.setWidth 64 <<< (64 - 8 * n)) ^^^ (c >>> (8 * n)) = crcBits (8 * n) c := by
  have key : ∀ n : Fin 8, 0 < n.val → ∀ i < 32,
      (fun c : BitVec 32 => wordCrc (c.setWidth 64 <<< (64 - 8 * n.val)) ^^^ (c >>> (8 * n.val)))
        (1#32 <<< i) = crcBits (8 * n.val) (1#32 <<< i) := by decide +kernel
  exact Additive.ext (register_additive _ _) (crcBits_additive _) (key ⟨n, lt⟩ pos) c

set_option maxRecDepth 100000 in
theorem register_word (c : BitVec 32) : wordCrc (c.setWidth 64) = crcBits 64 c :=
  Additive.ext (f := fun c : BitVec 32 => wordCrc (c.setWidth 64))
    (wordCrc_additive.comp (setWidth_additive 32 64)) (crcBits_additive 64) (by decide +kernel) c

theorem crcBytes_zero (c : BitVec 32) (bytes : List UInt8) :
    crcBytes c bytes = crcBits (8 * bytes.length) c ^^^ crcBytes 0#32 bytes := by
  rw [crcBytes_form c, crcBytes_form 0#32, crcBits_zero, BitVec.zero_xor]

/-- Eight bytes, added to the register and reduced. -/
theorem word_step (c : BitVec 32) (bytes : List UInt8) (h : bytes.length = 8) :
    wordCrc (c.setWidth 64 ^^^ value bytes) = crcBytes c bytes := by
  rw [wordCrc_additive, register_word, wordCrc_bytes,
    word_of_bytes (value bytes) bytes h (value_toNat bytes (by omega)), crcBytes_zero c, h]

/-- One to seven bytes. -/
theorem part_step (c : BitVec 32) (bytes : List UInt8) (pos : 0 < bytes.length)
    (lt : bytes.length < 8) :
    wordCrc ((value bytes ^^^ c.setWidth 64) <<< (64 - 8 * bytes.length)) ^^^
      (c >>> (8 * bytes.length)) = crcBytes c bytes := by
  have moved : (value bytes <<< (64 - 8 * bytes.length)).toNat =
      Nat.ofBytes (List.replicate (8 - bytes.length) 0 ++ bytes) := by
    have bound := ofBytes_bound bytes
    rw [ofBytes_append, ofBytes_zeros, List.length_replicate, Nat.zero_add, BitVec.toNat_shiftLeft,
      value_toNat bytes (by omega), Nat.shiftLeft_eq, pow_bytes,
      show 8 * (8 - bytes.length) = 64 - 8 * bytes.length by omega, Nat.mul_comm, Nat.mod_eq_of_lt]
    rw [pow_bytes] at bound
    calc 2 ^ (64 - 8 * bytes.length) * Nat.ofBytes bytes
        < 2 ^ (64 - 8 * bytes.length) * 2 ^ (8 * bytes.length) :=
          Nat.mul_lt_mul_of_pos_left bound (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  rw [BitVec.shiftLeft_xor_distrib, wordCrc_additive, BitVec.xor_assoc,
    register_split bytes.length pos lt, wordCrc_bytes,
    word_of_bytes _ _ (by simp; omega) moved, crcBytes_zeros, crcBytes_zero c, BitVec.xor_comm]

/-- The bytes at the end of a quadword, once the ones before them are shifted out. -/
theorem value_shift (before bytes : List UInt8) (h : before.length + bytes.length = 8) :
    value (before ++ bytes) >>> (8 * before.length) = value bytes := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, value_toNat _ (by simp; omega), value_toNat _ (by omega),
    ofBytes_append, Nat.shiftRight_eq_div_pow, pow_bytes, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt, Nat.zero_add]
  rw [← pow_bytes]
  exact ofBytes_bound before

/-- One more byte in front. -/
theorem value_cons (b : UInt8) (bytes : List UInt8) (h : bytes.length < 8) :
    (value bytes <<< 8) ||| .ofNat 64 b.toNat = value (b :: bytes) := by
  have bound := ofBytes_bound bytes
  have le : 256 ^ bytes.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  have byte := b.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [value_toNat _ (by simp; omega), Nat.ofBytes_cons, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    value_toNat _ (by omega), BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm _ (2 ^ 8),
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- One lane alone: move it sixteen bytes and add the next. -/
theorem lane_step (x : BitVec 128) (c : BitVec 32) (bytes : List UInt8) (h : bytes.length = 16)
    (hx : laneCrc x = c) :
    laneCrc (fold 0x3743f7bd00000000#64 0x3171d43000000000#64 x ^^^
      BitVec.ofInt 128 (Int.ofBytes bytes)) = crcBytes c bytes := by
  rw [laneCrc_additive, fold_16, hx, laneCrc_bytes bytes h, crcBytes_zero c, h]

/-- The first lane, with the register added to it. -/
theorem lane_first (c : BitVec 32) (bytes : List UInt8) (h : bytes.length = 16) :
    laneCrc (BitVec.ofInt 128 (Int.ofBytes bytes) ^^^ c.setWidth 128) = crcBytes c bytes := by
  rw [laneCrc_seed, laneCrc_bytes bytes h, crcBytes_zero c, h, BitVec.xor_comm]

end SnappyAsm.Spec
