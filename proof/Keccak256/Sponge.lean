import Keccak256.Lanes

/-!
# The sponge on bytes and lanes

`keccak256_eq`: FIPS 202's `KECCAK[512](h2b M, 256)` is the byte-level sponge
the wasm module runs: pad `M` in place with `0x01 … 0x80`, absorb each 136-byte
block as 17 little-endian lanes, and read the digest from lanes 0–3.

`absorb_append` splits absorption at a block boundary (the JS wrapper feeds
large inputs to the module in chunks).
-/

namespace Keccak256

/-- Little-endian 64-bit word of bytes `m k, …, m (k+7)`. -/
def le64 (m : Nat → UInt8) (k : Nat) : BitVec 64 :=
  (m (k + 7)).toBitVec ++ (m (k + 6)).toBitVec ++ (m (k + 5)).toBitVec ++ (m (k + 4)).toBitVec ++
  (m (k + 3)).toBitVec ++ (m (k + 2)).toBitVec ++ (m (k + 1)).toBitVec ++ (m k).toBitVec

/-- Lane `j` of block `i` of the byte stream `P`: the rate lanes 0–16 are the
136 bytes at `136 i`; the capacity lanes are zero. -/
def block (P : Nat → UInt8) (i : Nat) : Lanes :=
  fun j => if j < 17 then le64 P (136 * i + 8 * j) else 0

def absorbBlock (s blk : Lanes) : Lanes :=
  keccakF fun j => s j ^^^ blk j

/-- Absorb blocks `0 … n-1` of `P`, starting from `s`. -/
def absorb (P : Nat → UInt8) (s : Lanes) : Nat → Lanes
  | 0 => s
  | n + 1 => absorbBlock (absorb P s n) (block P n)

def zero : Lanes := fun _ => 0

/-- `M` padded in place: `M`, then `0x01`, zeros, and `0x80` in the last byte
of the block (`0x81` when they coincide); zeros beyond. -/
def padded (M : List UInt8) (k : Nat) : UInt8 :=
  M.getD k 0 ||| (if k = M.length then 0x01 else 0) |||
    (if k + 1 = (M.length / 136 + 1) * 136 then 0x80 else 0)

/-- The digest: bytes 0–31 of the state, little-endian. -/
def digest (s : Lanes) : List UInt8 :=
  (List.range 32).map fun k => UInt8.ofBitVec ((s (k / 8)).extractLsb' (8 * (k % 8)) 8)

/-! ## Bytes, bits, and lists -/

theorem getLsbD_le64 (m : Nat → UInt8) (k z : Nat) (hz : z < 64) :
    (le64 m k).getLsbD z = (m (k + z / 8)).toBitVec.getLsbD (z % 8) := by
  simp only [le64, BitVec.getLsbD_append]
  repeat' split
  all_goals first
    | omega
    | (congr 1
       · congr 2; omega
       · omega)

theorem getElem?_h2b (M : List UInt8) (t : Nat) :
    (Spec.h2b M)[t]? =
      if t < 8 * M.length then some ((M.getD (t / 8) 0).toBitVec.getLsbD (t % 8)) else none := by
  induction M generalizing t with
  | nil => simp [Spec.h2b]
  | cons b M ih =>
    have hc : Spec.h2b (b :: M) = (List.range 8).map (fun i => b.toNat.testBit i) ++ Spec.h2b M := by
      simp [Spec.h2b, List.flatMap_cons]
    rw [hc]
    by_cases ht : t < 8
    · rw [List.getElem?_append_left (by simpa using ht), List.getElem?_map, List.getElem?_range ht,
        ite_eq_left (by simp; omega), Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
      rfl
    · have h8 : t / 8 = (t - 8) / 8 + 1 := by omega
      have hm : t % 8 = (t - 8) % 8 := by omega
      rw [List.getElem?_append_right (by simp; omega), ih, h8, hm]
      simp only [List.length_map, List.length_range, List.getD_cons_succ, List.length_cons]
      by_cases h : t < 8 * (M.length + 1)
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]

theorem length_h2b (M : List UInt8) : (Spec.h2b M).length = 8 * M.length := by
  induction M with
  | nil => simp [Spec.h2b]
  | cons b M ih => simp only [Spec.h2b, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; omega

theorem length_padded_bits (M : List UInt8) :
    (Spec.h2b M ++ Spec.pad10star1 1088 (Spec.h2b M).length).length =
      1088 * (M.length / 136 + 1) := by
  simp only [List.length_append, length_h2b, Spec.pad10star1, List.length_cons,
    List.length_replicate, List.length_singleton, List.length_nil]
  omega

theorem getElem?_pad (j u : Nat) :
    (true :: List.replicate j false ++ [true])[u]? =
      if u < j + 2 then some (u == 0 || u == j + 1) else none := by
  rcases u with _ | u
  · simp
  · rw [List.cons_append, List.getElem?_cons_succ]
    by_cases hu : u < j
    · rw [List.getElem?_append_left (by simpa using hu), List.getElem?_replicate, ite_eq_left hu,
        ite_eq_left (by omega)]
      simp; omega
    · rw [List.getElem?_append_right (by simp; omega)]
      by_cases he : u = j
      · subst he; simp
      · rw [List.getElem?_eq_none (by simp; omega), ite_eq_right (by omega)]

theorem bit_one (i : Nat) (h : i < 8) : (1 : UInt8).toBitVec.getLsbD i = (i == 0) := by
  have := (by decide : ∀ i : Fin 8, (1 : UInt8).toBitVec.getLsbD i.val = (i.val == 0))
  exact this ⟨i, h⟩

theorem bit_0x80 (i : Nat) (h : i < 8) : (0x80 : UInt8).toBitVec.getLsbD i = (i == 7) := by
  have := (by decide : ∀ i : Fin 8, (0x80 : UInt8).toBitVec.getLsbD i.val = (i.val == 7))
  exact this ⟨i, h⟩

/-- `h2b M || pad10*1(1088, 8|M|)` is `h2b` of the padded bytes. -/
theorem getElem?_padded (M : List UInt8) (t : Nat) :
    (Spec.h2b M ++ Spec.pad10star1 1088 (Spec.h2b M).length)[t]? =
      if t < 1088 * (M.length / 136 + 1) then some ((padded M (t / 8)).toBitVec.getLsbD (t % 8))
      else none := by
  have ht8 := Nat.mod_lt t (by decide : 8 > 0)
  have hlen := length_h2b M
  by_cases hm : t < 8 * M.length
  · rw [List.getElem?_append_left (by omega), getElem?_h2b, ite_eq_left hm, ite_eq_left (by omega)]
    simp only [padded, UInt8.toBitVec_or, BitVec.getLsbD_or,
      show ¬ t / 8 = M.length by omega, show ¬ t / 8 + 1 = (M.length / 136 + 1) * 136 by omega,
      ite_false, UInt8.toBitVec_zero, BitVec.getLsbD_zero, Bool.or_false]
  · rw [List.getElem?_append_right (by omega)]
    simp only [Spec.pad10star1]
    rw [getElem?_pad, hlen]
    simp only [padded, UInt8.toBitVec_or, BitVec.getLsbD_or, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : M.length ≤ t / 8), Option.getD_none, UInt8.toBitVec_zero,
      BitVec.getLsbD_zero, Bool.false_or]
    by_cases hq : t < 1088 * (M.length / 136 + 1)
    · rw [ite_eq_left (by omega), ite_eq_left hq]
      congr 1
      rw [Bool.eq_iff_iff]
      split <;> split <;>
        simp only [bit_one _ ht8, bit_0x80 _ ht8, UInt8.toBitVec_zero, BitVec.getLsbD_zero,
          Bool.or_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, iff_false,
          not_or, iff_true] <;>
        omega
    · rw [ite_eq_right (by omega), ite_eq_right hq]

/-! ## Absorbing -/

theorem getElem?_toString_toState (a : Lanes) (k : Nat) :
    (Spec.toString (toState a))[k]? = if k < 1600 then some ((a (k / 64)).getLsbD (k % 64)) else none := by
  unfold Spec.toString
  rw [List.getElem?_map]
  by_cases hk : k < 1600
  · rw [List.getElem?_range hk, ite_eq_left hk, Option.map_some]
    simp only [toState, Fin.val_ofNat]
    have e1 : k / 64 % 5 % 5 + 5 * (k / 320 % 5) = k / 64 := by omega
    have e2 : k % 64 % 64 = k % 64 := by omega
    rw [e1, e2]
  · rw [List.getElem?_eq_none (by simpa using hk), ite_eq_right hk]; rfl

/-- One absorb step of Algorithm 8 (step 6) on lanes. -/
theorem xor_block (M : List UInt8) (a : Lanes) (i : Nat) (hi : i < M.length / 136 + 1) :
    Spec.xorStr (Spec.toString (toState a))
        (((Spec.h2b M ++ Spec.pad10star1 1088 (Spec.h2b M).length).drop (i * 1088)).take 1088 ++
          List.replicate (1600 - 1088) false) =
      Spec.toString (toState fun j => a j ^^^ block (padded M) i j) := by
  apply List.ext_getElem?
  intro k
  rw [Spec.xorStr, List.getElem?_zipWith, getElem?_toString_toState, getElem?_toString_toState]
  by_cases hk : k < 1600
  · rw [ite_eq_left hk, ite_eq_left hk]
    by_cases hr : k < 1088
    · rw [List.getElem?_append_left (by simp only [List.length_take, List.length_drop, length_padded_bits]; omega),
        List.getElem?_take, ite_eq_left hr, List.getElem?_drop, getElem?_padded, ite_eq_left (by omega)]
      simp only [block, BitVec.getLsbD_xor, ite_eq_left (show k / 64 < 17 by omega),
        getLsbD_le64 _ _ _ (Nat.mod_lt k (by decide : 64 > 0))]
      have e1 : (i * 1088 + k) / 8 = 136 * i + 8 * (k / 64) + k % 64 / 8 := by omega
      have e2 : (i * 1088 + k) % 8 = k % 64 % 8 := by omega
      rw [e1, e2]
    · rw [List.getElem?_append_right (by simp only [List.length_take, List.length_drop, length_padded_bits]; omega),
        List.getElem?_replicate, ite_eq_left (by simp only [List.length_take, List.length_drop, length_padded_bits]; omega)]
      simp [block, show ¬ k / 64 < 17 by omega]
  · rw [ite_eq_right hk, ite_eq_right hk]

theorem absorb_eq (M : List UInt8) (n : Nat) (hn : n ≤ M.length / 136 + 1) :
    (List.range n).foldl
        (fun S i => Spec.keccakP (Spec.xorStr S
          (((Spec.h2b M ++ Spec.pad10star1 1088 (Spec.h2b M).length).drop (i * 1088)).take 1088 ++
            List.replicate (1600 - 1088) false)))
        (List.replicate 1600 false) =
      Spec.toString (toState (absorb (padded M) zero n)) := by
  induction n with
  | zero =>
    apply List.ext_getElem?
    intro k
    simp only [List.range_zero, List.foldl_nil]
    rw [getElem?_toString_toState, List.getElem?_replicate]
    simp [absorb, zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl, absorb, absorbBlock]
    rw [xor_block M _ n (by omega), toState_keccakF]

/-! ## Squeezing -/

theorem squeeze_eq (S : List Bool) (h : S.length = 1600) :
    Spec.squeeze Spec.keccakP 1088 256 S = S.take 256 := by
  unfold Spec.squeeze
  rw [show 256 / 1088 + 1 = 0 + 1 from rfl, Spec.squeeze.go]
  have : 256 ≤ ([] ++ S.take 1088).length := by
    rw [List.nil_append, List.length_take, h]; decide
  rw [ite_eq_left this, List.nil_append, List.take_take, show min 256 1088 = 256 from rfl]

theorem byte_bits (v : BitVec 8) :
    UInt8.ofNat ((List.range 8).foldr (fun i acc => acc + if v.getLsbD i then 2 ^ i else 0) 0) =
      UInt8.ofBitVec v := by
  revert v; decide

theorem b2h_eq (a : Lanes) : Spec.b2h ((Spec.toString (toState a)).take 256) = digest a := by
  apply List.ext_getElem
  · simp [Spec.b2h, digest, toString_length]
  · intro k h1 h2
    simp only [digest, List.length_map, List.length_range] at h2
    simp only [Spec.b2h, digest, List.getElem_map, List.getElem_range]
    rw [← byte_bits]
    have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
    rw [hr]
    have hb : ∀ i < 8, ((Spec.toString (toState a)).take 256).getD (8 * k + i) false =
        ((a (k / 8)).extractLsb' (8 * (k % 8)) 8).getLsbD i := by
      intro i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), getElem?_toString_toState,
        ite_eq_left (by omega), Option.getD_some, BitVec.getLsbD_extractLsb']
      simp only [hi, decide_true, Bool.true_and]
      have e1 : (8 * k + i) / 64 = k / 8 := by omega
      have e2 : (8 * k + i) % 64 = 8 * (k % 8) + i := by omega
      rw [e1, e2]
    simp only [List.foldr, hb _ (by decide : 0 < 8), hb _ (by decide : 1 < 8), hb _ (by decide : 2 < 8),
      hb _ (by decide : 3 < 8), hb _ (by decide : 4 < 8), hb _ (by decide : 5 < 8),
      hb _ (by decide : 6 < 8), hb _ (by decide : 7 < 8)]

/-! ## Keccak-256 -/

/-- FIPS 202 Keccak-256 is the byte-level sponge over the padded message. -/
theorem keccak256_eq (M : List UInt8) :
    Spec.keccak256 M = digest (absorb (padded M) zero (M.length / 136 + 1)) := by
  unfold Spec.keccak256 Spec.keccak Spec.sponge
  simp only [show 1600 - 512 = 1088 from rfl]
  have hP := length_padded_bits M
  rw [hP, show 1088 * (M.length / 136 + 1) / 1088 = M.length / 136 + 1 by omega]
  rw [absorb_eq M _ (Nat.le_refl _), squeeze_eq _ (toString_length _), b2h_eq]

/-! ## Chunking -/

theorem absorb_add (P : Nat → UInt8) (s : Lanes) (m n : Nat) :
    absorb P s (m + n) = absorb (fun k => P (136 * m + k)) (absorb P s m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, absorb, ih, absorb]
    congr 1
    funext j
    simp only [block, le64]
    congr 1 <;> simp only [Nat.mul_add, Nat.add_assoc]

end Keccak256
