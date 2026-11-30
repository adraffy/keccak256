import Keccak256.Spec

/-!
# Keccak-f[1600] on 64-bit lanes

The round is written once, generic over the operations it needs (`Ops`), and
instantiated with `BitVec 64` here and with expression trees in
`Keccak256.Symbolic` (which is how the wasm round body gets checked).

Lane `i = x + 5y` holds bits `A[x,y,0..63]`, bit `z` at position `z`
(`toState`). Main result: `toState_keccakF`, the lane permutation agrees with
`Spec.keccakP`.
-/

namespace Keccak256

/-- The operations a round needs. -/
structure Ops (α : Type) where
  xor : α → α → α
  and : α → α → α
  not : α → α
  rotl : α → Nat → α

/-- ρ offset (mod 64) of lane `i`. -/
def ROT (i : Nat) : Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14].getD i 0

/-- π: lane `j` of the output is lane `PI_SRC j` of the input. -/
def PI_SRC (j : Nat) : Nat :=
  [0, 6, 12, 18, 24, 3, 9, 10, 16, 22, 1, 7, 13, 19, 20, 4, 5, 11, 17, 23, 2, 8, 14, 15, 21].getD j 0

/-- ι round constants. -/
def RCL (ir : Nat) : BitVec 64 :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008].getD ir 0

section Generic
variable {α : Type} (o : Ops α)

/-- θ column parity: `a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20]`. -/
def parity (a : Nat → α) (x : Nat) : α :=
  o.xor (o.xor (o.xor (o.xor (a x) (a (x + 5))) (a (x + 10))) (a (x + 15))) (a (x + 20))

/-- θ effect on column `x`: `c[x-1] ^ rotl(c[x+1], 1)`. -/
def thetaD (a : Nat → α) (x : Nat) : α :=
  o.xor (parity o a ((x + 4) % 5)) (o.rotl (parity o a ((x + 1) % 5)) 1)

def thetaG (a : Nat → α) : Nat → α :=
  fun i => o.xor (a i) (thetaD o a (i % 5))

def rhoG (a : Nat → α) : Nat → α :=
  fun i => if ROT i = 0 then a i else o.rotl (a i) (ROT i)

def piG (a : Nat → α) : Nat → α :=
  fun j => a (PI_SRC j)

/-- χ: `a[x,y] ^ (~a[x+1,y] & a[x+2,y])`. -/
def chiG (a : Nat → α) : Nat → α :=
  fun i => o.xor (a i) (o.and (o.not (a ((i % 5 + 1) % 5 + (i - i % 5)))) (a ((i % 5 + 2) % 5 + (i - i % 5))))

/-- θ, ρ, π, χ (ι is applied separately: it reads a round constant from memory). -/
def roundG (a : Nat → α) : Nat → α :=
  chiG o (piG (rhoG o (thetaG o a)))

end Generic

/-- Lanes as `BitVec 64`. -/
def bv : Ops (BitVec 64) where
  xor := (· ^^^ ·)
  and := (· &&& ·)
  not := (~~~ ·)
  rotl := BitVec.rotateLeft

abbrev Lanes := Nat → BitVec 64

def iotaL (ir : Nat) (a : Lanes) : Lanes :=
  fun i => if i = 0 then a 0 ^^^ RCL ir else a i

def roundL (a : Lanes) (ir : Nat) : Lanes :=
  iotaL ir (roundG bv a)

/-- Keccak-f[1600] on lanes. -/
def keccakF (a : Lanes) : Lanes :=
  (List.range 24).foldl roundL a

/-- The state array of lanes `0 … 24`. -/
def toState (a : Lanes) : Spec.State :=
  fun x y z => (a (x.val + 5 * y.val)).getLsbD z.val

/-! ## The tables agree with the spec -/

theorem ROT_eq : ∀ x y : Fin 5, ROT (x.val + 5 * y.val) = Spec.ρOffset x y % 64 := by
  decide

theorem PI_SRC_eq : ∀ x y : Fin 5, PI_SRC (x.val + 5 * y.val) = (x + 3 * y).val + 5 * x.val := by
  decide

theorem RCL_eq : ∀ ir : Fin 24, ∀ z : Fin 64, (RCL ir.val).getLsbD z.val = Spec.RC ir.val z := by
  decide +kernel

/-! ## Each step agrees with the spec -/

theorem getLsbD_rotateLeft_fin (v : BitVec 64) (k : Nat) (z : Fin 64) :
    (v.rotateLeft k).getLsbD z.val = v.getLsbD (z - Fin.ofNat 64 k).val := by
  rw [BitVec.getLsbD_rotateLeft, Fin.sub_def]
  simp only [Fin.val_ofNat]
  have hz := z.isLt
  have hk := Nat.mod_lt k (by decide : 64 > 0)
  split
  · congr 1; omega
  · simp only [hz, decide_true, Bool.true_and]; congr 1; omega

private theorem idx (x y : Fin 5) : (x.val + 5 * y.val) % 5 = x.val := by omega

theorem toState_theta (a : Lanes) : toState (thetaG bv a) = Spec.θ (toState a) := by
  funext x y z
  simp only [toState, thetaG, thetaD, parity, Spec.θ, bv, idx, BitVec.getLsbD_xor,
    getLsbD_rotateLeft_fin]
  have hx := x.isLt
  have h4 : (x.val + 4) % 5 = (x - 1).val := by rw [Fin.sub_def]; simp; omega
  have h1 : (x.val + 1) % 5 = (x + 1).val := by rw [Fin.val_add]; simp
  rw [h4, h1]
  simp [show ((3 : Fin 5) : Nat) = 3 from rfl, show ((4 : Fin 5) : Nat) = 4 from rfl]

theorem toState_rho (a : Lanes) : toState (rhoG bv a) = Spec.ρ (toState a) := by
  funext x y z
  simp only [toState, rhoG, Spec.ρ, bv]
  have hz : (z - Fin.ofNat 64 (Spec.ρOffset x y)) = z - Fin.ofNat 64 (ROT (x.val + 5 * y.val)) := by
    rw [ROT_eq]; congr 1; ext; simp
  rw [hz]
  split
  · next h => rw [h]; congr 1; rw [Fin.sub_def]; simp; omega
  · rw [getLsbD_rotateLeft_fin]

theorem toState_pi (a : Lanes) : toState (piG a) = Spec.π (toState a) := by
  funext x y z
  simp only [toState, piG, Spec.π, PI_SRC_eq]

theorem toState_chi (a : Lanes) : toState (chiG bv a) = Spec.χ (toState a) := by
  funext x y z
  simp only [toState, chiG, Spec.χ, bv, idx, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  have hx := x.isLt
  have h1 : (x.val + 1) % 5 + (x.val + 5 * y.val - x.val) = (x + 1).val + 5 * y.val := by
    rw [Fin.val_add]; simp <;> omega
  have h2 : (x.val + 2) % 5 + (x.val + 5 * y.val - x.val) = (x + 2).val + 5 * y.val := by
    rw [Fin.val_add]; simp <;> omega
  rw [h1, h2]
  simp [z.isLt]

theorem toState_iota (a : Lanes) (ir : Nat) (h : ir < 24) :
    toState (iotaL ir a) = Spec.ι ir (toState a) := by
  funext x y z
  simp only [toState, iotaL, Spec.ι]
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    simp [BitVec.getLsbD_xor, ← RCL_eq ⟨ir, h⟩ z]
  · rw [ite_eq_right hxy, ite_eq_right]
    intro h0; apply hxy; constructor <;> ext <;> simp <;> omega

theorem toState_round (a : Lanes) (ir : Nat) (h : ir < 24) :
    toState (roundL a ir) = Spec.Rnd (toState a) ir := by
  simp only [roundL, roundG, Spec.Rnd, toState_iota _ _ h, toState_chi, toState_pi, toState_rho,
    toState_theta]

/-! ## The permutation -/

theorem toString_length (A : Spec.State) : (Spec.toString A).length = 1600 := by
  simp [Spec.toString]

/-- `ofString ∘ toString = id`. -/
theorem lookup_toString (A : Spec.State) : Spec.lookup (Spec.toString A).toArray = A := by
  funext x y z
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
  have hk : 64 * (5 * y.val + x.val) + z.val < 1600 := by omega
  unfold Spec.lookup Spec.toString
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]
  congr 1 <;> ext <;> simp only [Fin.val_ofNat] <;> omega

/-- Algorithm 7 as literally written: convert once, run 24 rounds, convert back. -/
theorem keccakP_eq_alg7 (A : Spec.State) :
    Spec.keccakP (Spec.toString A) =
      Spec.toString ((List.range 24).foldl Spec.Rnd (Spec.ofString (Spec.toString A))) := by
  unfold Spec.keccakP Spec.ofString
  rw [lookup_toString]
  generalize List.range 24 = l
  induction l generalizing A with
  | nil => simp only [List.foldl]
  | cons ir l ih => simp only [List.foldl, lookup_toString]; exact ih _

theorem toState_keccakF (a : Lanes) :
    Spec.keccakP (Spec.toString (toState a)) = Spec.toString (toState (keccakF a)) := by
  unfold Spec.keccakP keccakF
  have hl : ∀ ir ∈ List.range 24, ir < 24 := fun _ h => List.mem_range.mp h
  generalize List.range 24 = l at hl ⊢
  induction l generalizing a with
  | nil => simp only [List.foldl]
  | cons ir l ih =>
    simp only [List.foldl, lookup_toString]
    rw [← toState_round _ _ (hl ir (List.mem_cons_self ..))]
    exact ih _ (fun j hj => hl j (List.mem_cons_of_mem _ hj))

end Keccak256
