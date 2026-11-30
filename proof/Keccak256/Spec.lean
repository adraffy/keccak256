/-!
# Keccak-256, as specified by FIPS 202

A direct transliteration of NIST FIPS 202 (August 2015), for `b = 1600`
(`w = 64`, `ℓ = 6`) and `nr = 24`:

* §3.1     state array `A[x,y,z]` and its conversion to/from strings
* §3.2     step mappings θ, ρ, π, χ, ι  (Algorithms 1–6)
* §3.3     `KECCAK-p[1600, 24]`          (Algorithm 7)
* §4       `SPONGE[f, pad, r]`           (Algorithm 8)
* §5.1     `pad10*1`                     (Algorithm 9)
* §5.2     `KECCAK[c]`
* App. B.1 byte strings ↔ bit strings (`h2b` / `b2h`)

Ethereum's `keccak256` is `KECCAK[512](M, 256)` on the bits of `M` (the
original Keccak submission: no SHA-3 domain suffix).

Everything here favours fidelity to the document over efficiency. The one
concession, in `keccakP`, is proved equal to the literal algorithm.
-/

namespace Keccak256.Spec

/-- §3.1.1: the state array, `A x y z = A[x,y,z]`. -/
abbrev State := Fin 5 → Fin 5 → Fin 64 → Bool

/-- Bit `w(5y+x)+z` of `a`. Separate (and `noinline`) so that `ofString`
converts `S` to an array once rather than on every access. -/
@[noinline] def lookup (a : Array Bool) : State :=
  fun x y z => a.getD (64 * (5 * y.val + x.val) + z.val) false

/-- §3.1.2: `A[x,y,z] = S[w(5y+x)+z]`. -/
def ofString (S : List Bool) : State := lookup S.toArray

/-- §3.1.3: the string with `S[w(5y+x)+z] = A[x,y,z]`, i.e.
`Plane(0) || … || Plane(4)` with `Plane(j) = Lane(0,j) || … || Lane(4,j)`. -/
def toString (A : State) : List Bool :=
  (List.range 1600).map fun k =>
    A (Fin.ofNat 5 (k / 64 % 5)) (Fin.ofNat 5 (k / 320)) (Fin.ofNat 64 (k % 64))

/-- §3.2.1, Algorithm 1. -/
def θ (A : State) : State :=
  let C (x : Fin 5) (z : Fin 64) := A x 0 z ^^ A x 1 z ^^ A x 2 z ^^ A x 3 z ^^ A x 4 z
  let D (x : Fin 5) (z : Fin 64) := C (x - 1) z ^^ C (x + 1) (z - 1)
  fun x y z => A x y z ^^ D x z

/-- The lane `(x, y)` visited at step `t` of Algorithm 2:
`(x, y) = (1, 0)`, then `(x, y) ← (y, (2x + 3y) mod 5)`. -/
def ρPos : Nat → Fin 5 × Fin 5
  | 0 => (1, 0)
  | t + 1 => let (x, y) := ρPos t; (y, 2 * x + 3 * y)

/-- The offset Algorithm 2 rotates lane `(x, y)` by: `(t+1)(t+2)/2` for the
step `t ∈ [0, 24)` that visits it, and `0` for the unvisited lane `(0, 0)`. -/
def ρOffset (x y : Fin 5) : Nat :=
  match (List.range 24).find? (fun t => ρPos t == (x, y)) with
  | some t => (t + 1) * (t + 2) / 2
  | none => 0

/-- §3.2.2, Algorithm 2: `A′[x,y,z] = A[x,y,(z − (t+1)(t+2)/2) mod w]`. -/
def ρ (A : State) : State :=
  fun x y z => A x y (z - Fin.ofNat 64 (ρOffset x y))

/-- §3.2.3, Algorithm 3: `A′[x,y,z] = A[(x + 3y) mod 5, x, z]`. -/
def π (A : State) : State :=
  fun x y z => A (x + 3 * y) x z

/-- §3.2.4, Algorithm 4: `A′[x,y,z] = A[x,y,z] ⊕ ((A[(x+1) mod 5,y,z] ⊕ 1) ⋅ A[(x+2) mod 5,y,z])`. -/
def χ (A : State) : State :=
  fun x y z => A x y z ^^ ((A (x + 1) y z ^^ true) && A (x + 2) y z)

/-- §3.2.5, Algorithm 5: the LFSR bit `rc(t)`. `R` is `R[0] … R[7]`. -/
def rc (t : Nat) : Bool :=
  if t % 255 = 0 then true
  else
    let step (R : List Bool) : List Bool :=
      let R := false :: R -- R = 0 || R
      let R8 := R.getD 8 false
      let R := R.set 0 (R.getD 0 false ^^ R8)
      let R := R.set 4 (R.getD 4 false ^^ R8)
      let R := R.set 5 (R.getD 5 false ^^ R8)
      let R := R.set 6 (R.getD 6 false ^^ R8)
      R.take 8 -- Trunc₈
    let R := (List.range (t % 255)).foldl (fun R _ => step R)
      [true, false, false, false, false, false, false, false]
    R.getD 0 false

/-- Algorithm 6, steps 2–3: `RC = 0^w`, then `RC[2^j − 1] = rc(j + 7·ir)` for `j ∈ [0, ℓ]`. -/
def RC (ir : Nat) (z : Fin 64) : Bool :=
  (List.range 7).any fun j => z.val == 2 ^ j - 1 && rc (j + 7 * ir)

/-- §3.2.5, Algorithm 6: `A′[0,0,z] = A[0,0,z] ⊕ RC[z]`. -/
def ι (ir : Nat) (A : State) : State :=
  fun x y z => if x = 0 ∧ y = 0 then A x y z ^^ RC ir z else A x y z

/-- §3.3: `Rnd(A, ir) = ι(χ(π(ρ(θ(A)))), ir)`. -/
def Rnd (A : State) (ir : Nat) : State :=
  ι ir (χ (π (ρ (θ A))))

/-- §3.3, Algorithm 7: `KECCAK-p[1600, 24](S)`, rounds `ir = 12 + 2ℓ − nr = 0 … 23`:
`A = ofString S`; `A = Rnd(A, ir)` for each round; return `toString A`.

Written to convert back to a string after every round, which is the same
function (`keccakP_eq_alg7`) but keeps evaluation linear: Lean compiles a
state (a function) lazily, so 24 nested rounds would be re-evaluated per bit.
(`lookup S.toArray` is `ofString S`, spelled so the array is built once.) -/
def keccakP (S : List Bool) : List Bool :=
  (List.range 24).foldl (fun S ir => toString (Rnd (lookup S.toArray) ir)) S

/-- §5.1, Algorithm 9: `pad10*1(x, m) = 1 || 0^j || 1`, `j = (−m − 2) mod x`. -/
def pad10star1 (x m : Nat) : List Bool :=
  let j := (x - (m + 2) % x) % x
  true :: List.replicate j false ++ [true]

/-- `X ⊕ Y` on equal-length strings. -/
def xorStr (X Y : List Bool) : List Bool := List.zipWith (· ^^ ·) X Y

/-- §4, Algorithm 8, steps 7–10 (squeezing). The loop runs at most `⌈d/r⌉`
times; `fuel` makes the termination evident. -/
def squeeze (f : List Bool → List Bool) (r d : Nat) (S : List Bool) : List Bool :=
  go (d / r + 1) [] S
where
  go : Nat → List Bool → List Bool → List Bool
    | 0, Z, _ => Z.take d
    | fuel + 1, Z, S =>
      let Z := Z ++ S.take r -- step 8: Z = Z || Trunc_r(S)
      if d ≤ Z.length then Z.take d -- step 9
      else go fuel Z (f S) -- step 10

/-- §4, Algorithm 8: `SPONGE[f, pad, r](N, d)` with `b = 1600`. -/
def sponge (f : List Bool → List Bool) (pad : Nat → Nat → List Bool) (r : Nat)
    (N : List Bool) (d : Nat) : List Bool :=
  let P := N ++ pad r N.length -- step 1
  let n := P.length / r -- step 2
  let c := 1600 - r -- step 3
  let Pi (i : Nat) := (P.drop (i * r)).take r -- step 4
  let S := (List.range n).foldl -- steps 5–6
    (fun S i => f (xorStr S (Pi i ++ List.replicate c false)))
    (List.replicate 1600 false)
  squeeze f r d S

/-- §5.2: `KECCAK[c] = SPONGE[KECCAK-p[1600, 24], pad10*1, 1600 − c]`. -/
def keccak (c : Nat) (N : List Bool) (d : Nat) : List Bool :=
  sponge keccakP pad10star1 (1600 - c) N d

/-- Appendix B.1: each byte contributes its bits least-significant first. -/
def h2b (M : List UInt8) : List Bool :=
  M.flatMap fun byte => (List.range 8).map fun i => byte.toNat.testBit i

/-- Appendix B.1, inverse of `h2b` on strings whose length is a multiple of 8. -/
def b2h (S : List Bool) : List UInt8 :=
  (List.range (S.length / 8)).map fun k =>
    UInt8.ofNat ((List.range 8).foldr (fun i acc => acc + if S.getD (8 * k + i) false then 2 ^ i else 0) 0)

/-- Ethereum's Keccak-256: `KECCAK[512](M, 256)`. -/
def keccak256 (M : List UInt8) : List UInt8 :=
  b2h (keccak 512 (h2b M) 256)

end Keccak256.Spec
