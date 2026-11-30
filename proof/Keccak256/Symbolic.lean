import Keccak256.Program
import Keccak256.Wasm.Exec

/-!
# The round body, by symbolic execution

`srun` executes straight-line `i64` code over expression trees. It is proved
sound once (`srun_sound`); the kernel then runs it on `Program.roundCode` and
compares each output lane with `roundG` over trees (`round_check`), and
`eval_roundG` carries that to `BitVec 64`. Result: `run_roundCode`.
-/

namespace Keccak256.Symbolic
open Wasm

inductive Sym where
  | var (i : Nat)
  | const (v : BitVec 64)
  | xor (a b : Sym)
  | and (a b : Sym)
  | rotl (a b : Sym)
  deriving DecidableEq

def Sym.eval (env : Nat → BitVec 64) : Sym → BitVec 64
  | .var i => env i
  | .const v => v
  | .xor a b => a.eval env ^^^ b.eval env
  | .and a b => a.eval env &&& b.eval env
  | .rotl a b => (a.eval env).rotateLeft (b.eval env).toNat

def sym : Ops Sym where
  xor := .xor
  and := .and
  not a := .xor a (.const (BitVec.allOnes 64))
  rotl a k := .rotl a (.const (BitVec.ofNat 64 k))

theorem rotateLeft_mod (v : BitVec 64) (k : Nat) : v.rotateLeft (k % 2 ^ 64) = v.rotateLeft k := by
  unfold BitVec.rotateLeft
  congr 1
  omega

section
variable (env : Nat → BitVec 64)

theorem eval_parity (a : Nat → Sym) (x : Nat) :
    (parity sym a x).eval env = parity bv (fun j => (a j).eval env) x := by
  simp only [parity, sym, bv, Sym.eval]

theorem eval_thetaG (a : Nat → Sym) :
    (fun j => (thetaG sym a j).eval env) = thetaG bv (fun j => (a j).eval env) := by
  funext i
  simp only [thetaG, thetaD, parity, sym, bv, Sym.eval, BitVec.toNat_ofNat, rotateLeft_mod]

theorem eval_rhoG (a : Nat → Sym) :
    (fun j => (rhoG sym a j).eval env) = rhoG bv (fun j => (a j).eval env) := by
  funext i
  simp only [rhoG]
  split
  · rfl
  · simp only [sym, bv, Sym.eval, BitVec.toNat_ofNat, rotateLeft_mod]

theorem eval_chiG (a : Nat → Sym) (i : Nat) :
    (chiG sym a i).eval env = chiG bv (fun j => (a j).eval env) i := by
  simp only [chiG, sym, bv, Sym.eval, BitVec.xor_allOnes]

theorem eval_roundG (a : Nat → Sym) (i : Nat) :
    (roundG sym a i).eval env = roundG bv (fun j => (a j).eval env) i := by
  rw [roundG, eval_chiG, roundG]
  congr 1
  funext j
  simp only [piG]
  rw [show (rhoG sym (thetaG sym a) (PI_SRC j)).eval env =
      (fun j => (rhoG sym (thetaG sym a) j).eval env) (PI_SRC j) from rfl, eval_rhoG, eval_thetaG]
end

/-! ## Symbolic execution -/

structure SState where
  locals : Nat → Option Sym -- `none`: not an i64 local this code may touch
  stack : List Sym

def sstep : Instr → SState → Option SState
  | .localGet i, s => (s.locals i).map fun v => { s with stack := v :: s.stack }
  | .localSet i, s => match s.stack, s.locals i with
    | v :: st, some _ => some { locals := upd s.locals i (some v), stack := st }
    | _, _ => none
  | .localTee i, s => match s.stack, s.locals i with
    | v :: st, some _ => some { locals := upd s.locals i (some v), stack := v :: st }
    | _, _ => none
  | .i64Const v, s => some { s with stack := .const v :: s.stack }
  | .i64Xor, s => match s.stack with
    | b :: a :: st => some { s with stack := .xor a b :: st }
    | _ => none
  | .i64And, s => match s.stack with
    | b :: a :: st => some { s with stack := .and a b :: st }
    | _ => none
  | .i64Rotl, s => match s.stack with
    | b :: a :: st => some { s with stack := .rotl a b :: st }
    | _ => none
  | _, _ => none

def srun : List Instr → SState → Option SState
  | [], s => some s
  | i :: is, s => (sstep i s).bind (srun is)

/-- `c` is an instance of `s` under `env`. -/
def Rel (env : Nat → BitVec 64) (s : SState) (c : Config) : Prop :=
  (∀ i v, s.locals i = some v → c.locals i = .i64 (v.eval env)) ∧
    c.stack = s.stack.map fun v => .i64 (v.eval env)

theorem bin_sound (env : Nat → BitVec 64) (fuel : Nat) (i : Instr) (f : Sym → Sym → Sym)
    (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hf : ∀ a b, (f a b).eval env = g (a.eval env) (b.eval env))
    (hrun : ∀ (c : Config) x y st, c.stack = .i64 y :: .i64 x :: st →
      runI fuel i c = .ok { c with stack := .i64 (g x y) :: st })
    (s s' : SState)
    (h : (match s.stack with
      | b :: a :: st => some { s with stack := f a b :: st }
      | _ => none) = some s')
    (c : Config) (hc : Rel env s c) :
    ∃ c', runI fuel i c = .ok c' ∧ Rel env s' c' ∧ c'.mem = c.mem ∧
      (∀ j, s.locals j = none → c'.locals j = c.locals j) ∧
      (∀ j, s'.locals j = none ↔ s.locals j = none) := by
  obtain ⟨hl, hs⟩ := hc
  cases hst : s.stack with
  | nil => simp [hst] at h
  | cons b rest =>
    cases rest with
    | nil => simp [hst] at h
    | cons a st =>
      simp only [hst, Option.some.injEq] at h; subst h
      rw [hst] at hs; simp only [List.map_cons] at hs
      refine ⟨{ c with stack := .i64 (g (a.eval env) (b.eval env)) :: st.map (fun v => .i64 (v.eval env)) },
        hrun c _ _ _ hs, ⟨hl, ?_⟩, rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
      simp [hf]

theorem sstep_sound (env : Nat → BitVec 64) (fuel : Nat) (i : Instr) (s s' : SState)
    (h : sstep i s = some s') (c : Config) (hc : Rel env s c) :
    ∃ c', runI fuel i c = .ok c' ∧ Rel env s' c' ∧ c'.mem = c.mem ∧
      (∀ j, s.locals j = none → c'.locals j = c.locals j) ∧
      (∀ j, s'.locals j = none ↔ s.locals j = none) := by
  obtain ⟨hl, hs⟩ := hc
  have hupd : ∀ (j : Nat) (v : Sym), s.locals j ≠ none →
      (∀ k, (upd s.locals j (some v)) k = none ↔ s.locals k = none) := by
    intro j v hj k; simp only [upd]; split <;> simp_all
  have hrel : ∀ (j : Nat) (v : Sym) (st : List Sym),
      (∀ k w, upd s.locals j (some v) k = some w →
        upd c.locals j (.i64 (v.eval env)) k = .i64 (w.eval env)) := by
    intro j v st k w hk; simp only [upd] at hk ⊢
    by_cases hkj : k = j
    · simp only [hkj, ite_true, Option.some.injEq] at hk ⊢; rw [hk]
    · simp only [hkj, ite_false] at hk ⊢; exact hl k w hk
  have hframe : ∀ (j : Nat) (v : Val), s.locals j ≠ none →
      ∀ k, s.locals k = none → upd c.locals j v k = c.locals k := by
    intro j v hj k hk; simp only [upd]; split
    · simp_all
    · rfl
  cases i <;> simp only [sstep, reduceCtorEq] at h
  case localGet j =>
    cases hj : s.locals j with
    | none => simp [hj] at h
    | some v =>
      simp only [hj, Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨push c (c.locals j), by simp [runI, step], ⟨hl, by simp [push, hs, hl j v hj]⟩, rfl,
        fun _ _ => rfl, fun _ => Iff.rfl⟩
  case localSet j =>
    cases hst : s.stack with
    | nil => simp [hst] at h
    | cons v st =>
      cases hj : s.locals j with
      | none => simp [hst, hj] at h
      | some w =>
        simp only [hst, hj, Option.some.injEq] at h; subst h
        rw [hst] at hs
        exact ⟨⟨upd c.locals j (.i64 (v.eval env)), st.map (fun v => .i64 (v.eval env)), c.mem⟩,
          by simp [runI, step, hs], ⟨hrel j v st, rfl⟩, rfl, hframe j _ (by simp [hj]),
          hupd j v (by simp [hj])⟩
  case localTee j =>
    cases hst : s.stack with
    | nil => simp [hst] at h
    | cons v st =>
      cases hj : s.locals j with
      | none => simp [hst, hj] at h
      | some w =>
        simp only [hst, hj, Option.some.injEq] at h; subst h
        rw [hst] at hs
        exact ⟨⟨upd c.locals j (.i64 (v.eval env)), .i64 (v.eval env) :: st.map (fun v => .i64 (v.eval env)),
            c.mem⟩,
          by simp [runI, step, hs], ⟨hrel j v st, by simp⟩, rfl, hframe j _ (by simp [hj]),
          hupd j v (by simp [hj])⟩
  case i64Const v =>
    simp only [Option.some.injEq] at h; subst h
    exact ⟨push c (.i64 v), by simp [runI, step], ⟨hl, by simp [push, hs, Sym.eval]⟩, rfl,
      fun _ _ => rfl, fun _ => Iff.rfl⟩
  case i64And => exact bin_sound env fuel _ _ _ (fun _ _ => rfl) (fun c x y st h => by simp [runI, step, h]) s s' h c ⟨hl, hs⟩
  case i64Xor => exact bin_sound env fuel _ _ _ (fun _ _ => rfl) (fun c x y st h => by simp [runI, step, h]) s s' h c ⟨hl, hs⟩
  case i64Rotl => exact bin_sound env fuel _ _ (fun x y => x.rotateLeft y.toNat) (fun _ _ => rfl) (fun c x y st h => by simp [runI, step, h]) s s' h c ⟨hl, hs⟩

theorem srun_sound (env : Nat → BitVec 64) (fuel : Nat) (code : List Instr) (s s' : SState)
    (h : srun code s = some s') (c : Config) (hc : Rel env s c) :
    ∃ c', run fuel code c = .ok c' ∧ Rel env s' c' ∧ c'.mem = c.mem ∧
      (∀ j, s.locals j = none → c'.locals j = c.locals j) ∧
      (∀ j, s'.locals j = none ↔ s.locals j = none) := by
  induction code generalizing s c with
  | nil =>
    simp only [srun, Option.some.injEq] at h; subst h
    exact ⟨c, by simp [run], hc, rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩
  | cons i is ih =>
    simp only [srun, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    obtain ⟨c1, r1, hc1, m1, f1, n1⟩ := sstep_sound env fuel i s s1 h1 c hc
    obtain ⟨c2, r2, hc2, m2, f2, n2⟩ := ih s1 h2 c1 hc1
    refine ⟨c2, ?_, hc2, m2.trans m1, fun j hj => (f2 j ((n1 j).mpr hj)).trans (f1 j hj),
      fun j => (n2 j).trans (n1 j)⟩
    rw [run, r1]; exact r2

/-! ## The round reads only lanes 0–24 -/

theorem PI_SRC_lt : ∀ j < 25, PI_SRC j < 25 := by decide

section
variable {α : Type} (o : Ops α) (a b : Nat → α) (h : ∀ j < 25, a j = b j)
include h

theorem parity_congr (x : Nat) (hx : x < 5) : parity o a x = parity o b x := by
  simp only [parity, h x (by omega), h (x + 5) (by omega), h (x + 10) (by omega), h (x + 15) (by omega),
    h (x + 20) (by omega)]

theorem thetaG_congr (k : Nat) (hk : k < 25) : thetaG o a k = thetaG o b k := by
  simp only [thetaG, thetaD, h k hk, parity_congr o a b h _ (Nat.mod_lt _ (by decide))]

theorem roundG_congr (i : Nat) (hi : i < 25) : roundG o a i = roundG o b i := by
  have hp : ∀ j < 25, piG (rhoG o (thetaG o a)) j = piG (rhoG o (thetaG o b)) j := by
    intro j hj
    simp only [piG, rhoG, thetaG_congr o a b h _ (PI_SRC_lt j hj)]
  simp only [roundG, chiG, hp i hi, hp ((i % 5 + 1) % 5 + (i - i % 5)) (by omega),
    hp ((i % 5 + 2) % 5 + (i - i % 5)) (by omega)]
end

/-! ## The round -/

/-- Before the round: the 56 i64 locals (lanes, ρπ temporaries, θ parities and
effect) are symbolic; nothing else may be touched. -/
def s0 : SState where
  locals i := if 2 ≤ i ∧ i < 58 then some (.var i) else none
  stack := []

def expected (i : Nat) : Sym := roundG sym (fun j => .var (Program.A j)) i

def roundCheck : Bool :=
  match srun Program.roundCode s0 with
  | some s => s.stack.isEmpty && (List.range 25).all fun i => s.locals (Program.A i) == some (expected i)
  | none => false

theorem round_check : roundCheck = true := by decide +kernel

theorem run_roundCode (fuel : Nat) (c : Config) (a : Lanes) (hs : c.stack = [])
    (ha : ∀ j, 2 ≤ j → j < 58 → ∃ v, c.locals j = .i64 v)
    (hl : ∀ i < 25, c.locals (Program.A i) = .i64 (a i)) :
    ∃ c', run fuel Program.roundCode c = .ok c' ∧ c'.stack = [] ∧ c'.mem = c.mem ∧
      (∀ i < 25, c'.locals (Program.A i) = .i64 (roundG bv a i)) ∧
      (∀ j, 2 ≤ j → j < 58 → ∃ v, c'.locals j = .i64 v) ∧
      (∀ j, ¬ (2 ≤ j ∧ j < 58) → c'.locals j = c.locals j) := by
  -- an environment matching `c` on the i64 locals
  let env : Nat → BitVec 64 := fun j => match c.locals j with | .i64 v => v | .i32 _ => 0
  have henv : ∀ j, 2 ≤ j → j < 58 → c.locals j = .i64 (env j) := by
    intro j h1 h2; obtain ⟨v, hv⟩ := ha j h1 h2; simp only [env]; rw [hv]
  have hc : Rel env s0 c := by
    refine ⟨fun j v hj => ?_, by simp [hs, s0]⟩
    simp only [s0] at hj; split at hj
    · next h => simp only [Option.some.injEq] at hj; subst hj; simp [Sym.eval, henv j h.1 h.2]
    · simp at hj
  have hcheck := round_check
  unfold roundCheck at hcheck
  generalize hsr : srun Program.roundCode s0 = r at hcheck
  cases r with
  | none => exact absurd hcheck (by simp)
  | some s =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.mem_range, beq_iff_eq]
      at hcheck
    obtain ⟨hst, hlanes⟩ := hcheck
    obtain ⟨c', hrun, ⟨hl', hs'⟩, hm, hf, hn⟩ := srun_sound env fuel _ _ _ hsr c hc
    refine ⟨c', hrun, by simp [hs', hst], hm, ?_, ?_, ?_⟩
    · intro i hi
      rw [hl' _ _ (hlanes i hi), expected, eval_roundG]
      apply congrArg Val.i64
      apply roundG_congr _ _ _ _ i hi
      intro j hj
      have := hl j hj
      simp only [Program.A] at this
      simp only [Sym.eval, env, Program.A, this]
    · intro j h1 h2
      cases hv : s.locals j with
      | none => have := (hn j).mp hv; simp [s0, h1, h2] at this
      | some v => exact ⟨_, hl' j v hv⟩
    · intro j hj; exact hf j (by simp [s0, hj])

end Keccak256.Symbolic
