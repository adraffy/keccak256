import Keccak256.Symbolic
import Std.Tactic.BVDecide

/-!
# `keccak256.wasm` computes Keccak-256

Main results:

* `hash_final`: `hash(len, mode)` with `MORE` clear pads the `len` input bytes
  in memory and leaves the digest of the absorbed state in bytes 0–31.
* `hash_more`: with `MORE` set (and `len` a multiple of 136) it absorbs the
  input blocks and leaves the 25-lane state in bytes 0–199.
* `keccak256_correct`: a fresh call (`mode = 0`) computes `Spec.keccak256`.
-/

namespace Keccak256.Correct
open Wasm Program

/-! ## Running code -/

theorem run_nil (fuel : Nat) (c : Config) : run fuel [] c = .ok c := by simp [run]

theorem run_cons (fuel : Nat) (i : Instr) (is : List Instr) (c : Config) :
    run fuel (i :: is) c = match runI fuel i c with
      | .ok c' => run fuel is c'
      | r => r := by
  rw [run]; cases runI fuel i c <;> rfl

theorem run_append (fuel : Nat) (a b : List Instr) (c : Config) :
    run fuel (a ++ b) c = match run fuel a c with
      | .ok c' => run fuel b c'
      | r => r := by
  induction a generalizing c with
  | nil => simp [run_nil]
  | cons i a ih =>
    rw [List.cons_append, run_cons, run_cons]
    cases runI fuel i c <;> simp [ih]

theorem run_append_ok {fuel : Nat} {a b : List Instr} {c c' : Config}
    (h : run fuel a c = .ok c') : run fuel (a ++ b) c = run fuel b c' := by
  rw [run_append, h]

theorem run_singleton (fuel : Nat) (i : Instr) (c : Config) : run fuel [i] c = runI fuel i c := by
  rw [run_cons]; cases runI fuel i c <;> simp [run_nil]

@[simp] theorem upd_same {α} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by simp [upd]
@[simp] theorem upd_ne {α} (f : Nat → α) (i j : Nat) (v : α) (h : j ≠ i) : upd f i v j = f j := by
  simp [upd, h]

theorem toNat_ofNat32 (x : Nat) (h : x < 2 ^ 32) : (BitVec.ofNat 32 x).toNat = x := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem addr_eq (x off n : Nat) (h : x + off + n ≤ MEM_SIZE) :
    addr (BitVec.ofNat 32 x) off n = some (x + off) := by
  have hx : x < 2 ^ 32 := by simp [MEM_SIZE] at h; omega
  simp only [addr, toNat_ofNat32 _ hx, h, ite_true]

/-! ## The round constants in memory -/

/-- Memory holds the data segment at `RC_PTR`. -/
def HasRC (m : Mem) : Prop := ∀ k < 192, (m (RC_PTR + k)).toNat = rcData.getD k 0

def rcMem : Mem := fun k => (rcData.getD (k - RC_PTR) 0).toUInt8

theorem rcMem_le64 : ∀ j : Fin 24, le64 rcMem (RC_PTR + 8 * j.val) = RCL j.val := by
  decide +kernel

theorem le64_congr (m m' : Mem) (k : Nat) (h : ∀ t < 8, m (k + t) = m' (k + t)) :
    le64 m k = le64 m' k := by
  have h0 := h 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [le64, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem HasRC.le64 {m : Mem} (h : HasRC m) (j : Nat) (hj : j < 24) :
    le64 m (RC_PTR + 8 * j) = RCL j := by
  rw [← rcMem_le64 ⟨j, hj⟩]
  apply le64_congr
  intro t ht
  have := h (8 * j + t) (by omega)
  simp only [rcMem, RC_PTR] at this ⊢
  rw [show 200 + 8 * j + t - 200 = 8 * j + t by omega, ← this, ← Nat.add_assoc]
  simp

/-! ## The round loop -/

/-- The i64 locals hold i64 values (they are declared i64). -/
def I64s (c : Config) : Prop := ∀ j, 2 ≤ j → j < 58 → ∃ v, c.locals j = .i64 v

theorem run_iota (fuel : Nat) (c : Config) (r : Nat) (v0 : BitVec 64) (hs : c.stack = [])
    (hR : c.locals R = .i32 (BitVec.ofNat 32 r)) (hA : c.locals (A 0) = .i64 v0) (hr : r < 24 * 8) :
    run fuel iotaCode c =
      .ok { c with locals := upd c.locals (A 0) (.i64 (v0 ^^^ le64 c.mem (r + RC_PTR))) } := by
  have ha := addr_eq r RC_PTR 8 (by simp [RC_PTR, MEM_SIZE]; omega)
  simp only [A, R, Nat.add_zero] at hA hR ⊢
  simp [iotaCode, run_cons, run_nil, runI, step, push, hR, hA, hs, ha, A, R]

theorem ofNat32_add (a b : Nat) (h : a + b < 2 ^ 32) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ofNat32_eq (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rfl

theorem run_counter (fuel : Nat) (c : Config) (j : Nat) (hj : j < 24) (hs : c.stack = [])
    (hR : c.locals R = .i32 (BitVec.ofNat 32 (8 * j))) :
    run fuel counterCode c =
      let c' := { c with locals := upd c.locals R (.i32 (BitVec.ofNat 32 (8 * (j + 1)))) }
      if j + 1 < 24 then .br 0 c' else .ok c' := by
  have hadd : BitVec.ofNat 32 (8 * j) + 8#32 = BitVec.ofNat 32 (8 * (j + 1)) := by
    rw [ofNat32_add _ _ (by omega)]; congr 1
  simp only [R] at hR ⊢
  by_cases hlt : j + 1 < 24
  · have hne : BitVec.ofNat 32 (8 * (j + 1)) ≠ 192#32 := by
      rw [Ne, ofNat32_eq _ _ (by omega) (by omega)]
      omega
    simp [counterCode, run_cons, run_nil, runI, step, push, hR, hs, hadd, hne, hlt, bool32, R]
  · have : j = 23 := by omega
    subst this
    simp [counterCode, run_cons, run_nil, runI, step, push, hR, hs, bool32, R]

theorem run_roundIter (fuel : Nat) (m : Mem) (hrc : HasRC m) (y : Lanes) (j : Nat) (hj : j < 24)
    (c : Config) (hs : c.stack = []) (hm : c.mem = m) (h64 : I64s c)
    (hR : c.locals R = .i32 (BitVec.ofNat 32 (8 * j)))
    (hl : ∀ i < 25, c.locals (A i) = .i64 (y i)) :
    ∃ c', run fuel roundLoop c = (if j + 1 < 24 then .br 0 c' else .ok c') ∧
      c'.stack = [] ∧ c'.mem = m ∧ I64s c' ∧ c'.locals R = .i32 (BitVec.ofNat 32 (8 * (j + 1))) ∧
      (∀ i < 25, c'.locals (A i) = .i64 (roundL y j i)) ∧
      (∀ k, ¬ (2 ≤ k ∧ k < 58) → k ≠ R → c'.locals k = c.locals k) := by
  obtain ⟨c1, h1, hs1, hm1, hl1, h641, hf1⟩ := Symbolic.run_roundCode fuel c y hs h64 hl
  have hR1 : c1.locals R = .i32 (BitVec.ofNat 32 (8 * j)) := (hf1 R (by simp [R])).trans hR
  have hiota := run_iota fuel c1 (8 * j) _ hs1 hR1 (hl1 0 (by decide)) (by omega)
  have hle : le64 c1.mem (8 * j + RC_PTR) = RCL j := by rw [hm1, hm, Nat.add_comm, hrc.le64 j hj]
  rw [hle] at hiota
  let l2 := upd c1.locals (A 0) (.i64 (roundG bv y 0 ^^^ RCL j))
  have hR2 : l2 R = .i32 (BitVec.ofNat 32 (8 * j)) := by
    simp only [l2]; rw [upd_ne _ _ _ _ (by simp [A, R])]; exact hR1
  have hcnt := run_counter fuel { c1 with locals := l2 } j hj hs1 hR2
  refine ⟨{ c1 with locals := upd l2 R (.i32 (BitVec.ofNat 32 (8 * (j + 1)))) }, ?_, hs1, hm1.trans hm,
    ?_, by simp, ?_, ?_⟩
  · rw [roundLoop, List.append_assoc, run_append_ok h1, run_append_ok hiota, hcnt]
  · intro k h1 h2
    simp only [l2, upd]
    split
    · simp [R] at *; omega
    · split
      · exact ⟨_, rfl⟩
      · exact h641 k h1 h2
  · intro i hi
    simp only [l2, roundL, iotaL, upd]
    rw [ite_eq_right (by simp [A, R]; omega)]
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [ite_eq_right (by simp [A]; omega), ite_eq_right h0]
      exact hl1 i hi
  · intro k hk hkR
    simp only [l2, upd]
    rw [ite_eq_right hkR, ite_eq_right (by simp [A]; omega)]
    exact hf1 k hk

theorem run_roundLoop (m : Mem) (hrc : HasRC m) (x : Lanes) :
    ∀ n j fuel (c : Config), j + n = 23 → n ≤ fuel → c.stack = [] → c.mem = m → I64s c →
      c.locals R = .i32 (BitVec.ofNat 32 (8 * j)) →
      (∀ i < 25, c.locals (A i) = .i64 ((List.range j).foldl roundL x i)) →
      ∃ c', runI fuel (.loop roundLoop) c = .ok c' ∧ c'.stack = [] ∧ c'.mem = m ∧ I64s c' ∧
        (∀ i < 25, c'.locals (A i) = .i64 (keccakF x i)) ∧
        (∀ k, ¬ (2 ≤ k ∧ k < 58) → k ≠ R → c'.locals k = c.locals k) := by
  intro n
  induction n with
  | zero =>
    intro j fuel c hj _ hs hm h64 hR hl
    obtain ⟨c', hrun, hs', hm', h64', _, hl', hf'⟩ :=
      run_roundIter fuel m hrc _ j (by omega) c hs hm h64 hR hl
    rw [ite_eq_right (by omega)] at hrun
    refine ⟨c', by rw [runI, hrun]; try rfl, hs', hm', h64', ?_, hf'⟩
    intro i hi
    rw [hl' i hi]
    have : j = 23 := by omega
    subst this
    rw [keccakF, List.range_succ (n := 23), List.foldl_append]
    rfl
  | succ n ih =>
    intro j fuel c hj hf hs hm h64 hR hl
    obtain ⟨c1, hrun, hs1, hm1, h641, hR1, hl1, hf1⟩ :=
      run_roundIter fuel m hrc _ j (by omega) c hs hm h64 hR hl
    rw [ite_eq_left (by omega)] at hrun
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hl1' : ∀ i < 25, c1.locals (A i) = .i64 ((List.range (j + 1)).foldl roundL x i) := by
      intro i hi; rw [hl1 i hi, List.range_succ, List.foldl_append]; rfl
    obtain ⟨c2, hrun2, hs2, hm2, h642, hl2, hf2⟩ :=
      ih (j + 1) f c1 (by omega) (by omega) hs1 hm1 h641 hR1 hl1'
    refine ⟨c2, ?_, hs2, hm2, h642, hl2, fun k hk hkR => (hf2 k hk hkR).trans (hf1 k hk hkR)⟩
    rw [runI, hrun]
    exact hrun2

/-! ## Absorbing one block -/

def absorbOne (i : Nat) : List Instr :=
  [.localGet (A i), .localGet P, .i64Load (8 * i), .i64Xor, .localSet (A i)]

theorem absorbCode_eq : absorbCode = (List.range 17).flatMap absorbOne := rfl

theorem run_absorbOne (fuel : Nat) (c : Config) (i p : Nat) (v : BitVec 64) (hs : c.stack = [])
    (hP : c.locals P = .i32 (BitVec.ofNat 32 p)) (hA : c.locals (A i) = .i64 v)
    (hb : p + 8 * i + 8 ≤ MEM_SIZE) :
    run fuel (absorbOne i) c =
      .ok { c with locals := upd c.locals (A i) (.i64 (v ^^^ le64 c.mem (p + 8 * i))) } := by
  have ha := addr_eq p (8 * i) 8 hb
  simp only [P] at hP
  simp [absorbOne, run_cons, run_nil, runI, step, push, hP, hA, hs, ha, P]

theorem run_absorbN (fuel : Nat) (c : Config) (p : Nat) (hp : p + 136 ≤ MEM_SIZE)
    (hs : c.stack = []) (hP : c.locals P = .i32 (BitVec.ofNat 32 p)) (y : Lanes)
    (hl : ∀ i < 25, c.locals (A i) = .i64 (y i)) :
    ∀ n ≤ 17, ∃ c', run fuel ((List.range n).flatMap absorbOne) c = .ok c' ∧ c'.stack = [] ∧
      c'.mem = c.mem ∧
      (∀ i < 25, c'.locals (A i) = .i64 (if i < n then y i ^^^ le64 c.mem (p + 8 * i) else y i)) ∧
      (∀ k, ¬ (2 ≤ k ∧ k < 27) → c'.locals k = c.locals k) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨c, by simp [run_nil], hs, rfl, fun i hi => by simp [hl i hi], fun _ _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨c1, h1, hs1, hm1, hl1, hf1⟩ := ih (by omega)
    have hP1 : c1.locals P = .i32 (BitVec.ofNat 32 p) := (hf1 P (by simp [P])).trans hP
    have hA1 := hl1 n (by omega)
    rw [ite_eq_right (by omega)] at hA1
    have h2 := run_absorbOne fuel c1 n p (y n) hs1 hP1 hA1 (by omega)
    rw [hm1] at h2
    refine ⟨{ c1 with locals := upd c1.locals (A n) (.i64 (y n ^^^ le64 c.mem (p + 8 * n))) }, ?_, hs1,
      hm1, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append_ok h1, h2]
      rw [hm1]
    · intro i hi
      by_cases hin : i = n
      · subst hin; simp
      · show upd c1.locals (A n) _ (A i) = _
        rw [upd_ne _ _ _ _ (by simp [A]; omega), hl1 i hi]
        by_cases hlt : i < n
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    · intro k hk
      simp only [upd]
      rw [ite_eq_right (by simp [A]; omega)]
      exact hf1 k hk

/-! ## The block loop -/

theorem ofNat32_le (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a ≤ BitVec.ofNat 32 b ↔ a ≤ b := by
  rw [BitVec.le_def, toNat_ofNat32 _ ha, toNat_ofNat32 _ hb]

def checkCode : List Instr := [.localGet P, .localGet END, .i32GeU, .br_if 1]
def startRounds : List Instr := [.i32Const 0, .localSet R]
def advanceCode : List Instr := [.localGet P, .i32Const 136, .i32Add, .localSet P, .br 0]

theorem blockLoop_eq :
    blockLoop = checkCode ++ (absorbCode ++ (startRounds ++ (.loop roundLoop :: advanceCode))) := rfl

theorem run_check (fuel : Nat) (c : Config) (p e : Nat) (hp : p < 2 ^ 32) (he : e < 2 ^ 32)
    (hs : c.stack = []) (hP : c.locals P = .i32 (BitVec.ofNat 32 p))
    (hE : c.locals END = .i32 (BitVec.ofNat 32 e)) :
    run fuel checkCode c = if e ≤ p then .br 1 c else .ok c := by
  simp only [P, END] at hP hE
  have hle := ofNat32_le e p he hp
  by_cases h : e ≤ p
  · have : BitVec.ofNat 32 e ≤ BitVec.ofNat 32 p := hle.mpr h
    simp [checkCode, run_cons, run_nil, runI, step, push, hP, hE, hs, bool32, P, END, this, h]
    cases c; simp_all
  · have : ¬ BitVec.ofNat 32 e ≤ BitVec.ofNat 32 p := fun h' => h (hle.mp h')
    simp [checkCode, run_cons, run_nil, runI, step, push, hP, hE, hs, bool32, P, END, this, h]
    cases c; simp_all

theorem run_startRounds (fuel : Nat) (c : Config) (hs : c.stack = []) :
    run fuel startRounds c = .ok { c with locals := upd c.locals R (.i32 (BitVec.ofNat 32 (8 * 0))) } := by
  simp [startRounds, run_cons, run_nil, runI, step, push, hs]

theorem run_advance (fuel : Nat) (c : Config) (p : Nat) (hp : p + 136 < 2 ^ 32) (hs : c.stack = [])
    (hP : c.locals P = .i32 (BitVec.ofNat 32 p)) :
    run fuel advanceCode c = .br 0 { c with locals := upd c.locals P (.i32 (BitVec.ofNat 32 (p + 136))) } := by
  have hadd : BitVec.ofNat 32 p + 136#32 = BitVec.ofNat 32 (p + 136) := ofNat32_add _ _ hp
  simp only [P] at hP ⊢
  simp [advanceCode, run_cons, run_nil, runI, step, push, hP, hs, hadd, P]

/-- At the top of the block loop: input pointer `p`, end `e`, lanes `s`. -/
structure AtBlock (m : Mem) (p e : Nat) (s : Lanes) (c : Config) : Prop where
  stack : c.stack = []
  mem : c.mem = m
  i64s : I64s c
  ptr : c.locals P = .i32 (BitVec.ofNat 32 p)
  end_ : c.locals END = .i32 (BitVec.ofNat 32 e)
  lanes : ∀ i < 25, c.locals (A i) = .i64 (s i)

/-- Locals the block loop may change. -/
def Scratch (k : Nat) : Prop := (2 ≤ k ∧ k < 59) ∨ k = R

theorem le64_shift (m : Mem) (b k : Nat) : le64 (fun t => m (b + t)) k = le64 m (b + k) := by
  simp only [le64, Nat.add_assoc]

theorem run_blockIter (fuel : Nat) (hfuel : 23 ≤ fuel) (m : Mem) (hrc : HasRC m) (s : Lanes)
    (k e : Nat) (hk : 512 + 136 * (k + 1) ≤ e) (he : e ≤ MEM_SIZE) (c : Config)
    (h : AtBlock m (512 + 136 * k) e s c) :
    ∃ c', run fuel blockLoop c = .br 0 c' ∧
      AtBlock m (512 + 136 * (k + 1)) e (absorbBlock s (block (fun t => m (512 + t)) k)) c' ∧
      (∀ j, ¬ Scratch j → c'.locals j = c.locals j) := by
  have hMS : MEM_SIZE = 65536 := rfl
  obtain ⟨hs, hm, h64, hP, hE, hl⟩ := h
  have hchk := run_check fuel c (512 + 136 * k) e (by omega) (by omega) hs hP hE
  rw [ite_eq_right (by omega)] at hchk
  obtain ⟨c1, h1, hs1, hm1, hl1, hf1⟩ :=
    run_absorbN fuel c (512 + 136 * k) (by omega) hs hP s hl 17 (Nat.le_refl _)
  let x : Lanes := fun j => s j ^^^ block (fun t => m (512 + t)) k j
  let c2 : Config := { c1 with locals := upd c1.locals R (.i32 (BitVec.ofNat 32 (8 * 0))) }
  have h2 := run_startRounds fuel c1 hs1
  have h642 : I64s c2 := by
    intro j hj1 hj2
    simp only [c2]; rw [upd_ne _ _ _ _ (by simp [R]; omega)]
    by_cases hj : j < 27
    · have := hl1 (j - 2) (by omega); simp only [A] at this
      rw [show j = 2 + (j - 2) by omega]; exact ⟨_, this⟩
    · rw [hf1 j (by omega)]; exact h64 j hj1 hj2
  have hl2 : ∀ i < 25, c2.locals (A i) = .i64 ((List.range 0).foldl roundL x i) := by
    intro i hi
    simp only [c2]; rw [upd_ne _ _ _ _ (by simp [A, R]; omega), hl1 i hi]
    simp only [List.range_zero, List.foldl_nil, x, block]
    congr 1
    by_cases h17 : i < 17
    · rw [ite_eq_left h17, ite_eq_left h17, le64_shift, hm, Nat.add_assoc]
    · rw [ite_eq_right h17, ite_eq_right h17]; simp
  obtain ⟨c3, h3, hs3, hm3, h643, hl3, hf3⟩ :=
    run_roundLoop m hrc x 23 0 fuel c2 rfl hfuel hs1 (hm1.trans hm) h642 (by simp [c2]) hl2
  have hP3 : c3.locals P = .i32 (BitVec.ofNat 32 (512 + 136 * k)) := by
    rw [hf3 P (by simp [P]) (by simp [P, R])]
    simp only [c2]; rw [upd_ne _ _ _ _ (by simp [P, R]), hf1 P (by simp [P])]; exact hP
  have h4 := run_advance fuel c3 (512 + 136 * k) (by omega) hs3 hP3
  refine ⟨{ c3 with locals := upd c3.locals P (.i32 (BitVec.ofNat 32 (512 + 136 * k + 136))) }, ?_,
    ⟨hs3, hm3, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [blockLoop_eq, run_append_ok hchk, absorbCode_eq, run_append_ok h1, run_append_ok h2, run_cons,
      h3]
    exact h4
  · intro j hj1 hj2; simp only [upd]; rw [ite_eq_right (by simp [P]; omega)]; exact h643 j hj1 hj2
  · simp only [upd_same]; rw [show 512 + 136 * k + 136 = 512 + 136 * (k + 1) by omega]
  · simp only [upd]; rw [ite_eq_right (by simp [P, END])]
    rw [hf3 END (by simp [END]) (by simp [END, R])]
    simp only [c2]; rw [upd_ne _ _ _ _ (by simp [END, R]), hf1 END (by simp [END])]; exact hE
  · intro i hi; simp only [upd]; rw [ite_eq_right (by simp [A, P]; omega)]; exact hl3 i hi
  · intro j hj
    simp only [Scratch, not_or] at hj
    simp only [upd]; rw [ite_eq_right (by simp [P] at hj ⊢; omega)]
    rw [hf3 j (by omega) hj.2]
    simp only [c2]; rw [upd_ne _ _ _ _ hj.2, hf1 j (by omega)]

theorem run_blockLoop (m : Mem) (hrc : HasRC m) (s : Lanes) (n : Nat) (hn : 512 + 136 * n ≤ MEM_SIZE) :
    ∀ r k fuel (c : Config), k + r = n → r + 23 ≤ fuel →
      AtBlock m (512 + 136 * k) (512 + 136 * n) (absorb (fun t => m (512 + t)) s k) c →
      ∃ c', runI fuel (.loop blockLoop) c = .br 0 c' ∧
        AtBlock m (512 + 136 * n) (512 + 136 * n) (absorb (fun t => m (512 + t)) s n) c' ∧
        (∀ j, ¬ Scratch j → c'.locals j = c.locals j) := by
  have hMS : MEM_SIZE = 65536 := rfl
  intro r
  induction r with
  | zero =>
    intro k fuel c hk _ h
    simp only [Nat.add_zero] at hk; subst hk
    have hchk := run_check fuel c (512 + 136 * k) (512 + 136 * k) (by omega) (by omega) h.stack h.ptr h.end_
    rw [ite_eq_left (Nat.le_refl _)] at hchk
    refine ⟨c, ?_, h, fun _ _ => rfl⟩
    rw [runI, blockLoop_eq, run_append, hchk]
  | succ r ih =>
    intro k fuel c hk hf h
    obtain ⟨c1, h1, hc1, hf1⟩ :=
      run_blockIter fuel (by omega) m hrc _ k (512 + 136 * n) (by omega) (by omega) c h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨c2, h2, hc2, hf2⟩ := ih (k + 1) f c1 (by omega) (by omega) hc1
    refine ⟨c2, ?_, hc2, fun j hj => (hf2 j hj).trans (hf1 j hj)⟩
    rw [runI, h1]
    exact h2

theorem run_mainCode (m : Mem) (hrc : HasRC m) (s : Lanes) (n : Nat) (hn : 512 + 136 * n ≤ MEM_SIZE)
    (fuel : Nat) (hf : n + 23 ≤ fuel) (c : Config)
    (h : AtBlock m 512 (512 + 136 * n) s c) :
    ∃ c', run fuel mainCode c = .ok c' ∧
      AtBlock m (512 + 136 * n) (512 + 136 * n) (absorb (fun t => m (512 + t)) s n) c' ∧
      (∀ j, ¬ Scratch j → c'.locals j = c.locals j) := by
  obtain ⟨c', h1, hc', hf'⟩ := run_blockLoop m hrc s n hn n 0 fuel c (by omega) hf (by simpa [absorb] using h)
  refine ⟨c', ?_, hc', hf'⟩
  rw [mainCode, run_singleton, runI, run_singleton, h1]
  rfl

/-! ## Loading and storing the state -/

def loadOne (i : Nat) : List Instr := [.i32Const 0, .i64Load (8 * i), .localSet (A i)]
def storeOne (b i : Nat) : List Instr := [.i32Const 0, .localGet (A (i + b)), .i64Store (8 * (i + b))]

theorem run_loadN (fuel : Nat) (c : Config) (hs : c.stack = []) :
    ∀ n ≤ 25, ∃ c', run fuel ((List.range n).flatMap loadOne) c = .ok c' ∧ c'.stack = [] ∧
      c'.mem = c.mem ∧
      (∀ i < 25, c'.locals (A i) = if i < n then .i64 (le64 c.mem (8 * i)) else c.locals (A i)) ∧
      (∀ k, ¬ (2 ≤ k ∧ k < 27) → c'.locals k = c.locals k) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨c, by simp [run_nil], hs, rfl, fun i _ => by simp, fun _ _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨c1, h1, hs1, hm1, hl1, hf1⟩ := ih (by omega)
    have ha := addr_eq 0 (8 * n) 8 (by simp [MEM_SIZE]; omega)
    refine ⟨{ c1 with locals := upd c1.locals (A n) (.i64 (le64 c.mem (8 * n))) }, ?_, hs1, hm1, ?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append_ok h1]
      simp only [Nat.zero_add] at ha
      simp [loadOne, run_cons, run_nil, runI, step, push, hs1, ha, hm1]
    · intro i hi
      by_cases hin : i = n
      · subst hin; simp
      · show upd c1.locals (A n) _ (A i) = _
        rw [upd_ne _ _ _ _ (by simp [A]; omega), hl1 i hi]
        by_cases hlt : i < n
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    · intro k hk; show upd c1.locals (A n) _ k = _
      rw [upd_ne _ _ _ _ (by simp [A]; omega)]; exact hf1 k hk

/-- Byte `k` of the lanes `s`, little-endian (what `i64.store` writes). -/
def laneByte (s : Lanes) (k : Nat) : UInt8 :=
  UInt8.ofBitVec ((s (k / 8)).extractLsb' (8 * (k % 8)) 8)

theorem run_storeN (fuel : Nat) (b : Nat) (c : Config) (s : Lanes) (hs : c.stack = [])
    (hl : ∀ i < 25, c.locals (A i) = .i64 (s i)) :
    ∀ n, b + n ≤ 25 → ∃ c', run fuel ((List.range n).flatMap (storeOne b)) c = .ok c' ∧
      c'.stack = [] ∧ c'.locals = c.locals ∧
      (∀ k, c'.mem k = if 8 * b ≤ k ∧ k < 8 * (b + n) then laneByte s k else c.mem k) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨c, by simp [run_nil], hs, rfl, fun k => by simp; omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨c1, h1, hs1, hl1, hm1⟩ := ih (by omega)
    have ha := addr_eq 0 (8 * (n + b)) 8 (by simp [MEM_SIZE]; omega)
    simp only [Nat.zero_add] at ha
    have hA : c1.locals (A (n + b)) = .i64 (s (n + b)) := by rw [hl1]; exact hl _ (by omega)
    refine ⟨{ c1 with stack := [], mem := store64 c1.mem (8 * (n + b)) (s (n + b)) }, ?_, rfl, hl1, ?_⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append_ok h1]
      simp [storeOne, run_cons, run_nil, runI, step, push, hs1, ha, hA]
    · intro k
      simp only [store64]
      by_cases hk : 8 * (n + b) ≤ k ∧ k < 8 * (n + b) + 8
      · rw [ite_eq_left hk, ite_eq_left (by omega), laneByte]
        congr 3
        · omega
        · omega
      · rw [ite_eq_right hk, hm1]
        by_cases hk' : 8 * b ≤ k ∧ k < 8 * (b + n)
        · rw [ite_eq_left hk', ite_eq_left (by omega)]
        · rw [ite_eq_right hk', ite_eq_right (by omega)]

/-! ## Padding -/

/-- Memory after the padding code, for input length `L`. -/
def padMem (m : Mem) (L : Nat) : Mem :=
  let q := (L / 136 + 1) * 136
  let m1 := upd (fill m (512 + L) (q - L) 0) (512 + L) 1
  upd m1 (511 + q) (m1 (511 + q) ||| 0x80)

theorem or_0x80 (b : UInt8) :
    UInt8.ofBitVec ((b.toBitVec.setWidth 32 ||| 128#32).setWidth 8) = b ||| 0x80 := by
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_or]
  show (b.toBitVec.setWidth 32 ||| 128#32).setWidth 8 = b.toBitVec ||| 128#8
  generalize b.toBitVec = x
  bv_decide

theorem ofNat32_sub (a b : Nat) (ha : a < 2 ^ 32) (hb : b ≤ a) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ofNat32_umod (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a % BitVec.ofNat 32 b = BitVec.ofNat 32 (a % b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le a b) ha)).symm

theorem run_padBody (fuel : Nat) (c : Config) (L : Nat) (hL : L ≤ CHUNK) (hs : c.stack = [])
    (hLEN : c.locals LEN = .i32 (BitVec.ofNat 32 L))
    (hE : c.locals END = .i32 (BitVec.ofNat 32 (512 + L))) :
    ∃ c', run fuel padBody c = .ok c' ∧ c'.stack = [] ∧ c'.mem = padMem c.mem L ∧
      c'.locals END = .i32 (BitVec.ofNat 32 (512 + (L / 136 + 1) * 136)) ∧
      (∀ k, k ≠ END → k ≠ R → c'.locals k = c.locals k) := by
  simp only [CHUNK] at hL
  have hq : (L / 136 + 1) * 136 ≤ 65008 := by omega
  have hrem := ofNat32_umod L 136 (by omega) (by omega)
  have hsub := ofNat32_sub (512 + L) (L % 136) (by omega) (by omega)
  have hadd := ofNat32_add (512 + L - L % 136) 136 (by omega)
  rw [show 512 + L - L % 136 + 136 = 512 + (L / 136 + 1) * 136 by omega] at hadd
  have hsub2 := ofNat32_sub (512 + (L / 136 + 1) * 136) (512 + L) (by omega) (by omega)
  have hsub3 := ofNat32_sub (512 + (L / 136 + 1) * 136) 1 (by omega) (by omega)
  rw [show 512 + (L / 136 + 1) * 136 - 1 = 511 + (L / 136 + 1) * 136 by omega] at hsub3
  have hn1 : (BitVec.ofNat 32 (512 + L)).toNat = 512 + L := toNat_ofNat32 _ (by omega)
  rw [show 512 + (L / 136 + 1) * 136 - (512 + L) = (L / 136 + 1) * 136 - L by omega] at hsub2
  have hn2 : (BitVec.ofNat 32 ((L / 136 + 1) * 136 - L)).toNat = (L / 136 + 1) * 136 - L :=
    toNat_ofNat32 _ (by omega)
  have hfit : 512 + L + ((L / 136 + 1) * 136 - L) ≤ MEM_SIZE := by simp [MEM_SIZE]; omega
  have ha1 := addr_eq (512 + L) 0 1 (by simp [MEM_SIZE]; omega)
  have ha2 := addr_eq (511 + (L / 136 + 1) * 136) 0 1 (by simp [MEM_SIZE]; omega)
  simp only [Nat.add_zero] at ha1 ha2
  simp only [LEN, END] at hLEN hE ⊢
  let q := (L / 136 + 1) * 136
  refine ⟨⟨upd (upd (upd c.locals 60 (.i32 (BitVec.ofNat 32 (512 + q)))) 59
      (.i32 (BitVec.ofNat 32 (511 + q)))) 59 (.i32 (BitVec.ofNat 32 (512 + q))), [],
      padMem c.mem L⟩, ?_, rfl, rfl, by simp only [upd_same]; rfl, ?_⟩
  · simp [padBody, run_cons, run_nil, runI, step, push, hs, hLEN, hE, hrem, hsub, hadd, hsub2, hsub3,
      hn1, hn2, hfit, ha1, ha2, R, END, LEN, or_0x80, padMem, q]
  · intro k h1 h2
    simp only [R, END] at h1 h2
    simp [upd, h1, h2]

theorem padMem_low (m : Mem) (L k : Nat) (hk : k < 512) : padMem m L k = m k := by
  simp only [padMem, upd, fill]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem padMem_padded (m : Mem) (M : List UInt8) (hin : ∀ k (h : k < M.length), m (512 + k) = M[k])
    (k : Nat) (hk : k < (M.length / 136 + 1) * 136) :
    padMem m M.length (512 + k) = padded M k := by
  simp only [padMem, padded, upd, fill]
  by_cases hL : k < M.length
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hin k hL,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL, Option.getD_some,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    by_cases hq : k + 1 = (M.length / 136 + 1) * 136
    · rw [ite_eq_left (by omega), ite_eq_left hq]
      by_cases he : k = M.length
      · rw [ite_eq_left (by omega), ite_eq_left he]; simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right he]; simp
    · rw [ite_eq_right (by omega), ite_eq_right hq]
      by_cases he : k = M.length
      · rw [ite_eq_left (by omega), ite_eq_left he]; simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right he]; simp

theorem absorb_congr (P P' : Nat → UInt8) (s : Lanes) (n : Nat) (h : ∀ k < 136 * n, P k = P' k) :
    absorb P s n = absorb P' s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [absorb, absorb, ih (fun k hk => h k (by omega))]
    congr 1
    funext j
    simp only [block]
    split
    · apply le64_congr
      intro t ht; apply h; omega
    · rfl

/-! ## Prologue and epilogue -/

theorem mode_and (mode : Nat) (h : mode < 4) (b : Nat) (hb : b = 1 ∨ b = 2) :
    BitVec.ofNat 32 mode &&& BitVec.ofNat 32 b = if mode / b % 2 = 1 then BitVec.ofNat 32 b else 0#32 := by
  rcases hb with rfl | rfl <;>
  rcases (show mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem loadCode_eq : loadCode = [.localGet MODE, .i32Const 1, .i32And, .if_ ((List.range 25).flatMap loadOne)] := rfl

theorem run_loadCode (fuel : Nat) (c : Config) (mode : Nat) (hmode : mode < 4) (hs : c.stack = [])
    (hM : c.locals MODE = .i32 (BitVec.ofNat 32 mode)) :
    ∃ c', run fuel loadCode c = .ok c' ∧ c'.stack = [] ∧ c'.mem = c.mem ∧
      (∀ i < 25, c'.locals (A i) = if mode % 2 = 1 then .i64 (le64 c.mem (8 * i)) else c.locals (A i)) ∧
      (∀ k, ¬ (2 ≤ k ∧ k < 27) → c'.locals k = c.locals k) := by
  have hv := mode_and mode hmode 1 (by simp)
  simp only [Nat.div_one] at hv
  simp only [MODE] at hM
  let c1 : Config := { c with stack := [] }
  by_cases hodd : mode % 2 = 1
  · obtain ⟨c', h1, hs', hm', hl', hf'⟩ := run_loadN fuel c1 rfl 25 (Nat.le_refl _)
    refine ⟨c', ?_, hs', hm', fun i hi => by rw [ite_eq_left hodd, hl' i hi, ite_eq_left hi], hf'⟩
    rw [loadCode_eq]
    simp only [run_cons, run_nil, runI, step, push, hM, hs, MODE]
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, hv, ite_eq_left hodd]
    simp only [show BitVec.ofNat 32 1 ≠ 0 by decide, ite_false]
    rw [show ({ c with stack := [] } : Config) = c1 from rfl, h1]
    rfl
  · refine ⟨c1, ?_, rfl, rfl, fun i hi => by rw [ite_eq_right hodd], fun _ _ => rfl⟩
    rw [loadCode_eq]
    simp only [run_cons, run_nil, runI, step, push, hM, hs, MODE]
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, hv, ite_eq_right hodd]
    rfl

theorem run_initCode (fuel : Nat) (c : Config) (L : Nat) (hL : L ≤ CHUNK) (hs : c.stack = [])
    (hLEN : c.locals LEN = .i32 (BitVec.ofNat 32 L)) :
    run fuel initCode c =
      .ok ⟨upd (upd c.locals P (.i32 (BitVec.ofNat 32 512))) END (.i32 (BitVec.ofNat 32 (512 + L))),
        c.stack, c.mem⟩ := by
  have hadd : BitVec.ofNat 32 L + 512#32 = BitVec.ofNat 32 (512 + L) := by
    rw [ofNat32_add _ _ (by simp [CHUNK] at hL; omega), Nat.add_comm]
  simp only [LEN] at hLEN
  simp [initCode, run_cons, run_nil, runI, step, push, hs, hLEN, hadd, P, END, LEN]

theorem padCode_eq : padCode = [.localGet MODE, .i32Const 2, .i32And, .i32Eqz, .if_ padBody] := rfl

theorem run_padCode_more (fuel : Nat) (c : Config) (mode : Nat) (hmode : mode < 4) (hmore : mode / 2 % 2 = 1)
    (hs : c.stack = []) (hM : c.locals MODE = .i32 (BitVec.ofNat 32 mode)) :
    run fuel padCode c = .ok c := by
  have hv := mode_and mode hmode 2 (by simp)
  rw [ite_eq_left hmore] at hv
  simp only [MODE] at hM
  rw [padCode_eq]
  simp only [run_cons, run_nil, runI, step, push, hM, hs, MODE]
  rw [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl, hv]
  simp [bool32, show BitVec.ofNat 32 2 ≠ 0 by decide]
  cases c; simp_all

theorem run_padCode_final (fuel : Nat) (c : Config) (mode : Nat) (hmode : mode < 4)
    (hfinal : mode / 2 % 2 = 0) (L : Nat) (hL : L ≤ CHUNK) (hs : c.stack = [])
    (hM : c.locals MODE = .i32 (BitVec.ofNat 32 mode)) (hLEN : c.locals LEN = .i32 (BitVec.ofNat 32 L))
    (hE : c.locals END = .i32 (BitVec.ofNat 32 (512 + L))) :
    ∃ c', run fuel padCode c = .ok c' ∧ c'.stack = [] ∧ c'.mem = padMem c.mem L ∧
      c'.locals END = .i32 (BitVec.ofNat 32 (512 + (L / 136 + 1) * 136)) ∧
      (∀ k, k ≠ END → k ≠ R → c'.locals k = c.locals k) := by
  have hv := mode_and mode hmode 2 (by simp)
  rw [ite_eq_right (by omega)] at hv
  obtain ⟨c', h1, hs', hm', hE', hf'⟩ := run_padBody fuel { c with stack := [] } L hL rfl hLEN hE
  refine ⟨c', ?_, hs', hm', hE', hf'⟩
  simp only [MODE] at hM
  rw [padCode_eq]
  simp only [run_cons, run_nil, runI, step, push, hM, hs, MODE]
  rw [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl, hv]
  simp only [bool32, beq_self_eq_true, ite_true, show (1 : BitVec 32) ≠ 0 by decide, ite_false]
  rw [h1]
  rfl

theorem storeCode_eq : storeCode = (List.range 4).flatMap (storeOne 0) ++
    [.localGet MODE, .i32Const 2, .i32And, .if_ ((List.range 21).flatMap (storeOne 4))] := rfl

theorem run_storeCode (fuel : Nat) (c : Config) (mode : Nat) (hmode : mode < 4) (s : Lanes)
    (hs : c.stack = []) (hM : c.locals MODE = .i32 (BitVec.ofNat 32 mode))
    (hl : ∀ i < 25, c.locals (A i) = .i64 (s i)) :
    ∃ c', run fuel storeCode c = .ok c' ∧
      ∀ k, c'.mem k = if k < (if mode / 2 % 2 = 1 then 200 else 32) then laneByte s k else c.mem k := by
  obtain ⟨c1, h1, hs1, hl1, hm1⟩ := run_storeN fuel 0 c s hs hl 4 (by omega)
  have hv := mode_and mode hmode 2 (by simp)
  have hM1 : c1.locals MODE = .i32 (BitVec.ofNat 32 mode) := by rw [hl1]; exact hM
  simp only [MODE] at hM1
  by_cases hmore : mode / 2 % 2 = 1
  · rw [ite_eq_left hmore] at hv
    obtain ⟨c2, h2, hs2, hl2, hm2⟩ :=
      run_storeN fuel 4 { c1 with stack := [] } s rfl (fun i hi => by rw [hl1]; exact hl i hi) 21 (by omega)
    refine ⟨c2, ?_, fun k => ?_⟩
    · rw [storeCode_eq, run_append_ok h1]
      simp only [run_cons, run_nil, runI, step, push, hM1, hs1, MODE]
      rw [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl, hv]
      simp only [show BitVec.ofNat 32 2 ≠ 0 by decide, ite_false]
      rw [h2]; rfl
    · rw [hm2 k, ite_eq_left hmore]
      show (if 8 * 4 ≤ k ∧ k < 8 * (4 + 21) then laneByte s k else c1.mem k) = _
      rw [hm1 k]
      by_cases h1 : k < 32 <;> by_cases h2 : k < 200 <;> simp [h1, h2] <;> omega
  · rw [ite_eq_right hmore] at hv
    refine ⟨{ c1 with stack := [] }, ?_, fun k => ?_⟩
    · rw [storeCode_eq, run_append_ok h1]
      simp only [run_cons, run_nil, runI, step, push, hM1, hs1, MODE]
      rw [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl, hv]
      rfl
    · rw [hm1 k, ite_eq_right hmore]
      by_cases h32 : k < 32
      · rw [ite_eq_left (by omega), ite_eq_left h32]
      · rw [ite_eq_right (by omega), ite_eq_right h32]

/-! ## The function -/

theorem body_eq : body = loadCode ++ (initCode ++ (padCode ++ (mainCode ++ storeCode))) := by
  simp only [body, List.append_assoc]

/-- The lanes a call starts from: the state in memory with `LOAD`, else zero. -/
def startLanes (m : Mem) (mode : Nat) : Lanes :=
  if mode % 2 = 1 then fun i => le64 m (8 * i) else zero

/-- The locals on entry (§4.5.5: parameters, then zeroed declared locals). -/
def entry (len mode : Nat) (m : Mem) : Config :=
  ⟨fun i => if i = 0 then .i32 (BitVec.ofNat 32 len) else if i = 1 then .i32 (BitVec.ofNat 32 mode)
    else if i < 58 then .i64 0 else .i32 0, [], m⟩

theorem entry_i64 (L mode : Nat) (m : Mem) (j : Nat) (h1 : 2 ≤ j) (h2 : j < 58) :
    (entry L mode m).locals j = .i64 0 := by
  simp only [entry]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem invoke_eq (fuel len mode : Nat) (m : Mem) (c : Config) (h : run fuel body (entry len mode m) = .ok c) :
    invoke fuel body (BitVec.ofNat 32 len) (BitVec.ofNat 32 mode) m = some c.mem := by
  show (match exitBlock (run fuel body (entry len mode m)) with
    | .ok c => some c.mem
    | _ => none) = _
  rw [h]; rfl

/-- Prologue shared by every mode: after loading (or zeroing) the state and
setting `p`, `end`. -/
theorem run_prologue (fuel : Nat) (m : Mem) (L mode : Nat) (hL : L ≤ CHUNK) (hmode : mode < 4) :
    ∃ c, run fuel (loadCode ++ initCode) (entry L mode m) = .ok c ∧ c.stack = [] ∧ c.mem = m ∧
      I64s c ∧ c.locals P = .i32 (BitVec.ofNat 32 512) ∧
      c.locals END = .i32 (BitVec.ofNat 32 (512 + L)) ∧
      c.locals LEN = .i32 (BitVec.ofNat 32 L) ∧ c.locals MODE = .i32 (BitVec.ofNat 32 mode) ∧
      (∀ i < 25, c.locals (A i) = .i64 (startLanes m mode i)) := by
  obtain ⟨c1, h1, hs1, hm1, hl1, hf1⟩ := run_loadCode fuel (entry L mode m) mode hmode rfl rfl
  have hLEN1 : c1.locals LEN = .i32 (BitVec.ofNat 32 L) := hf1 LEN (by simp [LEN])
  have hM1 : c1.locals MODE = .i32 (BitVec.ofNat 32 mode) := hf1 MODE (by simp [MODE])
  have h2 := run_initCode fuel c1 L hL hs1 hLEN1
  refine ⟨⟨upd (upd c1.locals P (.i32 (BitVec.ofNat 32 512))) END (.i32 (BitVec.ofNat 32 (512 + L))),
    c1.stack, c1.mem⟩, by rw [run_append_ok h1, h2], hs1, hm1, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    show ∃ v, upd (upd c1.locals P (.i32 (BitVec.ofNat 32 512))) END (.i32 (BitVec.ofNat 32 (512 + L))) j = _
    rw [upd_ne _ _ _ _ (by simp [END]; omega), upd_ne _ _ _ _ (by simp [P]; omega)]
    by_cases hj : j < 27
    · have := hl1 (j - 2) (by omega)
      simp only [A] at this
      rw [show j = 2 + (j - 2) by omega, this]
      split
      · exact ⟨_, rfl⟩
      · exact ⟨0, entry_i64 L mode m _ (by omega) (by omega)⟩
    · rw [hf1 j (by omega)]; exact ⟨0, entry_i64 L mode m _ hj1 hj2⟩
  · show upd (upd c1.locals P (.i32 (BitVec.ofNat 32 512))) END (.i32 (BitVec.ofNat 32 (512 + L))) P = _
    rw [upd_ne _ _ _ _ (by simp [P, END]), upd_same]
  · show upd (upd c1.locals P (.i32 (BitVec.ofNat 32 512))) END (.i32 (BitVec.ofNat 32 (512 + L))) LEN = _
    rw [upd_ne _ _ _ _ (by simp [LEN, END]), upd_ne _ _ _ _ (by simp [LEN, P]), hLEN1]
  · show upd (upd c1.locals P (.i32 (BitVec.ofNat 32 512))) END (.i32 (BitVec.ofNat 32 (512 + L))) MODE = _
    rw [upd_ne _ _ _ _ (by simp [MODE, END]), upd_ne _ _ _ _ (by simp [MODE, P]), hM1]
  · intro i hi
    show upd (upd c1.locals P (.i32 (BitVec.ofNat 32 512))) END (.i32 (BitVec.ofNat 32 (512 + L))) (A i) = _
    rw [upd_ne _ _ _ _ (by simp [A, END]; omega), upd_ne _ _ _ _ (by simp [A, P]; omega), hl1 i hi,
      startLanes]
    by_cases hodd : mode % 2 = 1
    · simp [hodd, entry]
    · simp only [hodd, ite_false, entry, zero, A]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem HasRC.padMem {m : Mem} (h : HasRC m) (L : Nat) : HasRC (padMem m L) := by
  intro k hk; rw [padMem_low _ _ _ (by simp [RC_PTR]; omega)]; exact h k hk

/-- **Final call** (`MORE` clear): with the message `M` at `INPUT`, `hash(|M|, mode)`
writes the first 32 bytes of the state after absorbing `M` padded, starting
from zero (or, with `LOAD`, from the state in memory). -/
theorem hash_final (m : Mem) (hrc : HasRC m) (M : List UInt8) (hM : M.length ≤ CHUNK)
    (hin : ∀ k (h : k < M.length), m (512 + k) = M[k]) (mode : Nat) (hmode : mode < 2)
    (fuel : Nat) (hf : M.length / 136 + 24 ≤ fuel) :
    ∃ m', invoke fuel body (BitVec.ofNat 32 M.length) (BitVec.ofNat 32 mode) m = some m' ∧
      (∀ k < 32, m' k = laneByte (absorb (padded M) (startLanes m mode) (M.length / 136 + 1)) k) ∧
      (∀ k, 32 ≤ k → k < 512 → m' k = m k) := by
  have hMS : MEM_SIZE = 65536 := rfl
  simp only [CHUNK] at hM
  let L := M.length
  let n := L / 136 + 1
  obtain ⟨c2, h2, hs2, hm2, h642, hP2, hE2, hLEN2, hM2, hl2⟩ :=
    run_prologue fuel m L mode (by simp [CHUNK]; omega) (by omega)
  obtain ⟨c3, h3, hs3, hm3, hE3, hf3⟩ :=
    run_padCode_final fuel c2 mode (by omega) (by omega) L (by simp [CHUNK]; omega) hs2 hM2 hLEN2 hE2
  rw [hm2] at hm3
  have hat : AtBlock (padMem m L) 512 (512 + 136 * n) (startLanes m mode) c3 := by
    refine ⟨hs3, hm3, ?_, ?_, ?_, ?_⟩
    · intro j hj1 hj2; rw [hf3 j (by simp [END]; omega) (by simp [R]; omega)]; exact h642 j hj1 hj2
    · rw [hf3 P (by simp [P, END]) (by simp [P, R])]; exact hP2
    · rw [hE3, show (L / 136 + 1) * 136 = 136 * n by simp only [n]; omega]
    · intro i hi; rw [hf3 (A i) (by simp [A, END]; omega) (by simp [A, R]; omega)]; exact hl2 i hi
  obtain ⟨c4, h4, hc4, hf4⟩ :=
    run_mainCode (padMem m L) (hrc.padMem L) _ n (by simp [MEM_SIZE]; omega) fuel (by omega) c3 hat
  have hM4 : c4.locals MODE = .i32 (BitVec.ofNat 32 mode) := by
    rw [hf4 MODE (by simp [Scratch, MODE, R]), hf3 MODE (by simp [MODE, END]) (by simp [MODE, R])]
    exact hM2
  obtain ⟨c5, h5, hm5⟩ := run_storeCode fuel c4 mode (by omega) _ hc4.stack hM4 hc4.lanes
  refine ⟨c5.mem, invoke_eq _ _ _ _ _ ?_, fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · rw [body_eq, ← List.append_assoc, run_append_ok h2, run_append_ok h3, run_append_ok h4, h5]
  · rw [hm5 k, ite_eq_left (by split <;> omega)]
    simp only [laneByte]
    rw [absorb_congr (fun t => padMem m L (512 + t)) (padded M) _ n
      (fun t ht => padMem_padded m M hin t (by simp only [n, L] at ht; omega))]
  · rw [hm5 k, ite_eq_right (by split <;> omega), hc4.mem, padMem_low _ _ _ hk2]

/-- **Absorbing call** (`MORE` set): with `136 n` input bytes at `INPUT`,
`hash(136 n, mode)` writes the 25-lane state after absorbing them. -/
theorem hash_more (m : Mem) (hrc : HasRC m) (n : Nat) (hn : 136 * n ≤ CHUNK) (mode : Nat)
    (hmode : 2 ≤ mode ∧ mode < 4) (fuel : Nat) (hf : n + 23 ≤ fuel) :
    ∃ m', invoke fuel body (BitVec.ofNat 32 (136 * n)) (BitVec.ofNat 32 mode) m = some m' ∧
      (∀ k < 200, m' k = laneByte (absorb (fun t => m (512 + t)) (startLanes m mode) n) k) ∧
      (∀ k, 200 ≤ k → m' k = m k) := by
  have hMS : MEM_SIZE = 65536 := rfl
  simp only [CHUNK] at hn
  obtain ⟨c2, h2, hs2, hm2, h642, hP2, hE2, hLEN2, hM2, hl2⟩ :=
    run_prologue fuel m (136 * n) mode (by simp [CHUNK]; omega) (by omega)
  have h3 := run_padCode_more fuel c2 mode (by omega) (by omega) hs2 hM2
  have hat : AtBlock m 512 (512 + 136 * n) (startLanes m mode) c2 := ⟨hs2, hm2, h642, hP2, hE2, hl2⟩
  obtain ⟨c4, h4, hc4, hf4⟩ := run_mainCode m hrc _ n (by simp [MEM_SIZE]; omega) fuel hf c2 hat
  have hM4 : c4.locals MODE = .i32 (BitVec.ofNat 32 mode) := by
    rw [hf4 MODE (by simp [Scratch, MODE, R])]; exact hM2
  obtain ⟨c5, h5, hm5⟩ := run_storeCode fuel c4 mode (by omega) _ hc4.stack hM4 hc4.lanes
  refine ⟨c5.mem, invoke_eq _ _ _ _ _ ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [body_eq, ← List.append_assoc, run_append_ok h2, run_append_ok h3, run_append_ok h4, h5]
  · rw [hm5 k, ite_eq_left (by rw [ite_eq_left (by omega)]; exact hk)]
  · rw [hm5 k, ite_eq_right (by rw [ite_eq_left (by omega)]; omega), hc4.mem]

theorem digest_eq_laneByte (s : Lanes) : digest s = (List.range 32).map (laneByte s) := rfl

/-- **Keccak-256.** With `M` written at `INPUT` (and the module's data segment
in place), `hash(|M|, 0)` leaves `keccak256(M)` in bytes 0–31 of memory. -/
theorem keccak256_correct (m : Mem) (hrc : HasRC m) (M : List UInt8) (hM : M.length ≤ CHUNK)
    (hin : ∀ k (h : k < M.length), m (512 + k) = M[k]) (fuel : Nat) (hf : M.length / 136 + 24 ≤ fuel) :
    ∃ m', invoke fuel body (BitVec.ofNat 32 M.length) 0 m = some m' ∧
      (List.range 32).map m' = Spec.keccak256 M := by
  obtain ⟨m', h, hd, -⟩ := hash_final m hrc M hM hin 0 (by decide) fuel hf
  refine ⟨m', h, ?_⟩
  rw [keccak256_eq, digest_eq_laneByte]
  apply List.map_congr_left
  intro k hk
  rw [hd k (List.mem_range.mp hk)]
  rfl

/-! ## Chunking -/

theorem le64_laneByte (m : Mem) (s : Lanes) (h : ∀ k < 200, m k = laneByte s k) (i : Nat) (hi : i < 25) :
    le64 m (8 * i) = s i := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_le64 _ _ _ hz, h _ (by omega), laneByte]
  show (BitVec.extractLsb' _ 8 _).getLsbD _ = _
  rw [BitVec.getLsbD_extractLsb']
  simp only [show z % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 2 <;> omega

theorem roundL_congr (a b : Lanes) (h : ∀ j < 25, a j = b j) (ir : Nat) :
    ∀ i < 25, roundL a ir i = roundL b ir i := by
  intro i hi
  simp only [roundL, iotaL]
  rw [Symbolic.roundG_congr bv a b h 0 (by decide), Symbolic.roundG_congr bv a b h i hi]

theorem keccakF_congr (a b : Lanes) (h : ∀ j < 25, a j = b j) : ∀ i < 25, keccakF a i = keccakF b i := by
  unfold keccakF
  generalize List.range 24 = l
  induction l generalizing a b with
  | nil => exact h
  | cons ir l ih => exact ih _ _ (roundL_congr a b h ir)

theorem absorb_congr_state (P : Nat → UInt8) (s s' : Lanes) (h : ∀ j < 25, s j = s' j) (n : Nat) :
    ∀ i < 25, absorb P s n i = absorb P s' n i := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i hi
    show absorbBlock (absorb P s n) (block P n) i = absorbBlock (absorb P s' n) (block P n) i
    unfold absorbBlock
    exact keccakF_congr _ _ (fun j hj => by
      show absorb P s n j ^^^ _ = absorb P s' n j ^^^ _
      rw [ih j hj]) i hi

theorem padded_append (M1 M2 : List UInt8) (n1 : Nat) (h1 : M1.length = 136 * n1) (k : Nat) :
    padded (M1 ++ M2) (136 * n1 + k) = padded M2 k := by
  simp only [padded, List.length_append, h1]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    List.getD_eq_getElem?_getD]
  rw [show 136 * n1 + k - M1.length = k by omega]
  split <;> split <;> split <;> split <;> first | rfl | omega

/-- Absorbing `M1 ++ M2` (with `M1` whole blocks) is absorbing `M1`, then `M2`. -/
theorem absorb_padded_append (M1 M2 : List UInt8) (n1 : Nat) (h1 : M1.length = 136 * n1) (s : Lanes) :
    absorb (padded (M1 ++ M2)) s ((M1 ++ M2).length / 136 + 1) =
      absorb (padded M2) (absorb (fun k => M1.getD k 0) s n1) (M2.length / 136 + 1) := by
  rw [show (M1 ++ M2).length / 136 + 1 = n1 + (M2.length / 136 + 1) by simp [h1]; omega, absorb_add]
  congr 1
  · funext k; exact padded_append M1 M2 n1 h1 k
  · apply absorb_congr
    intro k hk
    simp only [padded, List.length_append, h1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-- `mem.set(bytes, INPUT)`. -/
def writeInput (m : Mem) (bytes : List UInt8) : Mem :=
  fun k => if 512 ≤ k ∧ k < 512 + bytes.length then bytes.getD (k - 512) 0 else m k

/-- `keccak256()` in `src/core.ts`, transliterated: whole chunks with `MORE`
(continuing with `LOAD`), then the rest. -/
def drive (fuel : Nat) (m : Mem) (M : List UInt8) (load : Nat) : Option Mem :=
  if M.length ≤ CHUNK then
    invoke fuel body (BitVec.ofNat 32 M.length) (BitVec.ofNat 32 load) (writeInput m M)
  else
    match invoke fuel body (BitVec.ofNat 32 CHUNK) (BitVec.ofNat 32 (load + 2)) (writeInput m (M.take CHUNK)) with
    | some m' => drive fuel m' (M.drop CHUNK) 1
    | none => none
termination_by M.length
decreasing_by simp only [List.length_drop, CHUNK] at *; omega

theorem HasRC.writeInput {m : Mem} (h : HasRC m) (bytes : List UInt8) : HasRC (writeInput m bytes) := by
  intro k hk; simp only [Correct.writeInput]; rw [ite_eq_right (by simp only [RC_PTR]; omega)]; exact h k hk

theorem drive_spec (fuel : Nat) (hf : CHUNK / 136 + 24 ≤ fuel) :
    ∀ (M : List UInt8) (m : Mem) (load : Nat) (s : Lanes), load < 2 → HasRC m →
      (∀ i < 25, startLanes m load i = s i) →
      ∃ m', drive fuel m M load = some m' ∧
        ∀ k < 32, m' k = laneByte (absorb (padded M) s (M.length / 136 + 1)) k := by
  intro M
  induction M using (measure List.length).wf.induction with
  | h M ih =>
  intro m load s hload hrc hs
  have hC : CHUNK = 136 * 477 := rfl
  by_cases hM : M.length ≤ CHUNK
  · obtain ⟨m', h1, h2, -⟩ := hash_final (writeInput m M) (hrc.writeInput M) M hM
      (fun k hk => by simp only [Correct.writeInput]; rw [ite_eq_left (by omega)]; simp [List.getD_eq_getElem?_getD, hk])
      load hload fuel (by simp [CHUNK] at hM hf ⊢; omega)
    refine ⟨m', by rw [drive, ite_eq_left hM]; exact h1, fun k hk => ?_⟩
    rw [h2 k hk, laneByte, laneByte,
      absorb_congr_state _ _ s ?_ _ (k / 8) (by omega)]
    intro j hj
    rw [← hs j hj]
    simp only [startLanes]
    split
    · apply le64_congr; intro t ht; simp only [Correct.writeInput]; rw [ite_eq_right (by omega)]
    · rfl
  · let M1 := M.take CHUNK
    let M2 := M.drop CHUNK
    have hM1 : M1.length = 136 * 477 := by simp only [M1, List.length_take]; omega
    let w := writeInput m M1
    obtain ⟨m1, h1, h2, h3⟩ := hash_more w (hrc.writeInput M1) 477 (by simp [CHUNK]) (load + 2) (by omega)
      fuel (by simp [CHUNK] at hf; omega)
    rw [show 136 * 477 = CHUNK from rfl] at h1
    let s1 := absorb (fun k => M1.getD k 0) s 477
    have hrc1 : HasRC m1 := by
      intro k hk; rw [h3 _ (by simp only [RC_PTR]; omega)]; exact (hrc.writeInput M1) k hk
    have hs1 : ∀ i < 25, startLanes m1 1 i = s1 i := by
      intro i hi
      simp only [startLanes, show 1 % 2 = 1 from rfl, ite_true]
      rw [le64_laneByte m1 _ h2 i hi]
      rw [absorb_congr (fun t => w (512 + t)) (fun k => M1.getD k 0) _ 477 (fun t ht => by
        simp only [w, Correct.writeInput]; rw [ite_eq_left (by omega)]; simp)]
      apply absorb_congr_state _ _ _ _ _ i hi
      intro j hj
      rw [← hs j hj]
      simp only [startLanes, show (load + 2) % 2 = load % 2 by omega]
      split
      · apply le64_congr; intro t ht; simp only [w, Correct.writeInput]; rw [ite_eq_right (by omega)]
      · rfl
    obtain ⟨m2, h4, h5⟩ := ih M2 (by
        show M2.length < M.length
        simp only [M2, List.length_drop]; simp only [CHUNK] at hM; omega)
      m1 1 s1 (by decide) hrc1 hs1
    refine ⟨m2, ?_, fun k hk => ?_⟩
    · rw [drive, ite_eq_right hM, h1]; exact h4
    · rw [h5 k hk, ← List.take_append_drop CHUNK M, absorb_padded_append M1 M2 477 hM1 s]

/-- Memory right after instantiation: zero, plus the data segment. -/
def initMem : Mem := fun k => if RC_PTR ≤ k ∧ k < RC_PTR + 192 then (rcData.getD (k - RC_PTR) 0).toUInt8 else 0

theorem initMem_hasRC : HasRC initMem := by
  intro k hk
  simp only [initMem]
  rw [ite_eq_left (by simp only [RC_PTR]; omega), show RC_PTR + k - RC_PTR = k by omega]
  have : ∀ k : Fin 192, (rcData.getD k.val 0).toUInt8.toNat = rcData.getD k.val 0 := by decide +kernel
  exact this ⟨k, hk⟩

/-- **The package's `keccak256`**: for every input, the module driven as in
`src/core.ts` (any number of calls, from a fresh or previously used instance)
leaves `keccak256(M)` in memory bytes 0–31. -/
theorem drive_correct (M : List UInt8) (m : Mem) (hrc : HasRC m) (fuel : Nat) (hf : CHUNK / 136 + 24 ≤ fuel) :
    ∃ m', drive fuel m M 0 = some m' ∧ (List.range 32).map m' = Spec.keccak256 M := by
  obtain ⟨m', h1, h2⟩ := drive_spec fuel hf M m 0 zero (by decide) hrc (fun i _ => rfl)
  refine ⟨m', h1, ?_⟩
  rw [keccak256_eq, digest_eq_laneByte]
  apply List.map_congr_left
  intro k hk
  exact h2 k (List.mem_range.mp hk)

end Keccak256.Correct
