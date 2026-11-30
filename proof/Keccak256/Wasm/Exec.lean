import Keccak256.Sponge
import Keccak256.Wasm.Ast

/-!
# Semantics of the WebAssembly subset

A big-step interpreter following the WebAssembly spec (§4.4) for the
instructions in `Ast`. `fuel` bounds loop iterations (each re-entry of a
`loop` costs one), so `timeout` is the only result that isn't a real one.

Simplification (sound for validated code with empty block types): one operand
stack, not truncated on branches. Validation guarantees it's empty at every
`block`/`loop`/`if` boundary of this module, which the proofs also show.
-/

namespace Keccak256.Wasm

inductive Val where
  | i32 (v : BitVec 32)
  | i64 (v : BitVec 64)
  deriving Inhabited

/-- Linear memory: one page (the module declares 1 page and never grows). -/
abbrev Mem := Nat → UInt8
def MEM_SIZE := 65536

structure Config where
  locals : Nat → Val
  stack : List Val
  mem : Mem

inductive Outcome where
  | ok (c : Config)
  | br (l : Nat) (c : Config)
  | trap
  | timeout

def upd {α} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

/-- Little-endian store of the 8 bytes of `v` at `ea`. -/
def store64 (m : Mem) (ea : Nat) (v : BitVec 64) : Mem :=
  fun k => if ea ≤ k ∧ k < ea + 8 then UInt8.ofBitVec (v.extractLsb' (8 * (k - ea)) 8) else m k

def fill (m : Mem) (d n : Nat) (b : UInt8) : Mem :=
  fun k => if d ≤ k ∧ k < d + n then b else m k

/-- Effective address (§4.4.7): `base + offset`, trapping unless `[ea, ea + n)`
is inside memory. -/
def addr (base : BitVec 32) (off n : Nat) : Option Nat :=
  let ea := base.toNat + off
  if ea + n ≤ MEM_SIZE then some ea else none

def push (c : Config) (v : Val) : Config := { c with stack := v :: c.stack }

def bool32 (b : Bool) : Val := .i32 (if b then 1 else 0)

/-- Instructions without control flow. `none` is a trap (or ill-typed code). -/
def step : Instr → Config → Option Config
  | .localGet i, c => some (push c (c.locals i))
  | .localSet i, c => match c.stack with
    | v :: st => some { c with locals := upd c.locals i v, stack := st }
    | _ => none
  | .localTee i, c => match c.stack with
    | v :: st => some { c with locals := upd c.locals i v, stack := v :: st }
    | _ => none
  | .i32Const v, c => some (push c (.i32 v))
  | .i64Const v, c => some (push c (.i64 v))
  | .i64Load off, c => match c.stack with
    | .i32 a :: st => (addr a off 8).map fun ea => { c with stack := .i64 (le64 c.mem ea) :: st }
    | _ => none
  | .i32Load8u off, c => match c.stack with
    | .i32 a :: st => (addr a off 1).map fun ea =>
        { c with stack := .i32 ((c.mem ea).toBitVec.setWidth 32) :: st }
    | _ => none
  | .i64Store off, c => match c.stack with
    | .i64 v :: .i32 a :: st => (addr a off 8).map fun ea =>
        { c with stack := st, mem := store64 c.mem ea v }
    | _ => none
  | .i32Store8 off, c => match c.stack with
    | .i32 v :: .i32 a :: st => (addr a off 1).map fun ea =>
        { c with stack := st, mem := upd c.mem ea (UInt8.ofBitVec (v.setWidth 8)) }
    | _ => none
  | .memoryFill, c => match c.stack with
    | .i32 n :: .i32 v :: .i32 d :: st =>
        if d.toNat + n.toNat ≤ MEM_SIZE then
          some { c with stack := st, mem := fill c.mem d.toNat n.toNat (UInt8.ofBitVec (v.setWidth 8)) }
        else none
    | _ => none
  | .i32Eqz, c => match c.stack with
    | .i32 a :: st => some { c with stack := bool32 (a == 0) :: st }
    | _ => none
  | .i32Ne, c => match c.stack with
    | .i32 b :: .i32 a :: st => some { c with stack := bool32 (a != b) :: st }
    | _ => none
  | .i32GeU, c => match c.stack with
    | .i32 b :: .i32 a :: st => some { c with stack := bool32 (decide (b ≤ a)) :: st }
    | _ => none
  | .i32Add, c => match c.stack with
    | .i32 b :: .i32 a :: st => some { c with stack := .i32 (a + b) :: st }
    | _ => none
  | .i32Sub, c => match c.stack with
    | .i32 b :: .i32 a :: st => some { c with stack := .i32 (a - b) :: st }
    | _ => none
  | .i32RemU, c => match c.stack with
    | .i32 b :: .i32 a :: st => if b = 0 then none else some { c with stack := .i32 (a % b) :: st }
    | _ => none
  | .i32And, c => match c.stack with
    | .i32 b :: .i32 a :: st => some { c with stack := .i32 (a &&& b) :: st }
    | _ => none
  | .i32Or, c => match c.stack with
    | .i32 b :: .i32 a :: st => some { c with stack := .i32 (a ||| b) :: st }
    | _ => none
  | .i64And, c => match c.stack with
    | .i64 b :: .i64 a :: st => some { c with stack := .i64 (a &&& b) :: st }
    | _ => none
  | .i64Xor, c => match c.stack with
    | .i64 b :: .i64 a :: st => some { c with stack := .i64 (a ^^^ b) :: st }
    | _ => none
  | .i64Rotl, c => match c.stack with
    | .i64 b :: .i64 a :: st => some { c with stack := .i64 (a.rotateLeft b.toNat) :: st }
    | _ => none
  | _, _ => none

/-- Leaving a `block`/`if`: a branch to it continues after it. -/
def exitBlock : Outcome → Outcome
  | .br 0 c => .ok c
  | .br (l + 1) c => .br l c
  | r => r

mutual
def run (fuel : Nat) : List Instr → Config → Outcome
  | [], c => .ok c
  | i :: is, c => match runI fuel i c with
    | .ok c' => run fuel is c'
    | r => r
termination_by is => (fuel, sizeOf is)

def runI (fuel : Nat) : Instr → Config → Outcome
  | .block b, c => exitBlock (run fuel b c)
  | .loop b, c => match run fuel b c with
    | .br 0 c' => match fuel with
      | 0 => .timeout
      | f + 1 => runI f (.loop b) c'
    | .br (l + 1) c' => .br l c'
    | r => r
  | .if_ b, c => match c.stack with
    | .i32 v :: st => if v = 0 then .ok { c with stack := st } else exitBlock (run fuel b { c with stack := st })
    | _ => .trap
  | .br l, c => .br l c
  | .br_if l, c => match c.stack with
    | .i32 v :: st => if v = 0 then .ok { c with stack := st } else .br l { c with stack := st }
    | _ => .trap
  | i, c => match step i c with
    | some c' => .ok c'
    | none => .trap
termination_by i => (fuel, sizeOf i)
end

/-- Invoke a function `[i32, i32] → []` whose declared locals are 56 × i64 then
3 × i32 (all zero-initialized, §4.5.5): the final memory, if it returns. -/
def invoke (fuel : Nat) (body : List Instr) (len mode : BitVec 32) (mem : Mem) : Option Mem :=
  let locals : Nat → Val := fun i =>
    if i = 0 then .i32 len else if i = 1 then .i32 mode else if i < 58 then .i64 0 else .i32 0
  match exitBlock (run fuel body ⟨locals, [], mem⟩) with
  | .ok c => some c.mem
  | _ => none

end Keccak256.Wasm
