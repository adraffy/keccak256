import Keccak256.Lanes
import Keccak256.Wasm.Ast
import Keccak256.Wasm.Bytes

/-!
# The program

The `hash` function of `wasm/keccak256.wasm` as an instruction tree, written to
mirror `scripts/gen.ts`. `encode_eq` checks that encoding this module gives
exactly the bytes of the shipped file (`Wasm/Bytes.lean`, generated alongside
it), so everything proved about `body` is about that file.
-/

namespace Keccak256.Program
open Wasm Instr

/-! ## Memory layout and locals -/

def INPUT := 512
def RC_PTR := 200
def RATE := 136
def CHUNK := 64872 -- (65536 - 512) / 136 - 1 blocks

-- locals: params, then 56 × i64, then 3 × i32
def LEN := 0
def MODE := 1
def A (i : Nat) := 2 + i -- state lanes
def B (i : Nat) := 27 + i -- ρπ output
def C (x : Nat) := 52 + x -- θ column parities
def D := 57 -- θ effect (reused per column)
def P := 58 -- input pointer
def END := 59 -- input end
def R := 60 -- round counter (byte offset into the round constants)

def locals : List (Nat × Nat) := [(56, 0x7e), (3, 0x7f)]

/-- π destination of source lane `i`. -/
def PI_DST (i : Nat) : Nat :=
  [0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8, 18, 3, 13, 14, 24, 9, 19, 4].getD i 0

/-! ## Code -/

def thetaCode : List Instr :=
  (List.range 5).flatMap fun x =>
    [localGet (A x)] ++ ((List.range 4).flatMap fun y => [localGet (A (x + 5 * (y + 1))), i64Xor]) ++
      [localSet (C x)]

def rhoPiCode : List Instr :=
  (List.range 5).flatMap fun x =>
    [localGet (C ((x + 4) % 5)), localGet (C ((x + 1) % 5)), i64Const 1, i64Rotl, i64Xor, localSet D] ++
    (List.range 5).flatMap fun y =>
      let i := x + 5 * y
      [localGet (A i), localGet D, i64Xor] ++
        (if ROT i = 0 then [] else [i64Const (BitVec.ofNat 64 (ROT i)), i64Rotl]) ++
        [localSet (B (PI_DST i))]

def chiCode : List Instr :=
  (List.range 25).flatMap fun i =>
    let x := i % 5
    let y5 := i - x
    [localGet (B i), localGet (B ((x + 1) % 5 + y5)), i64Const (BitVec.allOnes 64), i64Xor,
      localGet (B ((x + 2) % 5 + y5)), i64And, i64Xor, localSet (A i)]

/-- θ, ρ, π, χ on the lane locals. -/
def roundCode : List Instr := thetaCode ++ rhoPiCode ++ chiCode

def iotaCode : List Instr :=
  [localGet (A 0), localGet R, i64Load RC_PTR, i64Xor, localSet (A 0)]

def counterCode : List Instr :=
  [localGet R, i32Const 8, i32Add, localTee R, i32Const 192, i32Ne, br_if 0]

def absorbCode : List Instr :=
  (List.range 17).flatMap fun i => [localGet (A i), localGet P, i64Load (8 * i), i64Xor, localSet (A i)]

def loadCode : List Instr :=
  [localGet MODE, i32Const 1, i32And,
    if_ ((List.range 25).flatMap fun i => [i32Const 0, i64Load (8 * i), localSet (A i)])]

def initCode : List Instr :=
  [i32Const 512, localSet P, localGet LEN, i32Const 512, i32Add, localSet END]

def padBody : List Instr :=
  [localGet END, localGet LEN, i32Const 136, i32RemU, i32Sub, i32Const 136, i32Add, localSet R,
   localGet END, i32Const 0, localGet R, localGet END, i32Sub, memoryFill,
   localGet END, i32Const 1, i32Store8 0,
   localGet R, i32Const 1, i32Sub, localTee END, localGet END, i32Load8u 0, i32Const 0x80, i32Or,
   i32Store8 0,
   localGet R, localSet END]

def padCode : List Instr :=
  [localGet MODE, i32Const 2, i32And, i32Eqz, if_ padBody]

def roundLoop : List Instr := roundCode ++ iotaCode ++ counterCode

def blockLoop : List Instr :=
  [localGet P, localGet END, i32GeU, br_if 1] ++ absorbCode ++
    [i32Const 0, localSet R, loop roundLoop] ++
    [localGet P, i32Const 136, i32Add, localSet P, br 0]

def mainCode : List Instr := [block [loop blockLoop]]

def storeCode : List Instr :=
  ((List.range 4).flatMap fun i => [i32Const 0, localGet (A i), i64Store (8 * i)]) ++
  [localGet MODE, i32Const 2, i32And,
    if_ ((List.range 21).flatMap fun i => [i32Const 0, localGet (A (i + 4)), i64Store (8 * (i + 4))])]

def body : List Instr := loadCode ++ initCode ++ padCode ++ mainCode ++ storeCode

/-- The round constants, little-endian, as placed at `RC_PTR`. -/
def rcData : List Nat :=
  (List.range 24).flatMap fun ir => (List.range 8).map fun k => ((RCL ir).toNat >>> (8 * k)) % 256

/-- The shipped file is this module. -/
theorem encode_eq : encodeModule locals body 1 RC_PTR rcData = wasmBytes := by
  decide +kernel

end Keccak256.Program
