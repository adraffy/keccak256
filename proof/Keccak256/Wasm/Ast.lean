/-!
# The WebAssembly subset used by `keccak256.wasm`

Instructions are structured (as in the WebAssembly spec's abstract syntax),
and only those the module uses exist. Every block type is empty (`[] → []`).
-/

namespace Keccak256.Wasm

inductive Instr where
  | block (body : List Instr)
  | loop (body : List Instr)
  | if_ (body : List Instr) -- no `else`
  | br (l : Nat)
  | br_if (l : Nat)
  | localGet (i : Nat)
  | localSet (i : Nat)
  | localTee (i : Nat)
  | i32Const (v : BitVec 32)
  | i64Const (v : BitVec 64)
  | i64Load (off : Nat)
  | i32Load8u (off : Nat)
  | i64Store (off : Nat)
  | i32Store8 (off : Nat)
  | i32Eqz
  | i32Ne
  | i32GeU
  | i32Add
  | i32Sub
  | i32RemU
  | i32And
  | i32Or
  | i64And
  | i64Xor
  | i64Rotl
  | memoryFill
  deriving Inhabited

/-! ## Binary encoding (WebAssembly spec §5) -/

/-- Unsigned LEB128 (§5.2.2). `fuel` bounds the digits: 10 covers `n < 2^70`. -/
def ulebAux : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => if n < 128 then [n] else (n % 128 + 128) :: ulebAux fuel (n / 128)

def uleb (n : Nat) : List Nat := ulebAux 10 n

/-- Signed LEB128 (§5.2.2). -/
def slebAux : Nat → Int → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    let b := (n % 128).toNat
    let n' := n / 128
    if (n' = 0 ∧ b < 64) ∨ (n' = -1 ∧ 64 ≤ b) then [b] else (b + 128) :: slebAux fuel n'

def sleb (n : Int) : List Nat := slebAux 10 n

/-- `memarg` (§5.4.6): alignment exponent, then offset. -/
def memarg (align off : Nat) : List Nat := align :: uleb off

mutual
/-- §5.4: instruction encoding. -/
def Instr.encode : Instr → List Nat
  | .block b => [0x02, 0x40] ++ encodeSeq b ++ [0x0b]
  | .loop b => [0x03, 0x40] ++ encodeSeq b ++ [0x0b]
  | .if_ b => [0x04, 0x40] ++ encodeSeq b ++ [0x0b]
  | .br l => 0x0c :: uleb l
  | .br_if l => 0x0d :: uleb l
  | .localGet i => 0x20 :: uleb i
  | .localSet i => 0x21 :: uleb i
  | .localTee i => 0x22 :: uleb i
  | .i64Load off => 0x29 :: memarg 3 off
  | .i32Load8u off => 0x2d :: memarg 0 off
  | .i64Store off => 0x37 :: memarg 3 off
  | .i32Store8 off => 0x3a :: memarg 0 off
  | .i32Const v => 0x41 :: sleb v.toInt
  | .i64Const v => 0x42 :: sleb v.toInt
  | .i32Eqz => [0x45]
  | .i32Ne => [0x47]
  | .i32GeU => [0x4f]
  | .i32Add => [0x6a]
  | .i32Sub => [0x6b]
  | .i32RemU => [0x70]
  | .i32And => [0x71]
  | .i32Or => [0x72]
  | .i64And => [0x83]
  | .i64Xor => [0x85]
  | .i64Rotl => [0x89]
  | .memoryFill => [0xfc, 0x0b, 0x00]

def encodeSeq : List Instr → List Nat
  | [] => []
  | i :: is => i.encode ++ encodeSeq is
end

/-- §5.1.3 vectors. -/
def vec (items : List (List Nat)) : List Nat := uleb items.length ++ items.flatten

/-- §5.5.2 sections. -/
def sect (id : Nat) (body : List Nat) : List Nat := id :: uleb body.length ++ body

def name (s : String) : List Nat := vec (s.toUTF8.toList.map fun b => [b.toNat])

/-- The module: one function `hash : [i32, i32] → []` (export `"hash"`) with
the given local declarations and body, one memory of `pages` pages (export
`"memory"`), and one active data segment at `dataAt` (§5.5). -/
def encodeModule (locals : List (Nat × Nat)) (body : List Instr) (pages dataAt : Nat)
    (data : List Nat) : List Nat :=
  let code := vec (locals.map fun (n, t) => uleb n ++ [t]) ++ encodeSeq body ++ [0x0b]
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ++
  sect 1 (vec [[0x60] ++ vec [[0x7f], [0x7f]] ++ vec []]) ++ -- type: (i32, i32) → ()
  sect 3 (vec [uleb 0]) ++ -- function 0 has type 0
  sect 5 (vec [0x00 :: uleb pages]) ++ -- memory: min pages, no max
  sect 7 (vec [name "memory" ++ [0x02, 0], name "hash" ++ [0x00, 0]]) ++
  sect 10 (vec [uleb code.length ++ code]) ++
  sect 11 (vec [[0x00] ++ (Instr.i32Const (BitVec.ofNat 32 dataAt)).encode ++ [0x0b] ++
    vec (data.map fun b => [b])])

end Keccak256.Wasm
