import Keccak256
open Keccak256 Keccak256.Wasm

/-! Executable cross-checks (not part of the proof): the FIPS 202 spec and the
wasm interpreter running the shipped module, on test vectors. -/

def hex (v : List UInt8) : String :=
  String.join (v.map fun b => let s := Nat.toDigits 16 b.toNat; String.ofList (if s.length < 2 then '0' :: s else s))

def vectors : List (String × String) := [
  ("", "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
  ("abc", "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"),
  ("The quick brown fox jumps over the lazy dog", "4d741b6f1eb29cb2a9b9911c82f56fa8d73b04959d3d9d222895df6c0b28aa15"),
  ("transfer(address,uint256)", "a9059cbb2ab09eb219583f4a59a5d0623ade346d962bcd4e46b11da047c9049b")
]

/-- Memory after instantiation (the data segment) with `M` written at 512. -/
def initMem (M : List UInt8) : Mem :=
  let rc := Program.rcData.toArray
  let m := M.toArray
  fun k => if 200 ≤ k ∧ k < 392 then (rc.getD (k - 200) 0).toUInt8
    else if 512 ≤ k ∧ k < 512 + m.size then m.getD (k - 512) 0 else 0

def wasmHash (M : List UInt8) : Option (List UInt8) :=
  (invoke 1000 Program.body (BitVec.ofNat 32 M.length) 0 (initMem M)).map fun m =>
    (List.range 32).map m

def main : IO UInt32 := do
  let mut bad := 0
  let msgs := vectors ++ ((List.range 6).map fun i => (String.ofList (List.replicate (67 * i + 130) 'x'), ""))
  for (msg, expect) in msgs do
    let M := msg.toUTF8.toList
    let spec := hex (Spec.keccak256 M)
    let wasm := (wasmHash M).map hex
    let ok := (expect == "" || spec == expect) && wasm == some spec
    IO.println s!"{if ok then "ok " else "BAD"} len {M.length}: spec {spec} wasm {wasm.getD "trap"}"
    unless ok do bad := bad + 1
  return bad
