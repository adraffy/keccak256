# @adraffy/keccak256

Keccak-256 (Ethereum's `keccak256`) as a 1.6 KB WebAssembly module, **formally verified in Lean 4** against FIPS 202.

- **One function**: `keccak256(Uint8Array): Uint8Array` (32 bytes)
- **WebAssembly only**: the whole sponge (absorb, padding, permutation, squeeze) runs in WASM; JS just copies bytes in and out
- **0 dependencies**, ESM + CJS, typed
- **Fast**: the fastest JS-callable Keccak-256 we measured for small inputs (the Ethereum case), and level with the best at large ones
- **Verified**: a Lean proof that the shipped `.wasm` bytes compute Keccak-256 for every input

```ts
import { keccak256 } from "@adraffy/keccak256";

keccak256(new TextEncoder().encode("abc")); // Uint8Array(32) 4e03657a…
```

## Runtimes

| Runtime | Entry (`exports` condition) | How the module is loaded |
| --- | --- | --- |
| Node, Bun, Deno, browsers | `import` / `require` → `dist/index.js` / `index.cjs` | embedded (base64), compiled synchronously on first call |
| Cloudflare Workers | `workerd` → `dist/workerd.js` | `import wasm from "./keccak256.wasm"` (bundled as a `WebAssembly.Module`) |
| Vercel Edge | `edge-light` → `dist/edge.js` | `import wasm from "./keccak256.wasm?module"` |

Edge runtimes forbid compiling WASM from bytes at runtime, so their entries import the `.wasm` file instead. The raw module is also exported as `@adraffy/keccak256/wasm`.

## Size

| File | Minified | Min + gzip |
| --- | ---: | ---: |
| `keccak256.wasm` | 1,649 B | 990 B |
| `index.js` (WASM embedded) | 2,773 B | 1,590 B |
| `workerd.js` / `edge.js` (+ `.wasm`) | 481 B | 330 B |

`npm run build` prints these.

## Speed

`npm run bench` · Node 26 · Apple A18 Pro

|  | 32 B | 1 KB | 1 MB |
| --- | ---: | ---: | ---: |
| **@adraffy/keccak256** | **337 ns** | **480 MB/s** | 514 MB/s |
| [@adraffy/keccak](https://github.com/adraffy/keccak.js) v2 (WASM) | 403 ns | 450 MB/s | 533 MB/s |
| [hash-wasm](https://github.com/Daninet/hash-wasm) | 614 ns | 335 MB/s | 430 MB/s |
| [@noble/hashes](https://github.com/paulmillr/noble-hashes) | 3,816 ns | 37 MB/s | 39 MB/s |

At 1 MB both `@adraffy` modules run the same permutation and land within noise of each other. Under Bun 1.4 this package leads at every size (32 B: 390 ns, 1 MB: 415 MB/s).

### How

- The module is hand-assembled by [`scripts/gen.ts`](./scripts/gen.ts), which includes its own WASM encoder (no `wabt`, no Rust). Readable disassembly: [`wasm/keccak256.wat`](./wasm/keccak256.wat).
- One export, `hash(len, mode)`. The state stays in 25 `i64` locals for the whole call: it's never in memory unless a large input spans several calls.
- Padding happens in place in WASM (`memory.fill` plus two byte stores), so the final block goes through the same loop as every other block.
- One round per loop iteration. Unrolling 2–24 rounds gained ≤ 3% while adding 0.7–16 KB, and the χ `NOT` already compiles to `bic` on arm64.
- The JS copies inputs under 16 bytes with a loop (cheaper than `TypedArray.set`) and returns `new Uint8Array(view)` (the cheapest 32-byte copy on V8).
- Inputs over 64,872 bytes go through in 477-block chunks: `MORE` saves the state to memory and `LOAD` resumes it.

## Verification

[`proof/`](./proof) is a Lean 4 project with no Mathlib and no dependencies. Running `npm run prove` builds it in about 15 s. The proofs use no `sorry` and no `native_decide`: they depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The top-level theorem, [`Correct.drive_correct`](./proof/Keccak256/Correct.lean), covers this package's `keccak256` (the chunk loop in [`src/core.ts`](./src/core.ts), driving the module) on any input `M`, starting from any instance state that still holds the module's data segment:

```lean
theorem drive_correct (M : List UInt8) (m : Mem) (hrc : HasRC m) (fuel : Nat)
    (hf : CHUNK / 136 + 24 ≤ fuel) :
    ∃ m', drive fuel m M 0 = some m' ∧ (List.range 32).map m' = Spec.keccak256 M
```

So the module always returns, never traps, and leaves `Spec.keccak256 M` in memory bytes 0–31.

### The chain

| File | Contents |
| --- | --- |
| [`Spec.lean`](./proof/Keccak256/Spec.lean) | FIPS 202 transliterated: the state array, θ ρ π χ ι, `rc(t)`, `KECCAK-p[1600,24]`, `pad10*1`, `SPONGE`, `KECCAK[c]`, `h2b`/`b2h`, and `keccak256 = KECCAK[512](M, 256)` |
| [`Lanes.lean`](./proof/Keccak256/Lanes.lean) | The round on 64-bit lanes, written once over an abstract `Ops` structure, proved equal to the bit-level steps. ρ offsets, π, and round constants are checked by `decide` |
| [`Sponge.lean`](./proof/Keccak256/Sponge.lean) | The bit-level sponge equals the byte-level one (in-place `0x01…0x80` padding, little-endian lanes, a 4-lane digest). Also shows how absorption splits at block boundaries |
| [`Wasm/Ast.lean`](./proof/Keccak256/Wasm/Ast.lean), [`Program.lean`](./proof/Keccak256/Program.lean) | The function as an instruction tree, plus a WASM binary encoder. `encode_eq` (by `decide`) shows that encoding the module gives **exactly the bytes of `wasm/keccak256.wasm`** |
| [`Wasm/Exec.lean`](./proof/Keccak256/Wasm/Exec.lean) | A big-step interpreter for the instructions used, following the WebAssembly spec (traps on out-of-bounds access; `fuel` bounds loop iterations) |
| [`Symbolic.lean`](./proof/Keccak256/Symbolic.lean) | The 428-instruction round body, proved by reflection. A symbolic executor is proved sound once, and the kernel runs it and matches every output lane against the generic round instantiated with expression trees |
| [`Correct.lean`](./proof/Keccak256/Correct.lean) | The loops, memory, padding, load/store, all four `mode`s, and the chunked driver |

Trusted, and small enough to read:

1. `Spec.lean` matches FIPS 202.
2. The encoder (`Wasm/Ast.lean`) and interpreter (`Wasm/Exec.lean`) match the WebAssembly spec for these ~30 instructions. As a cross-check, `lake exe check` runs the actual module through the interpreter on test vectors.
3. `drive` and `writeInput` match `src/core.ts` (about 20 lines).
4. The Lean kernel.

Mutation testing confirms the link: changing one byte of the `.wasm`, or one ρ offset, breaks the build. CI regenerates the module, checks that it's unchanged, and re-runs the proof.

## Development

```bash
npm run gen     # scripts/gen.ts → wasm/keccak256.{wasm,wat}, proof/Keccak256/Wasm/Bytes.lean
npm run build   # → dist/, prints sizes
npm test        # vectors, every length 0–1000 vs a BigInt reference (src/reference.ts), chunk boundaries
npm run bench
npm run prove   # requires elan (Lean 4.36)
```
