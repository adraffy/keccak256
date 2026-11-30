# AGENTS.md

Notes for AI coding agents (and humans) working in this repo.

## What this is

`@adraffy/keccak256`: one function, `keccak256(Uint8Array): Uint8Array`, backed by a hand-assembled WebAssembly module, with a Lean 4 proof that the exact shipped `.wasm` bytes compute FIPS 202 Keccak-256.

## Layout

| Path | Role |
| --- | --- |
| `scripts/gen.ts` | Generates the module (own WASM encoder, no wabt) → `wasm/keccak256.{wasm,wat}` and `proof/Keccak256/Wasm/Bytes.lean` |
| `scripts/build.ts` | `wasm/` + `src/core.ts` → `dist/` (esbuild strips types), prints sizes |
| `src/core.ts` | The JS shim: copy input in, call `hash(len, mode)`, copy 32 bytes out; chunks inputs > 64,872 bytes |
| `src/reference.ts` | Slow BigInt FIPS 202 reference, used by tests only (not shipped) |
| `test/` | `node --test`; compares against `src/reference.ts` (not third-party libs) |
| `bench/` | Benchmarks; the only user of `@noble/hashes`, `hash-wasm`, `@adraffy/keccak` |
| `proof/` | Lean 4.36 project, no Mathlib |

`dist/` is build output (gitignored). `wasm/` and `proof/Keccak256/Wasm/Bytes.lean` are generated but committed.

## Commands

```bash
npm run gen     # after any change to scripts/gen.ts
npm run build
npm test
npm run bench
npm run prove   # lake build + lake exe check (needs elan; may live in ~/.elan/bin, not on PATH)
```

CI runs `npm run gen` and fails if `wasm/` or `Bytes.lean` changed, then builds, tests, and proves.

## Rules

- **The module and the proof move together.** Any change to the generated code must be mirrored in `proof/Keccak256/Program.lean`. `encode_eq` checks that the Lean program encodes to exactly `Bytes.lean`, so the proof breaks otherwise.
- **Keep the proof honest:** no `sorry`, `admit`, `native_decide`, or new axioms. Check with `#print axioms Keccak256.Correct.drive_correct`, which should list only `propext`, `Classical.choice`, and `Quot.sound`.
- **`proof/Keccak256/Spec.lean` is the trusted spec.** Keep it a faithful FIPS 202 transliteration, and don't bend it to make a proof easier. The same goes for `Wasm/Ast.lean` (encoder), `Wasm/Exec.lean` (semantics), and `drive` in `Correct.lean`, which mirrors `src/core.ts`. If you change `core.ts`'s chunking, update `drive`.
- **No runtime type checks** in `src/core.ts` (e.g. no `instanceof`): TypeScript types are the contract, and the hot path stays minimal.
- **Zero runtime dependencies.** Dev dependencies are for build/bench only; tests use `src/reference.ts`.
- **Performance claims come from `npm run bench`.** Re-measure before changing README numbers. Size claims come from `npm run build`.
- **Memory layout** (`gen.ts`, `core.ts`, `Program.lean` must agree): state at 0–199, round constants at 200–391, input at 512; one 64 KiB page; `CHUNK = 64872`.
