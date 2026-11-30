// keccak256(Uint8Array) -> Uint8Array(32), backed by wasm/keccak256.wasm
// Each entry point (scripts/build.ts) prepends `wasmModule()`.

declare function wasmModule(): WebAssembly.Module;

type Exports = {
	memory: WebAssembly.Memory;
	hash(len: number, mode: number): void;
};

const INPUT = 512;
const CHUNK = 64872; // 477 blocks: largest input per call (scripts/gen.ts)
const LOAD = 1; // mode: continue from the saved state
const MORE = 2; // mode: not final

let mem: Uint8Array<ArrayBuffer>;
let out: Uint8Array<ArrayBuffer>; // view of the digest
let hash: Exports["hash"];

function init(): void {
	const e = new WebAssembly.Instance(wasmModule()).exports as Exports;
	mem = new Uint8Array(e.memory.buffer);
	out = mem.subarray(0, 32);
	hash = e.hash;
}

/** Keccak-256 (Ethereum) digest: 32 bytes. */
export function keccak256(v: Uint8Array): Uint8Array<ArrayBuffer> {
	if (!hash) init();
	let len = v.length;
	if (len <= CHUNK) {
		if (len < 16) {
			for (let i = 0; i < len; i++) mem[INPUT + i] = v[i];
		} else {
			mem.set(v, INPUT);
		}
		hash(len, 0);
	} else {
		let off = 0;
		let mode = MORE;
		do {
			mem.set(v.subarray(off, off + CHUNK), INPUT);
			hash(CHUNK, mode);
			mode = LOAD | MORE;
			off += CHUNK;
			len -= CHUNK;
		} while (len > CHUNK);
		mem.set(v.subarray(off), INPUT);
		hash(len, LOAD);
	}
	return new Uint8Array(out); // fastest copy on V8
}
