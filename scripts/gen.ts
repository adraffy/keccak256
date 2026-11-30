// Generates the keccak256 WebAssembly module from the Keccak-f[1600] spec.
//   wasm/keccak256.wasm   the module (the artifact the Lean proof checks)
//   wasm/keccak256.wat    readable disassembly
//   proof/Keccak256/Wasm/Bytes.lean   the module bytes, for the Lean proof
// No dependencies: the module is assembled by hand below.
// usage: node scripts/gen.ts

import { mkdirSync, writeFileSync } from "node:fs";

// ---- Keccak-f[1600] constants (lane index i = x + 5y) ---------------------

// rho offsets: (x,y) = (1,0); r[x,y] = (t+1)(t+2)/2 mod 64; (x,y) <- (y, 2x+3y)
export const ROT: number[] = (() => {
	const r = Array<number>(25).fill(0);
	let x = 1;
	let y = 0;
	for (let t = 0; t < 24; t++) {
		r[x + 5 * y] = (((t + 1) * (t + 2)) >> 1) % 64;
		[x, y] = [y, (2 * x + 3 * y) % 5];
	}
	return r;
})();

// pi: B[y, 2x+3y] = A[x, y]  (destination lane of source lane i)
export const PI: number[] = Array.from({ length: 25 }, (_, i) => {
	const x = i % 5;
	const y = (i / 5) | 0;
	return y + 5 * ((2 * x + 3 * y) % 5);
});

// iota round constants via the rc(t) LFSR
export const RC: bigint[] = (() => {
	const v: bigint[] = [];
	let lfsr = 1;
	for (let i = 0; i < 24; i++) {
		let rc = 0n;
		for (let j = 0; j < 7; j++) {
			if (lfsr & 1) rc ^= 1n << BigInt((1 << j) - 1);
			lfsr = lfsr & 0x80 ? ((lfsr << 1) ^ 0x71) & 0xff : (lfsr << 1) & 0xff;
		}
		v.push(rc);
	}
	return v;
})();

// ---- memory layout ---------------------------------------------------------
//   [0, 200)        state, 25 little-endian u64 lanes (digest = first 32 bytes)
//   [200, 392)      round constants
//   [512, 65536)    input buffer

export const STATE = 0;
export const RC_PTR = 200;
export const INPUT = 512;
export const PAGES = 1;
export const RATE = 136;
// largest input per call: the padded final block must still fit
export const CHUNK = Math.floor((PAGES * 65536 - INPUT) / RATE - 1) * RATE;

// mode flags of hash(len, mode)
export const LOAD = 1; // continue from the state in memory (else: zero state)
export const MORE = 2; // not final: absorb len/136 blocks, save full state

// ---- tiny assembler --------------------------------------------------------

type Ins = [op: string, ...imm: (number | bigint)[]];

const OP: Record<string, number[]> = {
	block: [0x02, 0x40],
	loop: [0x03, 0x40],
	if: [0x04, 0x40],
	end: [0x0b],
	br: [0x0c],
	br_if: [0x0d],
	"local.get": [0x20],
	"local.set": [0x21],
	"local.tee": [0x22],
	"i64.load": [0x29],
	"i32.load8_u": [0x2d],
	"i64.store": [0x37],
	"i32.store8": [0x3a],
	"i32.const": [0x41],
	"i64.const": [0x42],
	"i32.eqz": [0x45],
	"i32.ne": [0x47],
	"i32.ge_u": [0x4f],
	"i32.add": [0x6a],
	"i32.sub": [0x6b],
	"i32.rem_u": [0x70],
	"i32.and": [0x71],
	"i32.or": [0x72],
	"i64.and": [0x83],
	"i64.xor": [0x85],
	"i64.rotl": [0x89],
	"memory.fill": [0xfc, 0x0b, 0x00],
};
// memarg alignment (log2) per memory op
const ALIGN: Record<string, number> = {
	"i64.load": 3,
	"i64.store": 3,
	"i32.load8_u": 0,
	"i32.store8": 0,
};

function uleb(n: number): number[] {
	const v: number[] = [];
	do {
		let b = n & 0x7f;
		n >>>= 7;
		if (n) b |= 0x80;
		v.push(b);
	} while (n);
	return v;
}
function sleb(n: bigint): number[] {
	const v: number[] = [];
	for (;;) {
		const b = Number(n & 0x7fn);
		n >>= 7n;
		if ((n === 0n && !(b & 0x40)) || (n === -1n && b & 0x40)) {
			v.push(b);
			return v;
		}
		v.push(b | 0x80);
	}
}
const vec = (items: number[][]) => [...uleb(items.length), ...items.flat()];
const str = (s: string) => vec([...Buffer.from(s)].map((b) => [b]));
const section = (id: number, body: number[]) => [id, ...uleb(body.length), ...body];

function encode(code: Ins[]): number[] {
	return code.flatMap(([op, ...imm]) => {
		const bytes = OP[op];
		if (!bytes) throw new Error(`unknown op: ${op}`);
		if (op in ALIGN) return [...bytes, ALIGN[op], ...uleb(Number(imm[0] ?? 0))];
		if (op.endsWith(".const")) return [...bytes, ...sleb(BigInt(imm[0]))];
		return [...bytes, ...imm.flatMap((x) => uleb(Number(x)))];
	});
}

// ---- the hash function -----------------------------------------------------
// hash(len: i32, mode: i32)
//   absorbs input[0, len) from INPUT, then (unless MORE) pads with 0x01..0x80
//   and absorbs the final block. Writes the state lanes to STATE: 4 lanes
//   (the digest) when final, all 25 otherwise.

const L_LEN = 0;
const L_MODE = 1;
const A = (i: number) => 2 + i; // state lanes
const B = (i: number) => 27 + i; // rho-pi output
const C = (x: number) => 52 + x; // theta column parities
const D = 57; // theta effect (reused per column)
const L_P = 58; // input pointer
const L_END = 59; // input end
const L_R = 60; // round counter (byte offset into RC)
const LOCALS: [count: number, type: number][] = [
	[56, 0x7e], // i64: a0..a24, b0..b24, c0..c4, d
	[3, 0x7f], // i32: p, end, r
];

function body(): Ins[] {
	const c: Ins[] = [];
	const get = (i: number) => c.push(["local.get", i]);
	const set = (i: number) => c.push(["local.set", i]);
	const op = (...v: Ins) => c.push(v);

	// load the saved state
	get(L_MODE);
	op("i32.const", LOAD);
	op("i32.and");
	op("if");
	for (let i = 0; i < 25; i++) {
		op("i32.const", 0);
		op("i64.load", STATE + 8 * i);
		set(A(i));
	}
	op("end");

	// p = INPUT; end = INPUT + len
	op("i32.const", INPUT);
	set(L_P);
	get(L_LEN);
	op("i32.const", INPUT);
	op("i32.add");
	set(L_END);

	// final: pad in place, end = INPUT + 136 * (floor(len / 136) + 1)
	get(L_MODE);
	op("i32.const", MORE);
	op("i32.and");
	op("i32.eqz");
	op("if");
	// r = end - len % 136 + 136  (one past the padded block)
	get(L_END);
	get(L_LEN);
	op("i32.const", RATE);
	op("i32.rem_u");
	op("i32.sub");
	op("i32.const", RATE);
	op("i32.add");
	set(L_R);
	// mem[end, r) = 0
	get(L_END);
	op("i32.const", 0);
	get(L_R);
	get(L_END);
	op("i32.sub");
	op("memory.fill");
	// mem[end] = 0x01
	get(L_END);
	op("i32.const", 1);
	op("i32.store8", 0);
	// mem[r - 1] |= 0x80
	get(L_R);
	op("i32.const", 1);
	op("i32.sub");
	op("local.tee", L_END);
	get(L_END);
	op("i32.load8_u", 0);
	op("i32.const", 0x80);
	op("i32.or");
	op("i32.store8", 0);
	get(L_R);
	set(L_END);
	op("end");

	// while (p < end)
	op("block");
	op("loop");
	get(L_P);
	get(L_END);
	op("i32.ge_u");
	op("br_if", 1);

	// absorb one block
	for (let i = 0; i < RATE / 8; i++) {
		get(A(i));
		get(L_P);
		op("i64.load", 8 * i);
		op("i64.xor");
		set(A(i));
	}

	// 24 rounds
	op("i32.const", 0);
	set(L_R);
	op("loop");
	c.push(...round());
	// iota
	get(A(0));
	get(L_R);
	op("i64.load", RC_PTR);
	op("i64.xor");
	set(A(0));
	get(L_R);
	op("i32.const", 8);
	op("i32.add");
	op("local.tee", L_R);
	op("i32.const", 8 * 24);
	op("i32.ne");
	op("br_if", 0);
	op("end");

	// p += 136
	get(L_P);
	op("i32.const", RATE);
	op("i32.add");
	set(L_P);
	op("br", 0);
	op("end");
	op("end");

	// store the digest lanes, or the whole state when MORE
	for (let i = 0; i < 4; i++) {
		op("i32.const", 0);
		get(A(i));
		op("i64.store", STATE + 8 * i);
	}
	get(L_MODE);
	op("i32.const", MORE);
	op("i32.and");
	op("if");
	for (let i = 4; i < 25; i++) {
		op("i32.const", 0);
		get(A(i));
		op("i64.store", STATE + 8 * i);
	}
	op("end");
	op("end");
	return c;
}

// theta, rho, pi, chi (straight-line, all in locals)
export function round(): Ins[] {
	const c: Ins[] = [];
	const get = (i: number) => c.push(["local.get", i]);
	const set = (i: number) => c.push(["local.set", i]);
	const op = (...v: Ins) => c.push(v);
	// theta: c[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20]
	for (let x = 0; x < 5; x++) {
		get(A(x));
		for (let y = 1; y < 5; y++) {
			get(A(x + 5 * y));
			op("i64.xor");
		}
		set(C(x));
	}
	for (let x = 0; x < 5; x++) {
		// d = c[x-1] ^ rotl(c[x+1], 1)
		get(C((x + 4) % 5));
		get(C((x + 1) % 5));
		op("i64.const", 1);
		op("i64.rotl");
		op("i64.xor");
		set(D);
		// rho + pi: b[pi(i)] = rotl(a[i] ^ d, rot[i])
		for (let y = 0; y < 5; y++) {
			const i = x + 5 * y;
			get(A(i));
			get(D);
			op("i64.xor");
			if (ROT[i]) {
				op("i64.const", ROT[i]);
				op("i64.rotl");
			}
			set(B(PI[i]));
		}
	}
	// chi: a[x,y] = b[x,y] ^ (~b[x+1,y] & b[x+2,y])
	for (let i = 0; i < 25; i++) {
		const x = i % 5;
		const y5 = i - x;
		get(B(i));
		get(B(((x + 1) % 5) + y5));
		op("i64.const", -1);
		op("i64.xor");
		get(B(((x + 2) % 5) + y5));
		op("i64.and");
		op("i64.xor");
		set(A(i));
	}
	return c;
}

function module(code: Ins[]): Uint8Array {
	const rc = RC.flatMap((x) =>
		Array.from({ length: 8 }, (_, i) => Number((x >> BigInt(8 * i)) & 0xffn)),
	);
	const locals = vec(LOCALS.map(([n, t]) => [...uleb(n), t]));
	const fn = [...locals, ...encode(code)];
	return new Uint8Array([
		...[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00],
		...section(1, vec([[0x60, ...vec([[0x7f], [0x7f]]), ...vec([])]])), // (i32, i32) -> ()
		...section(3, vec([[0]])),
		...section(5, vec([[0x00, ...uleb(PAGES)]])),
		...section(
			7,
			vec([
				[...str("memory"), 0x02, 0],
				[...str("hash"), 0x00, 0],
			]),
		),
		...section(10, vec([[...uleb(fn.length), ...fn]])),
		...section(11, vec([[0x00, ...encode([["i32.const", RC_PTR]]), 0x0b, ...vec(rc.map((b) => [b]))]])),
	]);
}

function localName(i: number): string {
	if (i === L_LEN) return "$len";
	if (i === L_MODE) return "$mode";
	if (i === L_P) return "$p";
	if (i === L_END) return "$end";
	if (i === L_R) return "$r";
	if (i === D) return "$d";
	if (i >= C(0)) return `$c${i - C(0)}`;
	if (i >= B(0)) return `$b${i - B(0)}`;
	return `$a${i - A(0)}`;
}

function wat(code: Ins[]): string {
	const L = [
		"(module",
		`  (memory (export "memory") ${PAGES})`,
		`  (func (export "hash") (param $len i32) (param $mode i32)`,
	];
	let index = 2;
	for (const [n, t] of LOCALS) {
		const names = Array.from({ length: n }, () => `(local ${localName(index++)} ${t === 0x7e ? "i64" : "i32"})`);
		for (let i = 0; i < names.length; i += 8) L.push(`    ${names.slice(i, i + 8).join(" ")}`);
	}
	let depth = 2;
	let label = 0;
	for (const [op, ...imm] of code) {
		if (op === "end") {
			if (--depth < 2) break; // function end
			label--;
		}
		let s = op;
		if (op.startsWith("local.")) s += ` ${localName(Number(imm[0]))}`;
		else if (op in ALIGN) s += imm[0] ? ` offset=${imm[0]}` : "";
		else if (op.startsWith("br")) s += ` ${imm[0]} (;@${label - 1 - Number(imm[0])};)`;
		else if (imm.length) s += ` ${imm.join(" ")}`;
		if (op === "block" || op === "loop" || op === "if") s += ` ;; @${label++}`;
		L.push(`${"  ".repeat(depth)}${s}`);
		if (op === "block" || op === "loop" || op === "if") depth++;
	}
	L.push("  )");
	const hex = RC.map((x) =>
		Array.from({ length: 8 }, (_, i) => `\\${((x >> BigInt(8 * i)) & 0xffn).toString(16).padStart(2, "0")}`).join(""),
	);
	L.push(`  (data (i32.const ${RC_PTR})`);
	for (const h of hex) L.push(`    "${h}"`);
	L.push("  )");
	L.push(")");
	return `${L.join("\n")}\n`;
}

if (import.meta.main) {
	const code = body();
	const bin = module(code);
	new WebAssembly.Module(bin); // validate
	const root = new URL("../wasm/", import.meta.url);
	mkdirSync(root, { recursive: true });
	writeFileSync(new URL("keccak256.wasm", root), bin);
	writeFileSync(new URL("keccak256.wat", root), wat(code));
	// the bytes the Lean proof is about (proof/Keccak256/Program.lean: encode_eq)
	const rows = [];
	for (let i = 0; i < bin.length; i += 24) rows.push(`  ${[...bin.subarray(i, i + 24)].join(", ")}`);
	writeFileSync(
		new URL("../proof/Keccak256/Wasm/Bytes.lean", import.meta.url),
		`-- generated by scripts/gen.ts from wasm/keccak256.wasm -- do not edit\n\nnamespace Keccak256.Wasm\n\n/-- \`wasm/keccak256.wasm\` (${bin.length} bytes). -/\ndef wasmBytes : List Nat := [\n${rows.join(",\n")}\n]\n\nend Keccak256.Wasm\n`,
	);
	console.log(`wasm: ${bin.length} bytes (chunk = ${CHUNK})`);
}
