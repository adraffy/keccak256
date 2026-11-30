import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { test } from "node:test";
import { keccak256 } from "../dist/index.js";
import { keccak256 as reference } from "../src/reference.ts";

const require = createRequire(import.meta.url);
const cjs = require("../dist/index.cjs") as { keccak256: typeof keccak256 };

const hex = (v: Uint8Array) => Buffer.from(v).toString("hex");
const utf8 = (s: string) => new TextEncoder().encode(s);

function bytes(n: number, seed = n): Uint8Array {
	const v = new Uint8Array(n);
	let x = seed * 2654435761 + 1;
	for (let i = 0; i < n; i++) {
		x = (x * 1103515245 + 12345) >>> 0;
		v[i] = x >>> 24;
	}
	return v;
}

test("known vectors", () => {
	const KNOWN: [string, string][] = [
		["", "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"],
		["abc", "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"],
		["The quick brown fox jumps over the lazy dog", "4d741b6f1eb29cb2a9b9911c82f56fa8d73b04959d3d9d222895df6c0b28aa15"],
		["The quick brown fox jumps over the lazy dog.", "578951e24efd62a3d63a86f7cd19aaa53c898fe287d2552133220370240b572d"],
		["transfer(address,uint256)", "a9059cbb2ab09eb219583f4a59a5d0623ade346d962bcd4e46b11da047c9049b"],
	];
	for (const [input, hash] of KNOWN) {
		assert.equal(hex(keccak256(utf8(input))), hash, input);
	}
});

test("reference implementation agrees", () => {
	assert.equal(hex(reference(utf8("abc"))), "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45");
});

test("every length 0..1000 vs reference", () => {
	for (let n = 0; n <= 1000; n++) {
		const v = bytes(n);
		assert.equal(hex(keccak256(v)), hex(reference(v)), `len ${n}`);
	}
});

test("chunk boundaries vs reference", () => {
	const CHUNK = 64872;
	const sizes = [CHUNK - 136, CHUNK - 1, CHUNK, CHUNK + 1, CHUNK + 135, CHUNK + 136, 2 * CHUNK, 2 * CHUNK + 1, 3 * CHUNK + 77];
	for (const n of sizes) {
		const v = bytes(n);
		assert.equal(hex(keccak256(v)), hex(reference(v)), `len ${n}`);
	}
});

test("random lengths vs reference", () => {
	for (let i = 0; i < 20; i++) {
		const v = bytes((i * 7919 * 13) % 200000, i);
		assert.equal(hex(keccak256(v)), hex(reference(v)), `len ${v.length}`);
	}
});

test("views, Buffers, and fresh outputs", () => {
	const v = bytes(500);
	const view = v.subarray(37, 337);
	assert.equal(hex(keccak256(view)), hex(reference(view.slice())));
	assert.equal(hex(keccak256(Buffer.from(v))), hex(reference(v)));
	const a = keccak256(v);
	const b = keccak256(new Uint8Array(0));
	assert.notEqual(a.buffer, b.buffer);
	assert.equal(a.length, 32);
	assert.equal(a.byteOffset, 0);
	assert.equal(a.buffer.byteLength, 32);
	assert.equal(hex(a), hex(reference(v))); // unaffected by the later call
});

test("cjs entry", () => {
	assert.equal(hex(cjs.keccak256(utf8("abc"))), hex(keccak256(utf8("abc"))));
});

test("proof is about the shipped module", async () => {
	const { readFileSync } = await import("node:fs");
	const wasm = readFileSync(new URL("../wasm/keccak256.wasm", import.meta.url));
	const dist = readFileSync(new URL("../dist/keccak256.wasm", import.meta.url));
	const lean = readFileSync(new URL("../proof/Keccak256/Wasm/Bytes.lean", import.meta.url), "utf8");
	const bytes = lean.slice(lean.indexOf(":= [") + 4, lean.lastIndexOf("]")).split(",").map(Number);
	assert.deepEqual(Buffer.from(bytes), wasm);
	assert.deepEqual(dist, wasm);
});
