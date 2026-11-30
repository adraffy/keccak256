// usage: node bench/bench.ts [sizes...]
// (run `npm run build` first)

import { keccak as v1 } from "@adraffy/keccak";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createKeccak } from "hash-wasm";
import { keccak256 } from "../dist/index.js";

type Fn = (v: Uint8Array) => Uint8Array;
const hw = await createKeccak(256);
const IMPLS: [string, Fn][] = [
	["@adraffy/keccak256", keccak256],
	[
		"hash-wasm",
		(v) => {
			hw.init();
			hw.update(v);
			return hw.digest("binary");
		},
	],
	["@adraffy/keccak@1", (v) => Uint8Array.from(v1().update(v).bytes)],
	["@noble/hashes", keccak_256],
];
// optional: a sibling checkout of keccak.js v2
try {
	const url = new URL("../../keccak.js/dist/wasm.js", import.meta.url).href;
	const v2 = await import(url);
	IMPLS.splice(1, 0, ["@adraffy/keccak@2 wasm", v2.keccak256]);
} catch {}

const SIZES = process.argv.length > 2 ? process.argv.slice(2).map(Number) : [0, 32, 64, 136, 1024, 16384, 1 << 20];
const BUDGET_MS = 400;

function measure(fn: Fn, v: Uint8Array): number {
	let n = 1;
	for (;;) {
		const t0 = performance.now();
		for (let i = 0; i < n; i++) fn(v);
		const t = performance.now() - t0;
		if (t > BUDGET_MS / 4) {
			const m = Math.max(1, Math.round((n * BUDGET_MS) / t));
			const t1 = performance.now();
			for (let i = 0; i < m; i++) fn(v);
			return ((performance.now() - t1) * 1e6) / m;
		}
		n *= 4;
	}
}

const hex = (v: Uint8Array) => Buffer.from(v).toString("hex");
const fmt = (n: number) => (n >= 1 << 20 ? `${n >> 20}MB` : n >= 1024 ? `${n >> 10}KB` : `${n}B`);
for (const size of SIZES) {
	const v = new Uint8Array(size);
	for (let i = 0; i < size; i++) v[i] = (i * 2654435761) >>> 24;
	const expect = hex(keccak_256(v));
	const rows = IMPLS.map(([name, fn]) => {
		if (hex(fn(v)) !== expect) throw new Error(`wrong: ${name} @ ${size}`);
		measure(fn, v);
		return { name, ns: measure(fn, v) };
	}).sort((a, b) => a.ns - b.ns);
	console.log(`\n[${fmt(size)}]`);
	for (const { name, ns } of rows) {
		const per = ns < 1e4 ? `${ns.toFixed(0)} ns` : ns < 1e7 ? `${(ns / 1e3).toFixed(1)} µs` : `${(ns / 1e6).toFixed(2)} ms`;
		const rate = size ? `${((size * 1e3) / ns).toFixed(0).padStart(5)} MB/s` : "";
		console.log(`${name.padEnd(24)} ${per.padStart(10)} ${rate}`);
	}
}
