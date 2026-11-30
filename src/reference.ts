// Slow, obviously-correct Keccak-256: FIPS 202 on BigInt lanes, written
// independently of scripts/gen.ts (rho offsets, pi, and round constants are
// computed here from their definitions). Used by the tests; not shipped.

export function keccak256(msg: Uint8Array): Uint8Array {
	const M = (1n << 64n) - 1n;
	const rotl = (x: bigint, n: number) => ((x << BigInt(n)) | (x >> BigInt(64 - n))) & M;
	const s = Array<bigint>(25).fill(0n);
	const rate = 136;
	const padded = new Uint8Array((Math.floor(msg.length / rate) + 1) * rate);
	padded.set(msg);
	padded[msg.length] ^= 0x01;
	padded[padded.length - 1] ^= 0x80;
	// rc(t) per FIPS 202 Algorithm 5
	const rc = (t: number) => {
		if (t % 255 === 0) return 1;
		let R = [1, 0, 0, 0, 0, 0, 0, 0];
		for (let i = 1; i <= t % 255; i++) {
			R = [0, ...R];
			R[0] ^= R[8];
			R[4] ^= R[8];
			R[5] ^= R[8];
			R[6] ^= R[8];
			R = R.slice(0, 8);
		}
		return R[0];
	};
	for (let off = 0; off < padded.length; off += rate) {
		for (let i = 0; i < rate / 8; i++) {
			let lane = 0n;
			for (let j = 7; j >= 0; j--) lane = (lane << 8n) | BigInt(padded[off + 8 * i + j]);
			s[i] ^= lane;
		}
		for (let ir = 0; ir < 24; ir++) {
			const C = [0, 1, 2, 3, 4].map((x) => s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]);
			for (let x = 0; x < 5; x++) {
				const d = C[(x + 4) % 5] ^ rotl(C[(x + 1) % 5], 1);
				for (let y = 0; y < 5; y++) s[x + 5 * y] ^= d;
			}
			// rho
			let [x, y] = [1, 0];
			for (let t = 0; t < 24; t++) {
				const n = (((t + 1) * (t + 2)) / 2) % 64;
				if (n) s[x + 5 * y] = rotl(s[x + 5 * y], n);
				[x, y] = [y, (2 * x + 3 * y) % 5];
			}
			// pi: A'[x,y] = A[(x + 3y) mod 5, x]
			const p = s.slice();
			for (let x = 0; x < 5; x++) for (let y = 0; y < 5; y++) s[x + 5 * y] = p[((x + 3 * y) % 5) + 5 * x];
			// chi
			for (let y = 0; y < 5; y++) {
				const r = s.slice(5 * y, 5 * y + 5);
				for (let x = 0; x < 5; x++) s[x + 5 * y] = r[x] ^ (~r[(x + 1) % 5] & M & r[(x + 2) % 5]);
			}
			// iota
			for (let j = 0; j <= 6; j++) if (rc(j + 7 * ir)) s[0] ^= 1n << BigInt((1 << j) - 1);
		}
	}
	const out = new Uint8Array(32);
	for (let i = 0; i < 32; i++) out[i] = Number((s[i >> 3] >> BigInt(8 * (i & 7))) & 0xffn);
	return out;
}
