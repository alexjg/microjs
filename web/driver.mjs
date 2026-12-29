import assert from "node:assert/strict";
import { performance } from "node:perf_hooks";
import {
  initBuf,
  refillInPlace,
  handleReqInPlace,
  processBatchInPlace,
} from "./generated/zero_alloc.js";
import { sumTo, emojiCodeUnit, sliceStr, codeUnitToStr } from "./generated/refinement_demo.js";
import {
  initF64Buf,
  dotProductF64,
  emaInPlaceF64,
  edgeConst,
} from "./generated/float_buf.js";

// --- 1. Verified Refinement Demo (while loop) ---

console.log("=== 1. Verified Refinement Demo (sumTo) ===");
const n = 100_000n;
const t0 = performance.now();
const sum = sumTo(n);
const t1 = performance.now();
assert.equal(sum, (n * (n + 1n)) / 2n);
assert.equal(emojiCodeUnit(0), 0xd83d);
assert.equal(emojiCodeUnit(1), 0xde00);
assert.equal(sliceStr("hello 😀 world", 6, 8), "😀");
assert.equal(sliceStr("abc", 2, 1), "");
assert.equal(codeUnitToStr(0xfffd), "\ufffd");
assert.equal(codeUnitToStr(0xd83d) + codeUnitToStr(0xde00), "😀");
assert.equal(codeUnitToStr(0x10041), "A");
console.log(`  sumTo(100_000n) = ${sum} in ${(t1 - t0).toFixed(2)} ms (UTF-16 emoji & slice assertions passed!)`);

// --- 2. Level-2 Zero-Allocation Fixed-Buffer Rate Limiter ---

console.log("\n=== 2. Level-2 Verified Zero-Allocation Rate Limiter (Uint32Array) ===");

const zState = initBuf(10, 2); // 6-word Uint32Array (24 bytes), 0 JS array/BigInt allocations
assert.ok(zState instanceof Uint32Array && zState.length === 6);

const zOut = new Uint32Array(3);
assert.equal(handleReqInPlace(zState, zOut, 0, 1, 4), 3);
assert.deepEqual(Array.from(zOut), [0, 1, 0]); // allow id=1

assert.equal(handleReqInPlace(zState, zOut, 0, 2, 6), 3);
assert.deepEqual(Array.from(zOut), [0, 2, 0]); // allow id=2

assert.equal(handleReqInPlace(zState, zOut, 0, 3, 3), 3);
assert.deepEqual(Array.from(zOut), [1, 3, 3]); // reject id=3, deficit=3

assert.equal(refillInPlace(zState, 3), 1);
assert.equal(handleReqInPlace(zState, zOut, 0, 4, 5), 3);
assert.deepEqual(Array.from(zOut), [0, 4, 0]); // allow id=4

assert.equal(refillInPlace(zState, 103), 1);
const zBatchIn = new Uint32Array([10, 4, 11, 4, 12, 4, 13, 2]);
const zBatchOut = new Uint32Array(4 * 3);
assert.equal(processBatchInPlace(zState, zBatchIn, 4, zBatchOut), 12);
assert.deepEqual(Array.from(zBatchOut), [
  0, 10, 0, // allow id=10
  0, 11, 0, // allow id=11
  1, 12, 2, // reject id=12, deficit=2
  0, 13, 0, // allow id=13
]);
console.log("  All zero-alloc protocol assertions passed! Final Uint32Array state:", Array.from(zState));

// Stress test: 50,000 requests in place with 0 JS heap allocations
const zBigState = initBuf(25_000, 0);
const batchSize = 50_000;
const zBigIn = new Uint32Array(batchSize * 2);
for (let i = 0; i < batchSize; i++) {
  zBigIn[2 * i] = i;
  zBigIn[2 * i + 1] = 1;
}
const zBigOut = new Uint32Array(batchSize * 3);
const tz0 = performance.now();
const written = processBatchInPlace(zBigState, zBigIn, batchSize, zBigOut);
const tz1 = performance.now();
assert.equal(written, batchSize * 3);
assert.equal(zBigState[4], 25_000); // accepted
assert.equal(zBigState[5], 25_000); // rejected
console.log(
  `  processBatchInPlace(${batchSize} reqs, 0 alloc): accepted=${zBigState[4]}, rejected=${zBigState[5]} in ${(tz1 - tz0).toFixed(2)} ms`
);

// --- 3. Level-2 Verified Zero-Allocation Float64Array Signal Processor ---

console.log("\n=== 3. Level-2 Verified Zero-Allocation Float64Array Signal Processor ===");

const f64View = new DataView(new ArrayBuffer(8));
const f64Bits = (x) => {
  f64View.setFloat64(0, x, false);
  return f64View.getBigUint64(0, false);
};

// Bit-exact printed Float constants (never truncated by Float.toString!)
assert.equal(f64Bits(edgeConst(0)), f64Bits(Math.PI));
assert.ok(Object.is(edgeConst(1), -0));
assert.equal(f64Bits(edgeConst(1)), 0x8000000000000000n);
assert.equal(f64Bits(edgeConst(2)), 0x0000000000000001n); // Number.MIN_VALUE
assert.equal(edgeConst(2), Number.MIN_VALUE);
assert.equal(f64Bits(edgeConst(3)), 0x7fefffffffffffffn); // Number.MAX_VALUE
assert.equal(edgeConst(3), Number.MAX_VALUE);
assert.equal(edgeConst(4), Infinity);
assert.ok(Number.isNaN(edgeConst(5)));
assert.equal(f64Bits(edgeConst(6)), f64Bits(0.1));

const sigN = 50_000;
const fBufA = initF64Buf(sigN);
const fBufB = initF64Buf(sigN);
const fBufOut = initF64Buf(sigN);
assert.ok(fBufA instanceof Float64Array && fBufA.length === sigN);
for (let i = 0; i < sigN; i++) {
  fBufA[i] = Math.sin(i * 0.01);
  fBufB[i] = Math.cos(i * 0.01);
}

const dotLean = dotProductF64(fBufA, fBufB, sigN);
let dotJs = 0.0;
for (let i = 0; i < sigN; i++) dotJs += fBufA[i] * fBufB[i];
assert.ok(Object.is(dotLean, dotJs));

const emaFinalLean = emaInPlaceF64(fBufA, fBufOut, sigN, 0.125, 0.0);
let emaRef = 0.0;
for (let i = 0; i < sigN; i++) {
  emaRef = 0.125 * fBufA[i] + (1.0 - 0.125) * emaRef;
  assert.ok(Object.is(fBufOut[i], emaRef));
}
assert.ok(Object.is(emaFinalLean, emaRef));
console.log(
  `  All Float64Array & bit-exact literal assertions passed! dotProduct(50k) = ${dotLean.toFixed(6)}, emaFinal = ${emaFinalLean.toFixed(6)}`
);

console.log("\nALL TESTS PASSED!");
