import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compare } from "./compare.mjs";

const inputFile = "examples/accrual.json";
const sample = JSON.parse(readFileSync(inputFile, "utf8"));
let checked = 0, reverts = 0;
async function replay(input) {
  const { trace, match, mismatch } = await compare(input);
  assert.ok(match, JSON.stringify(mismatch));
  checked += trace.observed.length;
  reverts += trace.observed.filter(r => !r.accepted).length;
  return trace;
}
const trace = await replay(sample);
const bytes = JSON.stringify(trace, null, 2) + "\n";
assert.equal(bytes, readFileSync("examples/accrual.evm.json", "utf8"));
const dir = mkdtempSync(join(tmpdir(), "vault-replay-"));
try {
  const copy = join(dir, "trace.json"), proof = join(dir, "Case.lean");
  writeFileSync(copy, bytes);
  execFileSync("python3", ["scripts/verify_accrual.py", "--write", inputFile, copy, proof]);
  assert.deepEqual(readFileSync(proof), readFileSync("examples/proofs/accrual.lean"));
} finally {
  rmSync(dir, {recursive:true, force:true});
}

const tick = (time, loss=0) => ({time:String(time), loss:String(loss)});
const year = 31536000;
const maximum = String(2n**128n - 1n);
const boundary = await replay({...sample, assets:maximum, ticks:[tick(1), tick(1, maximum)]});
assert.ok(boundary.observed.every(x => !x.accepted));
const capped = await replay({...sample, managementBps:"10000", interestBps:"0",
  ticks:[tick(2*year, 90), tick(3*year), tick(4*year, 1)]});
assert.equal(capped.observed[0].management, "9910");
const full = await replay({...sample, performanceBps:"10000", managementBps:"0",
  ticks:[tick(year), tick(2*year), tick(3*year)]});
assert.equal(full.observed[1].performance, "1000");
const wide = await replay({...sample, assets:String(2n**100n), interestBps:"10000",
  ticks:[tick(year), tick(2n**64n - 1n)]});
assert.equal(wide.observed[1].accepted, false);

// Repeated single-unit gains move the mark even as each bonus rounds to zero.
const rounded = await replay({...sample, assets:"10", managementBps:"0", performanceBps:"5000",
  ticks:[tick(year), tick(2*year), tick(3*year)]});
assert.deepEqual(rounded.observed.map(x => [x.mark, x.performance]),
  [["11","0"], ["12","0"], ["13","0"]]);
assert.ok(rounded.calls.every(x => x.logs.length === 4 && BigInt(x.logs[3].data) === 0n));

// A loss restores principal each year. Only cumulative income overflows at year four.
const principal = String(2n**126n);
const overflow = await replay({...sample, assets:principal, interestBps:"10000", managementBps:"0",
  ticks:[1,2,3,4].map(i => tick(i*year, principal)).concat(tick(3*year+1))});
assert.deepEqual(overflow.observed.map(x => x.accepted), [true, true, true, false, true]);
assert.equal(overflow.observed[3].income, String(3n*BigInt(principal)));
assert.equal(overflow.observed[3].time, String(3*year));

const last = 2n**64n - 1n;
const clock = await replay({...sample, time:String(last-BigInt(year)),
  ticks:[tick(last), tick(last, 2000), tick(0)]});
assert.deepEqual(clock.observed.map(x => x.accepted), [true, false, false]);

const ticks = Array.from({length:96}, (_, i) =>
  tick((i+1)*1234567 - (i%9 === 0 ? 1234567 : 0), i%7 === 0 ? 90000 : i%19));
await replay({...sample, assets:"1234567", managementBps:"371",
  interestBps:"3141", performanceBps:"2999", ticks});
console.log(`Matched ${checked} ERC-4626 checkpoints, ${reverts} reverted, raw calls, logs and the accrual proof`);
