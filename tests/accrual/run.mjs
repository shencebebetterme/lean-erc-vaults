import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { checkCertificate } from "../oz/certificate.mjs";
import { certificate, compare } from "./compare.mjs";

const read = path => JSON.parse(readFileSync(path, "utf8"));
const sample = read("examples/accrual.json");
let checked = 0, reverts = 0;
async function replay(input) {
  const { mode, observed, match, mismatch } = await compare(input);
  assert.ok(match, JSON.stringify(mismatch));
  checked += observed.length;
  reverts += observed.filter(r => !r.accepted).length;
  return { mode, input, observed };
}
const trace = await replay(sample);
assert.deepEqual(trace, read("examples/accrual.evm.json"));
const proof = certificate(sample, trace.observed);
assert.equal(proof, readFileSync("examples/proofs/accrual.lean", "utf8"));
assert.match(checkCertificate(proof), /ConcreteVault.Accrual.accounted/);
const bad = read("examples/accrual-invalid.json").observed;
assert.throws(() => checkCertificate(certificate(sample, bad)),
  e => e.status === 1 && /decide|is false|reduced/.test(e.stdout));
bad[0].time = "0\nend ConcreteVault.Accrual";
assert.throws(() => certificate(sample, bad), assert.AssertionError);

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
const ticks = Array.from({length:96}, (_, i) =>
  tick((i+1)*1234567 - (i%9 === 0 ? 1234567 : 0), i%7 === 0 ? 90000 : i%19));
await replay({...sample, assets:"1234567", managementBps:"371",
  interestBps:"3141", performanceBps:"2999", ticks});
console.log(`Matched ${checked} ERC-4626 checkpoints, ${reverts} reverted, and checked the accrual proof`);
