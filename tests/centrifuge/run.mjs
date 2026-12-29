import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {checkCertificate} from "../oz/certificate.mjs";
import {certificate} from "./certificate.mjs";
import {compare} from "./compare.mjs";

const cache = new Map();
const maximum = String((1n << 128n)-1n);
const history = (...events) => ({mode:"cancel", id:"0", events});
let calls = 0, rejected = 0;
const faults = new Set();

async function replay(t) {
  const report = await compare(t, cache);
  assert.ok(report.match, JSON.stringify(report.mismatch));
  assert.equal(report.observed.length, t.events.length);
  calls += report.observed.length;
  rejected += report.reverts.length;
  for (const r of report.observed) if (r.reason) faults.add(r.reason);
  return report.observed;
}

const sample = JSON.parse(readFileSync("examples/cancellation.json", "utf8"));
const seen = await replay(sample);
const proof = certificate(sample, seen);
assert.equal(proof, readFileSync("examples/proofs/cancellation.lean", "utf8"));
checkCertificate(proof);
const changed = structuredClone(seen);
changed[0].pending = "99";
assert.throws(() => checkCertificate(certificate(sample, changed)),
  e => String(e.stdout).includes("decide"));
changed[0].pending = "0\nend ConcreteVault.Cancellation";
assert.throws(() => certificate(sample, changed), assert.AssertionError);

for (const side of ["deposit","redeem"]) {
  const base = {controller:7, side};
  const request = (amount,caller=7) => ({...base,op:"request",amount:String(amount),caller});
  const settle = (f,c=0) => ({...base,op:"settle",filled:String(f),cancelled:String(c)});
  const start = (caller=7) => ({...base,op:"cancel",caller});
  const refund = (caller=7) => ({...base,op:"claimCancel",receiver:2,caller});
  const claim = (amount,caller=7) => ({...base,op:"claim",amount:String(amount),receiver:3,caller});
  const grant = (enabled,operator=5) => ({controller:7,op:"setOperator",operator,enabled});

  // Self-approval, wrong sender, duplicate cancellation, partial release and multiple cycles.
  const records = await replay(history(
    grant(true,7), start(), settle(0), request(0), request(1,5), grant(true), request(2,5),
    request(3), settle(0,3), start(6), start(5), start(), refund(), claim(1), request(1),
    settle(0,1), settle(2), settle(0,0), grant(false), claim(1,5), refund(5),
    claim(1), settle(2), request(8), start(), settle(3,5), refund(), refund(),
    claim(7), claim(6), claim(1), start(), request(1), start(), settle(1), request(4)));
  assert.equal(records[10].pending, "5");
  assert.equal(records[12].result, "0");  // No immediate payout at cancel time.
  assert.equal(records[22].pendingCancel, false);
  assert.equal(records[26].result, "6");  // Refunds accumulated across two cycles.
  assert.equal(records[27].result, "0");
  assert.equal(records[29].result, "6");
  assert.equal(records.at(-1).pending, "4");

  const edge = await replay(history(request(maximum), request(1), settle(maximum),
    request(1), settle(1), claim(maximum), start(), settle(0,1), request(maximum),
    start(), settle(0,maximum), refund(), settle(0,maximum), refund()));
  for (const i of [1,4,10]) assert.equal(edge[i].reason, "overflow");
  assert.equal(edge.at(-1).result, maximum);

  // For redeem, approval is checked on transfer after the quantity/lock guards.
  const dual = await replay(history(claim(0), request(0,5), request(1), start(), request(1,5)));
  assert.equal(dual[1].reason, side === "deposit" ? "unauthorized" : "zero");
  assert.equal(dual[4].reason, side === "deposit" ? "unauthorized" : "pendingCancellation");

  // The trusted hub is never asked to over-settle an active request.
  await assert.rejects(compare(history(request(1),settle(2)),cache), /outside EVM profile/);
}
assert.deepEqual([...faults].sort(), ["excessClaim","noCancellation","noPending","overflow",
  "pendingCancellation","selfOperator","unauthorized","zero"]);
console.log(`Centrifuge v3.3.0 matched ${calls} calls including ${rejected} reverts, plus certificate checks`);
