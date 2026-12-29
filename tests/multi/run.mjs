import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { checkCertificate } from "../oz/certificate.mjs";
import { lean } from "../oz/evm.mjs";
import { certificate } from "./certificate.mjs";
import { compare } from "./compare.mjs";

const cache = new Map(), faults = new Set(), successful = new Set();
const read = path => JSON.parse(readFileSync(path, "utf8"));
const sample = read("examples/multi.json");
let calls = 0, rejected = 0;
async function replay(t) {
  const report = await compare(t, cache);
  assert.ok(report.match, JSON.stringify(report.mismatch));
  const rows = report.observed.steps;
  assert.equal(rows.length, t.events.length);
  const errors = rows.filter(r => r.result === null);
  assert.deepEqual(lean([report]), [{checked:rows.length, reverted:errors.length,
    share:report.addresses[t.share], dust:report.observed.dust}]);
  for (const row of errors) faults.add(row.reason);
  for (const [i, row] of rows.entries()) {
    if (row.result !== null) successful.add(t.events[i].op);
  }
  calls += rows.length;
  rejected += errors.length;
  return report;
}

const report = await replay(sample);
assert.deepEqual(report, read("examples/multi.evm.json"));
const proof = certificate(sample, report.observed);
assert.equal(proof, readFileSync("examples/proofs/multi.lean", "utf8"));
assert.match(checkCertificate(proof), /ConcreteVault.Multi.all_balanced/);
const changed = structuredClone(report.observed);
changed.steps[0].holders[1] = "9";
assert.throws(() => checkCertificate(certificate(sample, changed)),
  err => err.status === 1 && /decide|is false|reduced/.test(err.stdout));
changed.steps[0].holders[1] = "8\nend ConcreteVault.Multi";
assert.throws(() => certificate(sample, changed), assert.AssertionError);

const maximum = String(2n**128n-1n);
const call = (op, vault, amount, caller, receiver=caller, owner=caller) => {
  const c = {op, vault, amount:String(amount), caller, receiver};
  return ["withdraw","redeem"].includes(op) ? {...c,owner} : c;
};
const extreme = await replay({...sample, sharePrice:"1",
  entries:sample.entries.map(e => ({...e,price:maximum})),
  funds:sample.funds.map(f => ({...f,amount:maximum})),
  events:[call("deposit",101,maximum,1), call("deposit",102,maximum,2),
    call("redeem",101,maximum,1,2), call("withdraw",101,1,1,2)]});
assert.equal(extreme.observed.steps[1].reason, "overflow");

const ops = ["deposit","mint","withdraw","redeem"];
const entries = [...sample.entries, {vault:103,asset:13,price:"7",share:900,supports:true,lookup:103}];
const users = [2**32-1, 2, 1];
const funds = users.flatMap(user => entries.map(e => ({user, asset:e.asset, amount:"100"})));
let seed = 7575;
const pick = xs => {
  seed = (1664525*seed + 1013904223) >>> 0;
  return xs[Math.floor(seed / 2**32 * xs.length)];
};
const events = ops.map(op => call(op,101,0,1));
for (let i = 0; i < 96; i++) {
  const caller = pick(users);
  events.push(call(pick(ops), pick(entries).vault, pick([1,3,7,8,12,50]),
    caller, pick(users), i % 5 ? caller : pick(users)));
}
await replay({...sample, users, entries, funds, events});
assert.deepEqual([...faults].sort(), ["funds","liquidity","overflow","shares","unauthorized"]);
assert.deepEqual([...successful].sort(), ops.slice().sort());
console.log(`ERC-7575 matched ${calls} EVM calls including ${rejected} reverts, raw ABI logs and the kernel certificate`);
