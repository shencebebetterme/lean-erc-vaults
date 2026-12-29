import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {readFileSync} from "node:fs";
import {id} from "ethers";
import {lean} from "../oz/evm.mjs";
import {capture, cancel, claim, refund, request, schedule, settle} from "./compare.mjs";

let calls = 0, reverts = 0, matched = 0;
const selectors = new Set();
const save = ["custody", "custody-late-fill", "custody-double-refund"];

// Compare the Lean result against actual return data and balances. In
// particular a fresh request cannot account for a missing earlier refund.
async function replay(actions, fixture) {
  const trace = await capture(actions);
  if (fixture) assert.equal(JSON.stringify(trace, null, 2) + "\n", fixture);
  const [report] = lean([trace]);
  let posted = 0n, filled = 0n, cancelled = 0n, shares = 0n, refunds = 0n;
  let rejected = 0, logs = 0;
  for (const {action, success, call, after} of trace.steps) {
    logs += call.logs.length;
    if (!success) {
      selectors.add(call.returnData);
      rejected++;
    } else {
      switch (action.op) {
        case "request": posted += BigInt(action.amount); break;
        case "settle":
          filled += BigInt(action.filled);
          cancelled += BigInt(action.cancelled);
          break;
        case "claim":
          assert.equal(BigInt(call.returnData), BigInt(action.amount) * 2n);
          shares += BigInt(call.returnData);
          break;
        case "refund":
          assert.equal(BigInt(call.returnData), cancelled - refunds);
          refunds += BigInt(call.returnData);
          break;
      }
    }
    assert.equal(BigInt(after.pending), posted - filled - cancelled);
    assert.equal(BigInt(after.refund), cancelled - refunds);
    assert.equal(BigInt(after.ready) * 2n, 2n * filled - shares);
    assert.equal(BigInt(after.receiverAssets), refunds);
    assert.equal(BigInt(after.receiverShares), shares);
    assert.equal(BigInt(after.escrowAssets), posted - refunds);
    assert.equal(BigInt(after.escrowShares), 2000n - shares);
    assert.equal(BigInt(after.ownerAssets), 1000n - posted);
  }
  assert.deepEqual(report, {valid:true, checked:actions.length, prefixes:actions.length+1,
    logs, reverts:rejected, posted:String(posted), filled:String(filled),
    refunds:String(refunds), shares:String(shares)});
  calls += actions.length;
  reverts += rejected;
  matched++;
  return trace;
}

const example = i => readFileSync("examples/" + save[i] + ".evm.json", "utf8");
const good = await replay(schedule(), example(0));
await replay(schedule(18), example(1));

// A real second transfer by the test escrow. The manager's return data,
// success status, vault logs, claimable balances and total supply all agree.
const faulty = await capture(schedule(), true);
assert.equal(JSON.stringify(faulty, null, 2) + "\n", example(2));
for (const [i, f] of faulty.steps.entries()) {
  const g = good.steps[i];
  assert.deepEqual(f.action, g.action);
  assert.equal(f.success, g.success);
  const {logs, ...invocation} = f.call;
  const {logs:expected, ...baseline} = g.call;
  assert.deepEqual(invocation, baseline);
  assert.deepEqual(logs, i === 7 ? [expected[0], ...expected] : expected);
  const extra = i < 7 ? 0n : 20n;
  assert.deepEqual(f.after, {...g.after,
    escrowAssets:String(BigInt(g.after.escrowAssets) - extra),
    receiverAssets:String(BigInt(g.after.receiverAssets) + extra)});
}
const negative = spawnSync(".lake/build/bin/vault", [], {input:JSON.stringify(faulty), encoding:"utf8"});
assert.equal(negative.status, 1);
assert.deepEqual(JSON.parse(negative.stdout), {valid:false, mismatch:7, part:"refund transfer mismatch",
  actual:{logs:3, receiverAssets:"40"}, expected:{logs:2, receiverAssets:"20"}});

// Callback share amounts cross the unaligned word boundary at asset 128.
// Include a funding failure during cancellation, where the wallet check wins.
const max = 2n ** 64n - 1n;
await replay([cancel, settle(0), request(0), claim(0), refund, request(max), claim(max),
  request(1000), settle(0,1), settle(128), cancel, request(1), settle(513,30),
  claim(641), refund, settle(0,329), refund, claim(0), request(1)]);
await replay([request(1000), cancel, settle(1000), claim(999), claim(1), claim(1), refund]);
await replay([request(8), cancel, settle(0,8), request(3), cancel, settle(1,2), refund, refund, claim(1)]);
await assert.rejects(capture([request(1), settle(1,1)]), /beyond pending/);

// Six histories with four cancellation cycles each. Leave claim and refund
// debt outstanding across fresh requests and drain it in the following cycle.
let seed = 749;
const draw = bound => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed % bound;
};
for (let i = 0; i < 6; i++) {
  const events = [];
  let carried = 0;
  for (let j = 0; j < 4; j++) {
    const first = 8 + draw(48), late = 1 + draw(20), now = 1 + draw(25), tail = 1 + draw(40);
    const front = draw(first + 1), lastFill = draw(tail + 1);
    const leave = j === 3 ? 0 : draw(lastFill + 1);
    events.push(request(first), request(late + now + tail), settle(first), claim(front + carried),
      cancel, request(1), settle(late,now), claim(first - front), cancel, refund, refund,
      settle(lastFill,tail-lastFill), claim(late), claim(lastFill - leave), claim(leave + 1), cancel);
    carried = leave;
  }
  await replay(events);
}

assert.deepEqual(selectors, new Set(["ZeroAmountNotAllowed", "CancellationIsPending",
  "InsufficientBalance", "ExceedsMaxDeposit", "NoPendingRequest"].map(n => id(n+"()").slice(0,10))));
console.log(`Custody matched ${matched} EVM histories, ${calls} calls, ${reverts} reverts, ` +
  `plus a rejected ${faulty.steps.length}-call double-refund recording`);
