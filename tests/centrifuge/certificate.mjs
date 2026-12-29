// Only whitelisted constructors and canonical numeric/boolean literals can reach Lean.
import assert from "node:assert/strict";

const list = xs => xs.length ? "[\n  " + xs.join(",\n  ") + "]" : "[]";
const nat = x => {
  assert.ok(typeof x === "string" || Number.isSafeInteger(x));
  assert.match(String(x), /^(0|[1-9][0-9]*)$/);
  return BigInt(x).toString();
};
const flag = x => {
  assert.equal(typeof x, "boolean");
  return String(x);
};
const faults = new Set(["selfOperator", "unauthorized", "zero", "overflow",
  "pendingCancellation", "noPending", "noCancellation", "excessSettlement", "excessClaim"]);

function event(e) {
  const c = nat(e.controller);
  if (e.op === "setOperator") return `.setOperator ${c} ${nat(e.operator)} ${flag(e.enabled)}`;
  assert.ok(["deposit", "redeem"].includes(e.side));
  let cmd;
  switch (e.op) {
  case "request": cmd = `.request ${nat(e.caller)} ${nat(e.amount)}`; break;
  case "cancel": cmd = `.cancel ${nat(e.caller)}`; break;
  case "settle": cmd = `.settle ${nat(e.filled)} ${nat(e.cancelled)}`; break;
  case "claim": cmd = `.claim ${nat(e.caller)} ${nat(e.receiver)} ${nat(e.amount)}`; break;
  case "claimCancel": cmd = `.claimCancel ${nat(e.caller)} ${nat(e.receiver)}`; break;
  default: throw Error("unexpected cancellation event");
  }
  return `.act ⟨${c}, .${e.side}⟩ (${cmd})`;
}

function frame(e, data) {
  const row = e.op === "setOperator" ? "none" :
    `some ⟨${nat(data.pending)}, ${nat(data.claimable)}, ${nat(data.claimableCancel)}, ${flag(data.pendingCancel)}⟩`;
  if (data.result === null) assert.ok(faults.has(data.reason));
  const status = data.result === null ? ".reject ." + data.reason : ".ok " + nat(data.result);
  return `⟨${event(e)}, ${status}, ${row}⟩`;
}

export function certificate(t, data) {
  assert.equal(t.mode, "cancel");
  assert.equal(t.id, "0");
  assert.equal(data.length, t.events.length);
  return `import Vault

-- Local Centrifuge EVM observations, normalized as described in docs/cancellation.md.
-- Each optional row lists pending, claimable, claimableCancel and pendingCancel.
open Vault.Cancel
namespace ConcreteVault.Cancellation
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def events : List Event := ${list(t.events.map(event))}

def observed : List Frame := ${list(t.events.map((e, i) => frame(e, data[i])))}

theorem agrees : (replay events).newest.reverse = observed := by decide +kernel

theorem every_key (k : Key) :
    Safe ((replay events).book.get k) (observed.reverse.foldr (record k) {}) := by
  rw [← agrees, List.reverse_reverse]
  exact trace_safe k events

#print axioms agrees
#print axioms every_key
end ConcreteVault.Cancellation
`;
}
