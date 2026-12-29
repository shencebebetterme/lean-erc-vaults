// Only whitelisted constructors, canonical integer literals and booleans enter Lean.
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
const opt = (x, encode) => x === null ? "none" : "some " + encode(x);
const vector = xs => "[" + xs.map(nat).join(", ") + "]";
const entry = e => "⟨" + [nat(e.vault), nat(e.asset), nat(e.share), flag(e.supports),
  opt(e.lookup, nat), nat(e.price)].join(", ") + "⟩";
const incoming = e => ["deposit", "mint"].includes(e.op);
const faults = new Set(["unauthorized", "funds", "shares", "liquidity", "overflow"]);

function event(e) {
  assert.ok(["deposit", "mint", "withdraw", "redeem"].includes(e.op));
  return "⟨" + [nat(e.vault), "." + e.op, nat(e.amount), nat(e.caller),
    nat(e.receiver), nat(incoming(e) ? e.receiver : e.owner)].join(", ") + "⟩";
}

function frame(e, row) {
  let receipt;
  if (row.result === null) {
    assert.ok(faults.has(row.reason));
    receipt = ".reject ." + row.reason;
  } else {
    const [a, s] = [nat(row.assets), nat(row.shares)];
    assert.deepEqual([a, s], ["deposit", "withdraw"].includes(e.op)
      ? [nat(e.amount), nat(row.result)] : [nat(row.result), nat(e.amount)]);
    receipt = ".ok ⟨" + (incoming(e) ? [a,0,s,0] : [0,a,0,s]).join(", ") + "⟩";
  }
  return "⟨" + [receipt, nat(row.supply), nat(row.dust), vector(row.reserves),
    vector(row.holders), "[" + row.wallets.map(vector).join(", ") + "]"].join(", ") + "⟩";
}

export function certificate(t, data) {
  assert.equal(t.mode, "multi");
  assert.equal(t.events.length, data.steps.length);
  const funds = t.funds.map(f => "((" + nat(f.asset) + ", " + nat(f.user) + "), " + nat(f.amount) + ")");
  return `import Vault

-- Normalized observations from the local EVM fixture in tests/multi.
-- Frames carry receipt, supply, retained value, reserves, holders and wallet rows.
open Vault.Multi
namespace ConcreteVault.Multi
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def market : Market := ⟨${nat(t.share)}, ${opt(t.shareSupports, flag)}, ${nat(t.sharePrice)}, ${list(t.entries.map(entry))}, ${vector(t.users)}⟩

def funds : Seed := [${funds.join(", ")}]

def calls : List Call := ${list(t.events.map(event))}

def observed : List Frame := ${list(t.events.map((e, i) => frame(e, data.steps[i])))}

theorem registered : market.Valid := by decide +kernel
theorem agrees : (replay market funds calls).newest.reverse = observed := by decide +kernel

theorem all_balanced : ∀ f ∈ observed, Frame.Balanced market funds f := by
  rw [← agrees]
  exact every_frame registered funds calls

theorem final_values :
    let b := (replay market funds calls).book
    outside market (opening funds) = ${nat(data.outsideBefore)} ∧ outside market b = ${nat(data.outsideAfter)} ∧
    backing market b = ${nat(data.backing)} ∧ b.dust = ${nat(data.dust)} := by decide +kernel

#print axioms registered
#print axioms agrees
#print axioms all_balanced
#print axioms final_values
end ConcreteVault.Multi
`;
}
