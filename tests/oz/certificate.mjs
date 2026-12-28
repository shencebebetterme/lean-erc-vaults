// Export literals only. The kernel recomputes the report from the event list.
// No filename, input JSON fragment or arbitrary identifier is copied to Lean.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {mkdtempSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";

function nat(x) {
  assert.ok(typeof x === "string" || Number.isSafeInteger(x));
  assert.match(String(x), /^(0|[1-9][0-9]*)$/);
  return BigInt(x).toString();
}
function flag(x) {
  assert.equal(typeof x, "boolean");
  return String(x);
}
const tuple = (...xs) => "⟨" + xs.join(", ") + "⟩";
const list = xs => "[" + xs.join(",\n  ") + "]";
const opt = x => x === null ? "none" : "some " + nat(x);
const config = t => tuple(nat(t.offset), nat(t.entryBps), nat(t.exitBps));

function command(e,epoch) {
  switch (e.op) {
  case "setOperator": return ".setOperator " + flag(e.enabled);
  case "requestDeposit": return ".requestDeposit " + nat(e.assets);
  case "requestRedeem": return ".requestRedeem " + nat(e.shares);
  case "fulfillDeposit":
    return ".fulfillDeposit " + nat(epoch ? e.epoch : e.assets) + " " + nat(e.shares);
  case "fulfillRedeem":
    return ".fulfillRedeem " + nat(epoch ? e.epoch : e.shares) + " " + nat(e.assets);
  case "bumpEpoch": assert.ok(epoch); return ".bumpEpoch";
  case "deposit": return ".claimDeposit .input " + nat(e.assets);
  case "mint": return ".claimDeposit .output " + nat(e.shares);
  case "redeem": return ".claimRedeem .input " + nat(e.shares);
  case "withdraw": return ".claimRedeem .output " + nat(e.assets);
  default: throw Error("unexpected action");
  }
}

function asynchronous(e, epoch) {
  const who = e.controller ?? "alice";
  assert.ok(["alice","bob"].includes(who));
  const fields = ["." + who, command(e,epoch)];
  if (epoch) fields.reverse();
  return tuple(...fields,flag(e.viaOperator ?? false));
}

function syncEvent(e) {
  assert.ok(["deposit","mint","redeem","withdraw","donate"].includes(e.op));
  return tuple("."+e.op,nat(e.amount));
}

const account = a => tuple(nat(a.wallet),nat(a.shares),
  tuple(nat(a.pendingDeposit),nat(a.maxDeposit),nat(a.maxMint)),
  tuple(nat(a.pendingRedeem),nat(a.maxRedeem),nat(a.maxWithdraw)),flag(a.operator));

function batch(b) {
  const owned = c => nat(String(BigInt(nat(b[c+"Pending"]))+BigInt(nat(b[c+"Claimable"]))));
  return tuple(tuple(owned("alice"),owned("bob")),nat(b.output));
}

function epochLedger(s) {
  return tuple(nat(s.reserve), tuple(nat(s.alice.wallet),nat(s.bob.wallet)),
    tuple(nat(s.alice.shares),nat(s.bob.shares)), list(s.deposits.map(batch)),
    list(s.redemptions.map(batch)),tuple(flag(s.alice.operator),flag(s.bob.operator)));
}

function model(t) {
  if (t.mode === "oz-execute") return {
    invariant:"Replay.Fits r.2 ∧ r.2.assets = initial.assets",
    safety:"Replay.sync_report agrees (by unfold Replay.Fits; decide +kernel)",
    state:"Ledger", event:"(Action × Nat)", step:"(Replay.sync " + config(t) + ")",
    start:tuple(nat(t.wallet),nat(t.reserve),0,nat(t.owned),nat(t.others)), encode:syncEvent,
    ledger:s=>tuple(nat(s.wallet),nat(s.reserve),nat(s.treasury),nat(s.owned),
      nat(String(BigInt(nat(s.supply))-BigInt(nat(s.owned)))))
  };
  if (t.mode === "oz-admin") return {
    invariant:"r.2.Solvent ∧ r.2.cash = initial.cash",
    safety:"Replay.admin_report agrees (by decide +kernel)",
    state:"Admin.State", event:"Admin.Event", step:"Admin.execute",
    start:tuple(nat(t.reserve),"{ wallet := "+nat(t.alice)+" }","{ wallet := "+nat(t.bob)+" }"),
    encode:e=>asynchronous(e,false),ledger:s=>tuple(nat(s.reserve),account(s.alice),account(s.bob))
  };
  assert.equal(t.mode,"oz-epoch");
  return {
    invariant:"r.2.Safe ∧ r.2.cash = initial.cash",
    safety:"Replay.epoch_report agrees (by unfold Epoch.State.Safe; decide +kernel)",
    state:"Epoch.State", event:"Epoch.Event", step:"Epoch.execute",
    start:"{ reserve := "+nat(t.reserve)+", wallets := "+tuple(nat(t.alice),nat(t.bob))+" }",
    encode:e=>asynchronous(e,true),ledger:epochLedger
  };
}

export function certificate(t,data) {
  const header = `import Vault
open Vault.OZ
namespace ConcreteVault
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

`;
  let body;
  if (t.mode === "oz-quotes") {
    const methods = ["convertToShares","convertToAssets","previewDeposit","previewMint",
      "previewWithdraw","previewRedeem"];
    body = `-- Results in the order specified by Replay.views.
def observed : List (Option Nat) := ${list(methods.map(k=>opt(data[k])))}

theorem agrees :
    Replay.views ${config(t)} ${tuple(nat(t.assets),nat(t.shares))} ${nat(t.a)} ${nat(t.s)}
      = observed := by decide +kernel
`;
  } else {
    const m = model(t);
    body = `def initial : ${m.state} := ${m.start}

def events : List ${m.event} := ${list(t.events.map(m.encode))}

def observed : List (Option Nat × ${m.state}) := ${list(data.map(
    s=>tuple(opt(s.result),m.ledger(s))))}

theorem agrees :
    Replay.records ${m.step} initial events = observed := by decide +kernel

theorem final_state :
    observed.foldl (fun _ r => r.2) initial =
      events.foldl (fun s e => (${m.step} s e).2) initial :=
  Replay.final_eq agrees

theorem every_step : ∀ r ∈ observed, ${m.invariant} :=
  ${m.safety}

#print axioms every_step
`;
  }
  return header + body + "\n#print axioms agrees\nend ConcreteVault\n";
}

export function checkCertificate(text) {
  const dir = mkdtempSync(join(tmpdir(),"vault-proof-"));
  try {
    const file = join(dir,"ConcreteVault.lean");
    writeFileSync(file,text);
    return execFileSync("lake",["env","lean","-DwarningAsError=true",file],
      {encoding:"utf8",stdio:["ignore","pipe","pipe"]});
  } finally {
    rmSync(dir,{recursive:true,force:true});
  }
}
