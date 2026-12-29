import assert from "node:assert/strict";
import { id } from "ethers";
import { difference } from "../oz/compare.mjs";
import { compile, lean, max, sandbox, treasury, user } from "../oz/evm.mjs";
import { release } from "../oz/extract.mjs";

let artifacts;
export async function compare(input) {
  assert.equal(input.mode, "accrual");
  const [expected] = lean([input]);
  artifacts ??= compile("Accrual.sol", release);
  const deploy = await sandbox(artifacts);
  const asset = await deploy("ERC20Mock");
  const v = await deploy("AccrualVault", asset.address, treasury, input.time, input.assets,
    input.interestBps, input.managementBps, input.performanceBps);
  await asset.call("mint", [user, input.assets]);
  await asset.call("approve", [v.address, max]);
  assert.equal(await v.read("deposit", input.assets, user), input.assets);
  assert.equal(await v.read("totalAssets"), input.assets);
  const observed = [];
  for (const t of input.ticks) {
    const tx = await v.call("checkpoint", [t.time, t.loss], user, true);
    if (tx.error) assert.equal(tx.error, id("InvalidCheckpoint()").slice(0, 10));
    observed.push({
      accepted: !tx.error, time: await v.read("last"),
      totalAssets: await v.read("totalAssets"), totalSupply: await v.read("totalSupply"),
      mark: await v.read("mark"), income: await v.read("income"), losses: await v.read("losses"),
      management: await v.read("management"), performance: await v.read("performance"),
      treasury: await asset.read("balanceOf", treasury)
    });
  }
  const mismatch = difference(expected, observed);
  return {mode:"accrual-trace", input, observed, match:!mismatch, mismatch};
}

// Only booleans and validated canonical unsigned literals enter generated Lean.
const nat = x => {
  assert.equal(typeof x, "string");
  assert.match(x, /^(0|[1-9][0-9]*)$/);
  return BigInt(x).toString();
};
const list = xs => "[\n  " + xs.join(",\n  ") + "]";
export function certificate(t, rows) {
  const frames = rows.map(row => {
    assert.equal(typeof row.accepted, "boolean");
    const b = [row.time, row.totalAssets, row.mark, row.income, row.losses,
      row.management, row.performance].map(nat).join(", ");
    return `((${row.accepted}, ⟨${b}⟩), ${nat(row.totalSupply)}, ${nat(row.treasury)})`;
  });
  return `import Vault.Accrual.Ledger

-- Normalized EVM observations, including supply and treasury balance.
open Vault.Accrual
namespace ConcreteVault.Accrual
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def rates : Rates := ⟨${nat(t.interestBps)}, ${nat(t.managementBps)}, ${nat(t.performanceBps)}⟩
def capital : Nat := ${nat(t.assets)}
def initial := start ${nat(t.time)} capital
def ticks : List Tick := ${list(t.ticks.map(x => "⟨" + nat(x.time) + ", " + nat(x.loss) + "⟩"))}

def observed : List (Frame × Nat × Nat) := ${list(frames)}

theorem agrees :
    (replay rates initial ticks).map (fun f =>
      (f, capital, f.2.management + f.2.performance)) = observed := by decide +kernel

theorem accounted : ∀ row ∈ observed, Balanced capital row.1.2 := by
  rw [← agrees]
  intro row h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
  apply every_frame (r := rates) (by decide +kernel) (b := initial) _ ticks f hf
  simp [Balanced, initial, start]

#print axioms agrees
#print axioms accounted
end ConcreteVault.Accrual
`;
}
