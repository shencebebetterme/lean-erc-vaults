import assert from "node:assert/strict";
import { id } from "ethers";
import { difference } from "../oz/compare.mjs";
import { compile, lean, max, sandbox, treasury, user } from "../oz/evm.mjs";
import { release } from "../oz/extract.mjs";

let artifacts;

async function snapshot(v, asset) {
  const row = {
    time: await v.read("last"), totalAssets: await v.read("totalAssets"),
    totalSupply: await v.read("totalSupply"), mark: await v.read("mark"),
    income: await v.read("income"), losses: await v.read("losses"),
    management: await v.read("management"), performance: await v.read("performance"),
    treasury: await asset.read("balanceOf", treasury)
  };
  assert.equal(row.totalAssets, await asset.read("balanceOf", v.address));
  assert.equal(row.totalSupply, await v.read("balanceOf", user));
  assert.equal(await asset.read("balanceOf", user), "0");
  assert.equal(BigInt(await asset.read("totalSupply")), BigInt(row.totalAssets) + BigInt(row.treasury));
  return row;
}

export async function compare(input) {
  assert.equal(input.mode, "accrual");
  const [expected] = lean([input]);
  artifacts ??= compile("Accrual.sol", release);
  const deploy = await sandbox(artifacts);
  const asset = await deploy("ERC20Mock");
  const v = await deploy("AccrualVault", asset.address, treasury, input.time, input.assets,
    input.interestBps, input.managementBps, input.performanceBps);
  assert.equal((await v.read("asset")).toLowerCase(), asset.address);
  assert.equal((await v.read("recipient")).toLowerCase(), treasury);
  for (const key of ["interestBps", "managementBps", "performanceBps"])
    assert.equal(await v.read(key), input[key]);
  await asset.call("mint", [user, input.assets]);
  await asset.call("approve", [v.address, max]);
  const deposit = await v.call("deposit", [input.assets, user], user, false, true);
  assert.equal(deposit.result, input.assets);
  let state = await snapshot(v, asset);
  assert.deepEqual(state, {time:input.time, totalAssets:input.assets, totalSupply:input.assets,
    mark:input.assets, income:"0", losses:"0", management:"0", performance:"0", treasury:"0"});
  const observed = [], calls = [];
  for (const t of input.ticks) {
    const tx = await v.call("checkpoint", [t.time, t.loss], user, true, true);
    const next = await snapshot(v, asset);
    if (tx.error) {
      assert.equal(tx.revertData, id("InvalidCheckpoint()").slice(0, 10));
      assert.deepEqual(next, state);
    }
    calls.push(tx.raw);
    observed.push({accepted:!tx.error, ...next});
    state = next;
  }
  const trace = {mode:"accrual-evm", input, observed, deposit:deposit.raw, calls};
  let mismatch = difference(expected, observed);
  if (!mismatch) {
    // The second pass checks the bytes and logs as well as all getter snapshots.
    try {
      assert.deepEqual(lean([trace]), [{checked:input.ticks.length}]);
    } catch (err) {
      if (err.status !== 1) throw err;
      mismatch = JSON.parse(err.stdout);
    }
  }
  return {trace, match:!mismatch, mismatch};
}
