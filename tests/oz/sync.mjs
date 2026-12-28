import assert from "node:assert/strict";
import { compile, lean, max, other, sandbox, treasury, user } from "./evm.mjs";

import { checkExtraction, release } from "./extract.mjs";
const configs = [
  [0, 0n, 0n], [0, 100n, 333n], [3, 1n, 0n], [6, 0n, 10000n],
  [18, 12345n, 7n], [77, 0n, 1n], [78, 0n, 0n], [0, max, max]
].map(([offset, entry, exit]) => ({offset, entryBps:String(entry), exitBps:String(exit)}));

async function setup(artifacts, config, plain = false) {
  const deploy = await sandbox(artifacts);
  const asset = await deploy("ERC20Mock");
  const {offset, entryBps, exitBps} = config;
  const vault = plain ? await deploy("PlainVault", asset.address, offset)
    : await deploy("FeeVault", asset.address, offset, entryBps, exitBps, treasury);
  return {asset, vault};
}

function* snapshots() {
  // One single-limb case, a true 512-bit product, overflows before and after division.
  const reserves = [[0n, 0n], [0n, 1n], [1n, 0n], [109n, 99n], [12n, 94n],
    [2n**200n, 2n**201n], [max-1n, max-2n], [max, 0n], [0n, max]];
  const amounts = [0n, 1n, 2n, 99n, 101n, 10001n, 2n**180n, max-1n, max];
  for (const [idx, c] of configs.entries()) {
    for (const [assets, shares] of reserves) {
      yield {plain:idx === 0, rows:amounts.map(x => ({
        mode:"oz-quotes", ...c, assets:String(assets), shares:String(shares),
        a:String(x), s:String(x)
      }))};
    }
  }
}

async function quotes(vault,j) {
  const args = {
    convertToShares:j.a, convertToAssets:j.s, previewDeposit:j.a,
    previewMint:j.s, previewWithdraw:j.a, previewRedeem:j.s
  };
  const data = {}, errors = {};
  for (const [method,n] of Object.entries(args)) {
    const {result,error} = await vault.call(method,[n],user,true);
    if (result === null) {
      assert.equal(error,"0x4e487b71","expected Solidity panic");
      errors[method] = error;
    }
    data[method] = result;
  }
  return {data,errors};
}

async function seed(artifacts, j, plain) {
  const {vault,asset} = await setup(artifacts,j,plain);
  await asset.call("mint",[vault.address,j.assets]);
  await vault.call("seed",[user,j.shares]);
  return vault;
}

export async function observeQuotes(artifacts, t, plain) {
  return quotes(await seed(artifacts,t,plain),t);
}

async function views(artifacts) {
  const groups = [...snapshots()];
  const expected = lean(groups.flatMap(g => g.rows));
  let i = 0, reverts = 0;
  for (const {plain,rows} of groups) {
    const vault = await seed(artifacts,rows[0],plain);
    for (const j of rows) {
      const {data,errors} = await quotes(vault,j);
      reverts += Object.keys(errors).length;
      assert.deepEqual(data,expected[i++],JSON.stringify(j));
    }
  }
  assert.ok(reverts > 0 && reverts < i*6);
  console.log(`ERC4626: ${i*6} view calls, including ${reverts} arithmetic reverts`);
}

function histories() {
  const cases = configs.slice(0,5).map((config, index) => {
    let seed = 7540 + index;
    const next = () => (seed = (1664525 * seed + 1013904223) >>> 0);
    const events = [];
    const action = (op, amount) => events.push({op,amount:String(amount)});
    action("deposit", 101);
    action("donate", 1);
    action("mint", 11);
    action("withdraw", 1);
    action("redeem", 20);
    action("withdraw", max);
    action("redeem", max);
    action("mint", max);
    action("deposit", max);
    for (const op of ["deposit","mint","withdraw","redeem"]) action(op, 0);
    for (let i = 0; i < 96; i++) {
      const op = ["deposit","mint","withdraw","redeem","donate"][next()%5];
      const scale = ["mint","redeem"].includes(op) ? 10n ** BigInt(config.offset) : 1n;
      action(op, scale * BigInt(next()%197) + BigInt(next()%3));
    }
    return {mode:"oz-execute", ...config, wallet:"100000", reserve:"109", owned:"75",
      others:"24", events};
  });
  // Gross 102 -> 100 to the user, only 1 to treasury. One unit of fee-rounding dust.
  cases.push({mode:"oz-execute", offset:0, entryBps:"0", exitBps:"100", wallet:"0",
    reserve:"203", owned:"1", others:"0", events:[{op:"redeem", amount:"1"}]});
  return cases;
}

export async function observeSync(artifacts, t, plain) {
  const data = [], errors = {};
  const {asset,vault} = await setup(artifacts, t, plain);
  await asset.call("mint", [user, t.wallet]);
  await asset.call("mint", [vault.address, t.reserve]);
  await asset.call("approve", [vault.address, max]);
  await vault.call("seed", [user, t.owned]);
  await vault.call("seed", [other, t.others]);
  for (const [k, {op,amount}] of t.events.entries()) {
    const entry = op === "deposit" || op === "mint";
    const label = JSON.stringify({k,op,amount});
    const receipt = op === "donate"
      ? await asset.call("transfer",[vault.address, amount], user, true)
      : await vault.call(op, entry ? [amount,user] : [amount,user,user], user, true);
    if (receipt.result === null) {
      errors[k] = receipt.error;
    } else if (op !== "donate") {
      const logs = receipt.events.filter(e => e.name === (entry ? "Deposit" : "Withdraw"));
      assert.equal(logs.length, 1, label);
      const [assets, shares] = op === "deposit" || op === "withdraw"
        ? [amount,receipt.result] : [receipt.result,amount];
      assert.equal(String(logs[0].args.assets), assets, label);
      assert.equal(String(logs[0].args.shares), shares, label);
    }
    const got = {
      result:op === "donate" && receipt.result !== null ? amount : receipt.result,
      wallet:await asset.read("balanceOf",user),
      reserve:await vault.read("totalAssets"),
      treasury:await asset.read("balanceOf",treasury),
      supply:await vault.read("totalSupply"),
      owned:await vault.read("balanceOf",user),
      maxWithdraw:(await vault.call("maxWithdraw",[user],user,true)).result
    };
    assert.equal(await vault.read("maxRedeem",user), got.owned, label);
    assert.equal(await vault.read("balanceOf",other), t.others, label);
    assert.equal(await asset.read("balanceOf",vault.address), got.reserve, label);
    data.push(got);
  }
  return {data,errors};
}

async function movements(artifacts) {
  const traces = histories();
  const expected = lean(traces);
  let count = 0, rejected = 0;
  const hit = new Set();
  let spans = 0, closed = 0;
  for (const [i, t] of traces.entries()) {
    const {data,errors} = await observeSync(artifacts,t,i === 0);
    rejected += Object.keys(errors).length;
    const snapshots = [{wallet:t.wallet,reserve:t.reserve,owned:t.owned,treasury:"0",
      supply:String(BigInt(t.owned)+BigInt(t.others))}];
    const units = s => BigInt(s.supply) + 10n**BigInt(t.offset);
    const principal = s => BigInt(s.reserve) + 1n;
    for (const [k,got] of data.entries()) {
      const {op,amount} = t.events[k];
      const label = JSON.stringify({i,k,op,amount});
      if (op !== "donate" && got.result !== null) hit.add(op);
      assert.deepEqual(got,expected[i][k],label);
      // Check the trace theorems independently on every subhistory of EVM observations.
      for (const s of snapshots) {
        assert.ok(principal(s)*units(got) <= principal(got)*units(s), label);
        assert.ok(BigInt(s.treasury) <= BigInt(got.treasury), label);
        if (BigInt(s.owned) <= BigInt(got.owned)) {
          assert.ok(BigInt(got.wallet) <= BigInt(s.wallet), label);
          closed++;
        }
        spans++;
      }
      snapshots.push(got);
      count++;
    }
  }
  assert.ok(closed > 0 && closed < spans);
  console.log(`ERC4626: ${spans} rate comparisons, ${closed} wallet bounds`);
  assert.equal(hit.size,4);
  assert.ok(rejected > 0);
  console.log(`ERC4626: ${count} state transitions, including ${rejected} reverts`);
}

export async function sync() {
  const artifacts = compile("Sync.sol",release);
  checkExtraction(artifacts.sources);
  await views(artifacts);
  await movements(artifacts);
  return artifacts;
}
