import assert from "node:assert/strict";
import { id } from "ethers";
import { difference } from "../oz/compare.mjs";
import { compile, lean, max, sandbox } from "../oz/evm.mjs";
import { release } from "../oz/extract.mjs";

// Synthetic addresses in a different range from the deployment account.
const who = x => "0x90" + x.toString(16).padStart(38, "0");
const faults = new Map(["Funds", "Overflow", "Unauthorized", "Shares", "Liquidity"]
  .map(name => [id(name + "()").slice(0, 10), name.toLowerCase()]));

async function supports(contract, iid) {
  for (const code of ["0x01ffc9a7", iid]) {
    assert.equal(await contract.read("supportsInterface", code), "true");
  }
  assert.equal(await contract.read("supportsInterface", "0xffffffff"), "false");
}

async function setup(t, artifacts) {
  const deploy = await sandbox(artifacts);
  const share = await deploy("CommonShare");
  const addresses = {[t.share]: share.address};
  for (const user of t.users) addresses[user] = who(user);
  const assets = new Map(), entries = new Map();
  await supports(share, "0xf815c03d");
  for (const e of t.entries) {
    const asset = await deploy("ERC20Mock");
    const vault = await deploy("Entry", asset.address, share.address, e.price, t.sharePrice);
    addresses[e.asset] = asset.address;
    addresses[e.vault] = vault.address;
    assets.set(e.asset, asset);
    entries.set(e.vault, vault);
    const tx = await share.call("link", [asset.address, vault.address]);
    assert.equal(tx.events.length, 1);
    assert.equal(tx.events[0].name, "VaultUpdate");
    assert.equal(tx.events[0].args.asset.toLowerCase(), asset.address);
    assert.equal(tx.events[0].args.vault.toLowerCase(), vault.address);
    await supports(vault, "0x2f0a18c5");
    assert.equal((await vault.read("asset")).toLowerCase(), asset.address);
    assert.equal((await vault.read("share")).toLowerCase(), share.address);
    assert.equal((await share.read("vault", asset.address)).toLowerCase(), vault.address);
    for (const u of t.users) await asset.call("approve", [vault.address, max], who(u));
  }
  for (const f of t.funds) await assets.get(f.asset).call("mint", [who(f.user), f.amount]);
  assert.equal(new Set(Object.values(addresses)).size, Object.keys(addresses).length);
  return {share, addresses, assets, entries};
}

// Recover totals from ERC-20 reads, without folding Lean receipts or quoting a price on entry.
async function balances(t, {share, assets, entries}) {
  const supply = await share.read("totalSupply");
  const holders = [], wallets = [], reserves = [];
  let backing = 0n, outside = 0n, counted = 0n;
  for (const u of t.users) {
    const n = await share.read("balanceOf", who(u));
    holders.push(n);
    counted += BigInt(n);
  }
  assert.equal(counted, BigInt(supply));
  outside += counted * BigInt(t.sharePrice);
  for (const e of t.entries) {
    const asset = assets.get(e.asset), vault = entries.get(e.vault);
    const reserve = await vault.read("totalAssets");
    assert.equal(reserve, await asset.read("balanceOf", vault.address));
    reserves.push(reserve);
    backing += BigInt(reserve) * BigInt(e.price);
    const row = [];
    let total = BigInt(reserve);
    for (const u of t.users) {
      const n = await asset.read("balanceOf", who(u));
      row.push(n);
      outside += BigInt(n) * BigInt(e.price);
      total += BigInt(n);
    }
    assert.equal(total, BigInt(await asset.read("totalSupply")));
    wallets.push(row);
  }
  const dust = backing - BigInt(supply) * BigInt(t.sharePrice);
  assert.ok(dust >= 0n);
  return {outside:String(outside), backing:String(backing),
    frame:{supply, holders, reserves, wallets, dust:String(dust)}};
}

async function dispatch(t, {entries}, e) {
  const incoming = e.op === "deposit" || e.op === "mint";
  const vault = entries.get(e.vault);
  const args = [e.amount, who(e.receiver)];
  if (!incoming) args.push(who(e.owner));
  const method = "preview" + e.op[0].toUpperCase() + e.op.slice(1);
  const preview = await vault.read(method, e.amount);
  const p = BigInt(t.entries.find(x => x.vault === e.vault).price);
  const u = BigInt(t.sharePrice), n = BigInt(e.amount);
  assert.equal(await vault.read("convertToShares", e.amount), String(n * p / u));
  assert.equal(await vault.read("convertToAssets", e.amount), String(n * u / p));
  const tx = await vault.call(e.op, args, who(e.caller), true, true);
  const {result, raw} = tx;
  if (result === null) {
    assert.ok(faults.has(tx.error), tx.error);
    return {raw, status:{result, reason:faults.get(tx.error)}};
  }
  assert.equal(result, preview);
  assert.equal(tx.events.length, 1);
  const log = tx.events[0];
  assert.equal(log.name, incoming ? "Deposit" : "Withdraw");
  assert.equal(log.args.sender.toLowerCase(), who(e.caller));
  assert.equal(log.args.owner.toLowerCase(), who(incoming ? e.receiver : e.owner));
  if (!incoming) assert.equal(log.args.receiver.toLowerCase(), who(e.receiver));
  const assets = String(log.args.assets), shares = String(log.args.shares);
  assert.deepEqual([assets, shares],
    ["deposit","withdraw"].includes(e.op) ? [e.amount,result] : [result,e.amount]);
  return {raw, status:{result, assets, shares}};
}

export async function compare(t, cache = new Map()) {
  assert.equal(t.mode, "multi");
  const [expected] = lean([t]);  // Reject malformed descriptors before any deployment.
  const file = "../multi/Multi.sol";
  if (!cache.has(file)) cache.set(file, compile(file, release));
  const env = await setup(t, cache.get(file));
  const steps = [], calls = [];
  let state = await balances(t, env);
  const outsideBefore = state.outside;
  for (const e of t.events) {
    const {raw, status} = await dispatch(t, env, e);
    const next = await balances(t, env);
    if (status.result === null) assert.deepEqual(next, state);
    assert.ok(BigInt(next.frame.dust) >= BigInt(state.frame.dust));
    assert.equal(BigInt(next.frame.dust) + BigInt(next.outside), BigInt(outsideBefore));
    state = next;
    steps.push({...status, ...state.frame});
    calls.push(raw);
  }
  const observed = {steps, outsideBefore, outsideAfter:state.outside,
    backing:state.backing, dust:state.frame.dust};
  const mismatch = difference(expected, observed);
  return {match:!mismatch, mode:"multi-trace", request:t, fixture:"CommonShare + Entry", openzeppelin:release,
    hardfork:"prague", mismatch, addresses:env.addresses, calls, observed};
}
