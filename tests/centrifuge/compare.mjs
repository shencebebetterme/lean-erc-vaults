import assert from "node:assert/strict";
import {encodeBytes32String, id, solidityPacked, toBeHex, zeroPadBytes} from "ethers";
import {difference} from "../oz/compare.mjs";
import {lean, sandbox, user} from "../oz/evm.mjs";
import {compile, revision} from "./compile.mjs";

const shareClass = toBeHex(1, 16);
const account = label => toBeHex(2n ** 32n + BigInt(label), 20);
const title = side => side === "deposit" ? "Deposit" : "Redeem";
const selector = name => id(name + "()").slice(0,10);
const errors = new Map([
  ["CannotSetSelfAsOperator", "selfOperator"],
  ["InvalidController", "unauthorized"], ["InvalidOwner", "unauthorized"],
  ["NoShareAllowance", "unauthorized"], ["ZeroAmountNotAllowed", "zero"],
  ["CancellationIsPending", "pendingCancellation"],
  ["ExceedsMaxDeposit", "excessClaim"], ["ExceedsMaxRedeem", "excessClaim"]
].map(([name, reason]) => [selector(name), reason]));

async function setup(artifacts) {
  const deploy = await sandbox(artifacts);
  const env = await deploy("Environment");
  const manager = await deploy("AsyncRequestManager", env.address, user);
  const vault = await deploy("AsyncVault", 1, shareClass, env.address, env.address, env.address, manager.address);
  await env.call("link", [vault.address]);
  for (const name of ["spoke", "spokeRegistry"]) {
    await manager.call("file", [encodeBytes32String(name), env.address]);
  }
  await manager.call("rely", [vault.address]);
  await vault.call("rely", [manager.address]);
  for (const iface of ["0x8bf840e3", "0xe76cffc7"]) {
    assert.equal(await vault.read("supportsInterface", iface), "true");
  }
  return {env, manager, vault};
}

async function row(vault, side, who) {
  const method = title(side) + "Request";
  async function read(prefix) {
    const name = prefix + method;
    const outsider = await vault.read(name, 0, who);
    if (prefix.endsWith("Cancel")) {
      assert.equal((await vault.call(name, [0, who], who)).result, outsider);
    }
    return outsider;
  }
  return {
    pending: await read("pending"),
    claimable: await read("claimable"),
    pendingCancel: await read("pendingCancel") === "true",
    claimableCancel: await read("claimableCancel")
  };
}

async function dispatch({vault, manager}, e) {
  const who = account(e.controller);
  const label = title(e.side);
  if (e.op === "setOperator") {
    return vault.call("setOperator", [account(e.operator), e.enabled], who, true);
  }
  if (e.op === "settle") {
    // The fixture is the trusted hub. It only submits funded callbacks.
    const pending = BigInt(await vault.read("pending" + label + "Request", 0, who));
    if (pending > 0n && BigInt(e.filled) + BigInt(e.cancelled) > pending)
      throw Error("outside EVM profile: settlement exceeds pending input");
    const callback = solidityPacked(["uint8","bytes32","uint128","uint128","uint128"],
      [e.side === "deposit" ? 4 : 5, zeroPadBytes(who, 32), e.filled, e.filled, e.cancelled]);
    return manager.call("callback", [1, shareClass, 1, callback], user, true);
  }
  const call = (method, args) => vault.call(method, args, account(e.caller), true);
  switch (e.op) {
  case "request": return call("request" + label, [e.amount, who, who]);
  case "cancel": return call("cancel" + label + "Request", [0, who]);
  case "claim": return call(e.side + "(uint256,address,address)", [e.amount, account(e.receiver), who]);
  case "claimCancel": return call("claimCancel" + label + "Request", [0, account(e.receiver), who]);
  default: throw Error("unexpected operation");
  }
}

function receipt(tx, after) {
  if (tx.result !== null) return {result: ["ok", "true"].includes(tx.result) ? "0" : tx.result};
  let reason = errors.get(tx.error);
  if (tx.error === selector("NoPendingRequest")) {
    reason = after.pending === "0" ? "noPending" : "noCancellation";
  }
  if (tx.revertData === "0x4e487b71" + toBeHex(0x11, 32).slice(2)) reason = "overflow";
  if (!reason) throw Error("unexpected EVM revert " + tx.error);
  return {result: null, reason};
}

function checkEvents(e, tx) {
  if (tx.result === null || !["cancel", "claimCancel"].includes(e.op)) return;
  const expected = e.op === "cancel" ? "Request" : "Claim";
  const [log] = tx.events;
  assert.equal(tx.events.length, 1);
  assert.equal(log.name, "Cancel" + title(e.side) + expected);
  assert.equal(log.args.controller.toLowerCase(), account(e.controller));
  assert.equal(log.args.requestId, 0n);
  assert.equal(log.args.sender.toLowerCase(), account(e.caller));
  if (e.op === "claimCancel") {
    assert.equal(log.args.receiver.toLowerCase(), account(e.receiver));
    assert.equal(log.args[4].toString(), tx.result);
  }
}

export async function compare(t, cache = new Map()) {
  assert.equal(t.mode, "cancel");
  const [expected] = lean([t]);
  if (!cache.has(revision)) cache.set(revision, compile());
  const envs = await setup(cache.get(revision));
  const {env, vault} = envs;
  const observed = [], reverts = [];
  // Re-read all participating controller/side pairs, even those not yet used.
  const controllers = new Set(t.events.map(e => e.controller));
  const rows = new Map(), approvals = new Map();
  for (const controller of controllers) {
    for (const side of ["deposit", "redeem"]) {
      rows.set([controller, side].join("/"), {
        pending:"0", claimable:"0", pendingCancel:false, claimableCancel:"0"
      });
    }
  }
  let assets = 0n, shares = 0n;
  for (const [i,e] of t.events.entries()) {
    const tx = await dispatch(envs, e);
    checkEvents(e, tx);
    let after = {};
    for (const controller of controllers) {
      for (const side of ["deposit", "redeem"]) {
        const key = [controller, side].join("/");
        const current = await row(vault, side, account(controller));
        const touched = controller === e.controller && side === e.side;
        if (touched) after = current;
        if (touched && tx.result !== null) rows.set(key, current);
        else assert.deepEqual(current, rows.get(key), `step ${i} changed ${key}`);
      }
    }
    const status = receipt(tx, after);
    if (tx.result === null) reverts.push({index:i, selector:tx.error});
    if (e.op === "setOperator") {
      const key = [e.controller, e.operator].join("/");
      const enabled = tx.result === null ? approvals.get(key)?.enabled ?? false : e.enabled;
      approvals.set(key, {controller:e.controller, operator:e.operator, enabled});
    }
    for (const {controller, operator, enabled} of approvals.values()) {
      assert.equal(await vault.read("isOperator", account(controller), account(operator)), String(enabled));
    }
    observed.push({...status, ...after});
    // No transfer on submission/settlement. Claims pay either input or output to the stated receiver.
    const paid = BigInt(status.result ?? "0");
    if (paid > 0n) {
      assert.ok(e.op === "claim" || e.op === "claimCancel");
      assert.equal((await env.read("lastReceiver")).toLowerCase(), account(e.receiver));
      if ((e.side === "deposit") === (e.op === "claimCancel")) assets += paid;
      else shares += paid;
    }
    assert.equal(await env.read("assetsPaid"), assets.toString());
    assert.equal(await env.read("sharesPaid"), shares.toString());
  }
  const mismatch = difference(expected.steps, observed);
  return {mode:t.mode, fixture:"AsyncVault + AsyncRequestManager", revision, hardfork:"cancun",
    match:!mismatch, mismatch, reverts, observed};
}
