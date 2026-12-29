import assert from "node:assert/strict";
import {encodeBytes32String, solidityPacked, toBeHex, zeroPadBytes} from "ethers";
import {compile as upstream} from "../centrifuge/compile.mjs";
import {compile, max, other, sandbox, treasury, user} from "../oz/evm.mjs";
import {release} from "../oz/extract.mjs";

const pool = 1, assetId = 1, shareClass = toBeHex(1, 16);
const owner = other, receiver = treasury;
let artifacts;

async function setup(fault) {
  if (!artifacts) {
    const base = upstream({custody:true});
    const tokens = compile("Custody.sol", release, base.hardfork);
    artifacts = {...base, contracts:{...base.contracts, ...tokens.contracts}};
  }
  const deploy = await sandbox(artifacts);
  const asset = await deploy("ERC20Mock");
  const share = await deploy("CustodyShare");
  const escrow = await deploy("Escrow", asset.address, share.address, fault);
  const manager = await deploy("AsyncRequestManager", escrow.address, user);
  const vault = await deploy("AsyncVault", pool, shareClass, asset.address, share.address, escrow.address, manager.address);
  await escrow.call("link", [vault.address, manager.address]);
  await share.call("link", [vault.address]);
  for (const name of ["spoke", "spokeRegistry"]) {
    await manager.call("file", [encodeBytes32String(name), escrow.address]);
  }
  await manager.call("rely", [vault.address]);
  await vault.call("rely", [manager.address]);
  for (const iface of ["0x8bf840e3", "0xe76cffc7"]) {
    assert.equal(await vault.read("supportsInterface", iface), "true");
  }
  await asset.call("mint", [owner, 1000]);
  await asset.call("approve", [vault.address, max], owner);
  await share.call("mint", [escrow.address, 2000]);
  assert.equal(await vault.read("convertToShares", 1), "2");
  return {asset, share, escrow, manager, vault};
}

async function observe({asset, share, escrow, vault}) {
  return {
    pending: await vault.read("pendingDepositRequest", 0, owner),
    ready: await vault.read("claimableDepositRequest", 0, owner),
    refund: await vault.read("claimableCancelDepositRequest", 0, owner),
    locked: (await vault.read("pendingCancelDepositRequest", 0, owner)) === "true",
    maxMint: await vault.read("maxMint", owner),
    ownerAssets: await asset.read("balanceOf", owner),
    escrowAssets: await asset.read("balanceOf", escrow.address),
    receiverAssets: await asset.read("balanceOf", receiver),
    escrowShares: await share.read("balanceOf", escrow.address),
    receiverShares: await share.read("balanceOf", receiver),
    assetSupply: await asset.read("totalSupply"),
    shareSupply: await share.read("totalSupply")
  };
}

async function send({manager, vault}, action) {
  const invoke = (name, args) => vault.call(name, args, owner, true, true);
  switch (action.op) {
    case "request": return invoke("requestDeposit", [action.amount, owner, owner]);
    case "cancel": return invoke("cancelDepositRequest", [0, owner]);
    case "settle": {
      const payload = solidityPacked(["uint8","bytes32","uint128","uint128","uint128"],
        [4, zeroPadBytes(owner, 32), action.filled, 2n * BigInt(action.filled), action.cancelled]);
      return manager.call("callback", [pool, shareClass, assetId, payload], user, true, true);
    }
    case "claim": return invoke("deposit(uint256,address,address)", [action.amount, receiver, owner]);
    case "refund": return invoke("claimCancelDepositRequest", [0, receiver, owner]);
    default: throw Error("unsupported custody action");
  }
}

export async function capture(actions, fault = false) {
  const contracts = await setup(fault);
  const initial = await observe(contracts);
  const steps = [];
  let previous = initial;
  for (const action of actions) {
    if (action.op === "settle") {
      assert.ok(BigInt(action.filled) + BigInt(action.cancelled) <= BigInt(previous.pending),
        "fixture never sends a callback beyond pending deposits");
    }
    const tx = await send(contracts, action);
    const after = await observe(contracts);
    if (tx.error) assert.deepEqual(after, previous);
    steps.push({action, success:!tx.error, call:tx.raw, after});
    previous = after;
  }
  return {mode:"custody-evm", initial, steps};
}

export const request = n => ({op:"request", amount:String(n)});
export const settle = (n, k = 0) => ({op:"settle", filled:String(n), cancelled:String(k)});
export const claim = n => ({op:"claim", amount:String(n)});
export const cancel = {op:"cancel"}, refund = {op:"refund"};

export function schedule(late = 10) {
  // Two posts at ID zero. The second settlement divides 30 pending assets
  // between a late fill and an immediate refund while the lock is active.
  return [request(70), request(30), settle(30), cancel, request(5), claim(12),
    settle(late, 30-late), refund, refund, claim(37), cancel, settle(0,40),
    request(15), refund, claim(18+late), settle(7), cancel, settle(4,4),
    claim(11), refund, request(890)];
}
