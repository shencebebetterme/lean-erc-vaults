import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { id } from "ethers";
import { compile, development, lean, other, setupAsync, user } from "./evm.mjs";

// Development snapshot. This strategy is absent from the v5.7.0 release.
const selector = sig => id(sig).slice(0,10);
const actors = {alice:user,bob:other};
const peer = a => a === user ? other : user;

function histories() {
  const example = JSON.parse(readFileSync("examples/oz-admin.json"));
  const cases = [example];
  const mk = (op, controller, fields = {}) => ({op, controller, ...fields});
  const op = (name, fields) => mk(name, "alice", fields);
  const delegated = {viaOperator:true};
  cases.push({...example, events:[
    op("requestDeposit",{assets:"1",...delegated}),
    op("setOperator",{enabled:true}),
    op("requestDeposit",{assets:"7",...delegated}),
    op("requestDeposit",{assets:"3"}),
    op("deposit",{assets:"10"}), // no claim before fulfillment
    op("fulfillDeposit",{assets:"11",shares:"9"}),
    op("fulfillDeposit",{assets:"10",shares:"7"}),
    op("deposit",{assets:"4",...delegated}),
    op("setOperator",{enabled:false}),
    op("deposit",{assets:"6",...delegated}),
    op("deposit",{assets:"6"}),
    op("mint",{shares:"1"}), // drained
    op("requestRedeem",{shares:"7",...delegated}),
    op("requestRedeem",{shares:"7"}),
    op("fulfillRedeem",{shares:"7",assets:"10"}),
    op("redeem",{shares:"6"}),
    op("redeem",{shares:"1"}),
    op("withdraw",{assets:"1"})
  ]});
  // Zero-sided and residual pairs must follow the full-claim branch.
  cases.push({...example, events:[
    op("requestDeposit",{assets:"10"}),
    op("fulfillDeposit",{assets:"10",shares:"0"}),
    op("mint",{shares:"0"}),
    op("fulfillDeposit",{assets:"0",shares:"5"}),
    op("deposit",{assets:"0"}),
    op("requestRedeem",{shares:"5"}),
    op("fulfillRedeem",{shares:"5",assets:"0"}),
    op("withdraw",{assets:"0"}),
    op("fulfillRedeem",{shares:"0",assets:"10"}),
    op("redeem",{shares:"0"})
  ]});
  let seed = 0x7540;
  const next = () => (seed = (1664525 * seed + 1013904223) >>> 0);
  // Mixed traces deliberately include rejected actions and interleaved controllers.
  for (let trial = 0; trial < 6; trial++) {
    const events = [];
    for (const controller of Object.keys(actors)) {
      events.push(mk("requestDeposit",controller,{assets:"300"}),
        mk("fulfillDeposit",controller,{assets:"150",shares:"120"}),
        mk("deposit",controller,{assets:"100"}),
        mk("requestRedeem",controller,{shares:"50"}),
        mk("fulfillRedeem",controller,{shares:"40",assets:"60"}));
    }
    for (let i=0; i<64; i++) {
      const controller = next() < 2**31 ? "alice" : "bob";
      const name = ["requestDeposit","requestRedeem","fulfillDeposit","fulfillRedeem",
        "deposit","mint","withdraw","redeem","setOperator"][next()%9];
      const event = mk(name,controller);
      if (name === "setOperator") event.enabled = next() < 2**31;
      else {
        if (["requestDeposit","deposit","withdraw","fulfillDeposit","fulfillRedeem"].includes(name))
          event.assets = String(next()%41);
        if (["requestRedeem","mint","redeem","fulfillDeposit","fulfillRedeem"].includes(name))
          event.shares = String(next()%41);
        if (!name.startsWith("fulfill")) event.viaOperator = next()%4 === 0;
      }
      events.push(event);
    }
    cases.push({mode:"oz-admin",reserve:"50",alice:"500",bob:"500",events});
  }
  return cases;
}

async function account(asset, vault, who) {
  const read = name => vault.read(name,who);
  const request = name => vault.read(name,0,who);
  const a = {
    wallet:await asset.read("balanceOf",who), shares:await read("balanceOf"),
    operator:await vault.read("isOperator",who,peer(who)) === "true",
    pendingDeposit:await request("pendingDepositRequest"),
    pendingRedeem:await request("pendingRedeemRequest"),
    maxDeposit:await read("maxDeposit"), maxMint:await read("maxMint"),
    maxWithdraw:await read("maxWithdraw"), maxRedeem:await read("maxRedeem")
  };
  assert.equal(a.maxDeposit, await request("claimableDepositRequest"));
  assert.equal(a.maxRedeem, await request("claimableRedeemRequest"));
  return a;
}

async function execute(vault,e) {
  const who = actors[e.controller];
  const from = e.viaOperator ? peer(who) : who;
  const a = e.assets, s = e.shares;
  const [method,args] = {
    setOperator:["setOperator",[peer(who),e.enabled]],
    requestDeposit:["requestDeposit",[a,who,who]],
    requestRedeem:["requestRedeem",[s,who,who]],
    fulfillDeposit:["fulfillDeposit",[a,s,who]],
    fulfillRedeem:["fulfillRedeem",[s,a,who]],
    deposit:["deposit(uint256,address,address)",[a,who,who]],
    mint:["mint(uint256,address,address)",[s,who,who]],
    withdraw:["withdraw",[a,who,who]],
    redeem:["redeem",[s,who,who]]
  }[e.op];
  const {result,events,error} = await vault.call(method,args,from,true);
  if (result === null) return {result,error};
  const name = {requestDeposit:"DepositRequest", requestRedeem:"RedeemRequest",
    fulfillDeposit:"DepositClaimable", fulfillRedeem:"RedeemClaimable"}[e.op];
  if (name) {
    const log = events.find(log => log.name === name);
    assert.ok(log, name);
    assert.equal(log.args.requestId, 0n);
    assert.equal(log.args.controller.toLowerCase(), who);
    if (a != null) assert.equal(String(log.args.assets),a);
    if (s != null) assert.equal(String(log.args.shares),s);
  }
  if (e.op === "setOperator") {
    assert.equal(result, "true");
    return {result:"1"};
  }
  return {result:result === "ok" ? "0" : result};
}

export async function observeAdmin(artifacts,t) {
  const {asset,vault} = await setupAsync(artifacts,"AdminVault",t);
  const data = [], errors = {};
  // Documented implementation choice for self-operators. Separate from ordinary delegation.
  assert.equal((await vault.call("setOperator",[user,true],user,true)).error,
    selector("ERC7540InvalidSelfOperator(address)"));
  for (const method of ["previewDeposit","previewMint","previewWithdraw","previewRedeem"]) {
    const side = ["previewDeposit","previewMint"].includes(method) ? "Deposit" : "Redeem";
    assert.equal((await vault.call(method,[1],user,true)).error,selector("ERC7540Async"+side+"()"));
  }
  for (const [k,e] of t.events.entries()) {
    const {result,error} = await execute(vault,e);
    if (result === null) errors[k] = error;
    const got = {result, alice:await account(asset,vault,user), bob:await account(asset,vault,other),
      reserve:await asset.read("balanceOf",vault.address)};
    for (const name of ["totalSupply","totalAssets","totalPendingDepositAssets",
                        "totalPendingRedeemShares","outstanding"]) got[name] = await vault.read(name);
    data.push(got);
  }
  return {data,errors};
}

export async function admin() {
  const artifacts = compile("Admin.sol",development,"osaka");
  const traces = histories();
  const expected = lean(traces);
  let count = 0, rejected = 0;
  const successes = new Set();
  for (const [i,t] of traces.entries()) {
    const {data,errors:failures} = await observeAdmin(artifacts,t);
    for (const [k,got] of data.entries()) {
      const e = t.events[k], error = failures[k], result = got.result;
      if (result === null) rejected++;
      else successes.add(e.op);
      if (i === 0 && k === 7) assert.equal(error,selector("ERC7540InsufficientAssets()"));
      assert.deepEqual(got,expected[i][k],JSON.stringify({i,k,e,error}));
      count++;
    }
  }
  assert.equal(successes.size,9);
  assert.ok(rejected > 0);
  console.log(`ERC7540 Admin: ${count} transitions, including ${rejected} reverts across ${traces.length} traces`);
  return artifacts;
}
