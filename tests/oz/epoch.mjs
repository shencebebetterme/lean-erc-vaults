import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {id} from "ethers";
import {compile, lean, max, other, sandbox, user} from "./evm.mjs";

const revision = "2b7bc6f0a0e919d94291716647d6df32204ed40e";
const actors = {alice:user, bob:other};
const peer = who => who === user ? other : user;
const bump = {op:"bumpEpoch"};
const request = (controller, x) => ({op:"requestDeposit",controller,assets:String(x)});
const redeem = (controller, x) => ({op:"requestRedeem",controller,shares:String(x)});
const fill = (i,y) => ({op:"fulfillDeposit",epoch:String(i),shares:String(y)});
const settle = (i,y) => ({op:"fulfillRedeem",epoch:String(i),assets:String(y)});
const claim = (op, controller, x) => ({
  op,controller,[op === "mint" || op === "redeem" ? "shares" : "assets"]:String(x)
});
const trace = events => ({mode:"oz-epoch",alice:"200",bob:"200",reserve:"20",events});

function histories() {
  const cases = [JSON.parse(readFileSync("examples/oz-epoch.json"))];
  // Epoch 1 blocks Alice but Bob can consume his epoch 2 claim.
  cases.push(trace([
    request("alice",7), request("alice",3), fill(1,10), bump,
    request("alice",6), request("bob",12), bump, fill(2,15),
    claim("deposit","alice",1), claim("deposit","bob",6),
    fill(0,1), fill(3,1), fill(1,0), fill(1,7), fill(1,7),
    claim("deposit","alice",12), claim("mint","alice",3),
    claim("deposit","bob",6), redeem("bob",5), bump,
    redeem("bob",2), bump, settle(4,4), claim("withdraw","bob",2),
    settle(3,0), settle(3,200), settle(3,10), settle(3,10),
    claim("withdraw","bob",11), claim("redeem","bob",1)
  ]));
  // First quota rounds to zero. A positive mint must advance across this row.
  cases.push(trace([
    request("alice",1),request("bob",9),bump,request("alice",2),bump,
    fill(1,1),fill(2,7),claim("mint","alice",0),claim("mint","alice",4),
    claim("deposit","bob",9),claim("deposit","alice",1),
    redeem("alice",1),redeem("bob",1),bump,settle(3,1),
    claim("redeem","alice",1),claim("redeem","bob",1)
  ]));
  // Exhaust Alice's side, try to refill the old ID, and give her a new
  // position in a later epoch. Bob still owns part of the original ID.
  cases.push(trace([
    request("alice",7),request("bob",6),bump,fill(1,0),fill(1,0),
    claim("deposit","alice",1),fill(1,17),claim("mint","alice",9),
    fill(1,30),request("alice",5),redeem("alice",9),redeem("bob",0),
    claim("deposit","bob",6),redeem("bob",4),bump,settle(2,0),
    claim("redeem","alice",1),settle(2,16),claim("redeem","alice",9),
    settle(2,17),fill(2,13),claim("deposit","alice",5),redeem("alice",7),
    bump,settle(3,8),claim("withdraw","bob",5),claim("redeem","alice",7),
    settle(2,10),fill(1,1),settle(3,8)
  ]));
  const delegated = e => ({...e,viaOperator:true});
  const grant = enabled => ({op:"setOperator",controller:"alice",enabled});
  cases.push(trace([
    request("alice",0),delegated(redeem("alice",0)),
    delegated(request("alice",1)),grant(true),delegated(request("alice",15)),
    bump,fill(1,33),delegated(claim("mint","alice",17)),grant(false),
    delegated(claim("deposit","alice",1)),claim("deposit","alice",7),
    grant(true),delegated(redeem("alice",25)),bump,settle(2,26),
    delegated(claim("redeem","alice",10)),delegated(claim("withdraw","alice",16))
  ]));
  // 32 memberships, aggregate into the last slot, reject a 33rd, release and reuse.
  const full = [];
  for (let i=1; i<=32; i++) {
    full.push(request("alice",1));
    if (i < 32) full.push(bump);
  }
  full.push(request("alice",2),bump,request("alice",1),request("alice",0),
    request("bob",1),fill(2,1),claim("deposit","alice",1),fill(1,1),
    claim("deposit","alice",1),request("alice",1));
  cases.push(trace(full));
  const red = [request("bob",99),bump,fill(1,99),claim("deposit","bob",99)];
  for (let i=2; i<=33; i++) {
    red.push(redeem("bob",1));
    if (i < 33) red.push(bump);
  }
  red.push(redeem("bob",1),bump,redeem("bob",1),redeem("bob",0),
    settle(3,1),claim("withdraw","bob",1),settle(2,1),
    claim("redeem","bob",1),redeem("bob",1));
  cases.push(trace(red));
  const wide = (1n<<128n)-1n;
  cases.push({...trace([
    request("alice",wide),request("bob",wide),bump,fill(1,wide),
    claim("deposit","alice",wide),claim("mint","bob",wide/2n),
    redeem("alice",wide/2n),bump,settle(2,wide),claim("withdraw","alice",wide-1n)
  ]),alice:String(wide),bob:String(wide)});
  // Exercise both claim directions, both controllers and different non-integral rates.
  for (const [a,b,y] of [[3,7,2],[5,6,17],[9,1,99],[99,45,18],[40,30,70]]) {
    const events = [request("alice",a),request("bob",b),bump,
      request("bob",a),request("alice",b),bump,fill(2,y+1),fill(1,y)];
    for (const c of ["alice","bob"]) {
      events.push(claim("deposit",c,1),claim("mint",c,1),claim("mint",c,2),
        claim("deposit",c,Math.floor((a+b)/2)),redeem(c,1),redeem(c,2));
    }
    events.push(bump,settle(3,5),claim("redeem","alice",1),
      claim("withdraw","bob",1),claim("withdraw","alice",2),claim("redeem","bob",1));
    cases.push(trace(events));
  }
  // Deterministic mixed histories with early/duplicate fulfillment and failed claims.
  let seed = 7540;
  const next = max => ((seed = (Math.imul(1664525,seed)+1013904223)>>>0)>>>8) % max;
  for (let i=0; i<5; i++) {
    const events = [request("alice",70), request("bob",40), bump, fill(1,95),
      claim("deposit","alice",60), claim("mint","bob",31), redeem("alice",25),
      redeem("bob",15),bump,settle(2,55)];
    let epoch = 3;
    for (let j=0; j<40; j++) {
      const x = next(21), c = next(2) ? "alice" : "bob", action = next(11);
      if (action === 0) { events.push(bump); epoch++; }
      else if (action <= 2) events.push(request(c,x));
      else if (action <= 4) events.push(redeem(c,x));
      else if (action === 5) events.push(fill(epoch-1,x));
      else if (action === 6) events.push(settle(epoch-1,x));
      else events.push(claim(["deposit","mint","withdraw","redeem"][action-7],c,x));
    }
    cases.push(trace(events));
  }
  return cases;
}

async function execute(vault, e) {
  const who = actors[e.controller] ?? user;
  const [method,args] = {
    bumpEpoch:["bumpEpoch",[]],
    setOperator:["setOperator",[peer(who),e.enabled]],
    requestDeposit:["requestDeposit",[e.assets,who,who]],
    requestRedeem:["requestRedeem",[e.shares,who,who]],
    fulfillDeposit:["fulfillDeposit",[e.epoch,e.shares]],
    fulfillRedeem:["fulfillRedeem",[e.epoch,e.assets]],
    deposit:["deposit(uint256,address,address)",[e.assets,who,who]],
    mint:["mint(uint256,address,address)",[e.shares,who,who]],
    withdraw:["withdraw",[e.assets,who,who]],
    redeem:["redeem",[e.shares,who,who]]
  }[e.op];
  const {result, events, error} = await vault.call(method,args,e.viaOperator ? peer(who) : who,true);
  if (result === null) return {result,error};
  if (e.op.startsWith("request")) {
    const log = events.find(log => log.name === e.op.slice(7) + "Request");
    assert.equal(String(log.args.requestId),result);
    assert.equal(log.args.controller.toLowerCase(),who);
    assert.ok(BigInt(result) > 0n);
  }
  if (e.op.startsWith("fulfill")) {
    const name = "ERC7540Epoch" + e.op.slice(7) + "Fulfilled";
    const log = events.find(log => log.name === name);
    if ((e.assets ?? e.shares) === "0") assert.equal(log,undefined);
    else {
      assert.equal(String(log.args.epochId),e.epoch);
      assert.equal(String(log.args[e.assets ? "totalAssets" : "totalShares"]),e.assets ?? e.shares);
    }
  }
  return {result:result === "ok" ? "0" : result === "true" ? "1" : result};
}

async function account(asset,vault,who) {
  const ids = async key => (await vault.read(key,who,0,(1n<<64n)-1n)).split(",").filter(Boolean);
  const row = {wallet:await asset.read("balanceOf",who), shares:await vault.read("balanceOf",who),
    operator:await vault.read("isOperator",who,peer(who)) === "true",
    depositEpochs:await ids("depositEpochs"), redeemEpochs:await ids("redeemEpochs")};
  for (const k of ["maxDeposit","maxMint","maxRedeem","maxWithdraw"]) row[k] = await vault.read(k,who);
  return row;
}

function batch([input,output,alicePending,bobPending,aliceClaimable,bobClaimable]) {
  return {input,output,alicePending,bobPending,aliceClaimable,bobClaimable};
}

async function inspect(asset,vault,result) {
  const got = {result,epoch:await vault.read("currentDepositEpoch"),
    alice:await account(asset,vault,user),bob:await account(asset,vault,other),
    reserve:await asset.read("balanceOf",vault.address),deposits:[],redemptions:[]};
  assert.equal(got.epoch, await vault.read("currentRedeemEpoch"));
  for (const k of ["totalAssets","totalSupply","totalPendingDepositAssets",
                   "totalPendingRedeemShares","outstanding"]) got[k] = await vault.read(k);
  for (let i=1; i<=Number(got.epoch); i++) {
    const values = (await vault.read("rows",i,user,other)).split(",");
    assert.equal(values.length,12);
    got.deposits.push(batch(values));
    got.redemptions.push(batch(values.slice(6)));
  }
  return got;
}

// Assert the conclusions of trace_tracks directly on contract observations
// for every subhistory that starts with a closed ID. Only a successful,
// positive fulfillment of this direction and ID can change a pending row.
function checkLifecycle(events, states) {
  const owned = (b, c) => BigInt(b[c+"Pending"]) + BigInt(b[c+"Claimable"]);
  let comparisons = 0;
  for (const [start, first] of states.entries()) {
    for (const [side,operation] of [["deposits","fulfillDeposit"],["redemptions","fulfillRedeem"]]) {
      for (let i=0; i+1<first[side].length; i++) {
        const b = first[side][i];
        let funded = 0n;
        for (let end=start+1; end<states.length; end++) {
          const e = events[end];
          const u = states[end][side][i];
          assert.ok(i+1 < states[end][side].length);
          if (states[end].result !== null && e.op === operation && e.epoch === String(i+1)) {
            const y = BigInt(e.shares ?? e.assets);
            if (y > 0n) {
              assert.equal(funded,0n);
              assert.equal(b.output,"0");
              assert.ok(BigInt(b.input) > 0n);
              funded = y;
            }
          }
          const pool = BigInt(b.output) + funded;
          if (pool === 0n) assert.deepEqual(u,b);
          assert.ok(BigInt(u.output) <= pool);
          assert.ok(pool * BigInt(u.input) <= BigInt(u.output) * BigInt(b.input));
          for (const c of ["alice","bob"]) assert.ok(owned(u,c) <= owned(b,c));
          comparisons++;
        }
      }
    }
  }
  return comparisons;
}

export async function epoch() {
  const artifacts = compile("Epoch.sol",revision,"osaka");
  const cases = histories();
  const expected = lean(cases);
  let count = 0, rejected = 0, comparisons = 0;
  const successes = new Set(), errors = new Set();
  for (const [i,t] of cases.entries()) {
    const deploy = await sandbox(artifacts);
    const asset = await deploy("ERC20Mock");
    const vault = await deploy("EpochVault",asset.address);
    await asset.call("mint",[vault.address,t.reserve]);
    for (const [name,who] of Object.entries(actors)) {
      await asset.call("mint",[who,t[name]]);
      await asset.call("approve",[vault.address,max],who);
    }
    const states = [];
    for (const [k,e] of t.events.entries()) {
      const {result,error} = await execute(vault,e);
      if (result === null) { rejected++; errors.add(error); }
      else successes.add(e.op);
      const got = await inspect(asset,vault,result);
      assert.deepEqual(got,expected[i][k],JSON.stringify({i,k,e,error}));
      states.push(got);
      count++;
    }
    comparisons += checkLifecycle(t.events, states);
  }
  assert.equal(successes.size,10);
  for (const sig of ["ERC7540EpochDepositTooEarly(uint256)","ERC7540EpochDepositEmptyEpoch(uint256)",
    "ERC7540EpochDepositAlreadyFulfilled(uint256)","ERC7540EpochDepositQueueLimitExceeded(address)",
    "ERC7540EpochRedeemQueueLimitExceeded(address)", "ERC7540InsufficientAssets()"]) assert.ok(errors.has(id(sig).slice(0,10)),sig);
  console.log(`ERC7540 Epoch: ${count} transitions, including ${rejected} reverts across ${cases.length} traces, ${comparisons} closed-ID subhistories`);
}
