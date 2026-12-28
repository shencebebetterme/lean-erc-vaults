import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {certificate,checkCertificate} from "./certificate.mjs";
import {compare,difference} from "./compare.mjs";
import {max} from "./evm.mjs";

export async function replay(cache) {
  for (const name of ["quotes","execute","admin","epoch"]) {
    const t = JSON.parse(readFileSync("examples/oz-"+name+".json"));
    const report = await compare(t,cache);
    assert.ok(report.match,JSON.stringify(report.mismatch));
    const observed = report.observed;
    const proof = certificate(t,observed);
    assert.equal(proof,readFileSync("examples/proofs/"+name+".lean","utf8"),
      "saved proof differs from EVM observations for "+name);
    assert.match(checkCertificate(proof), /'ConcreteVault\.\w+\.agrees'/);
    if (name === "execute") {
      const altered = structuredClone(observed);
      altered[1].reserve = String(BigInt(altered[1].reserve)+1n);
      assert.deepEqual(difference(observed,altered),
        {path:[1,"reserve"],expected:"101",actual:"102"});
      assert.throws(()=>checkCertificate(certificate(t,altered)),err=>
        err.status === 1 && /decide|is false|reduced/.test(err.stdout));
      // Raw JSON strings can never be emitted as Lean syntax.
      assert.throws(()=>certificate({...t,wallet:"0 --"},observed));
      assert.throws(()=>certificate({...t,events:[{op:"fake",amount:"0"}]},observed));
    }
  }
  // maxWithdraw can itself revert, including after a successful donation.
  for (const overrides of [{offset:78},{offset:255},{exitBps:String(max)},
    {entryBps:String(max)},{owned:String(max)},{reserve:String(max-10n)}]) {
    const t = {mode:"oz-execute",wallet:"10",owned:"0",others:"0",reserve:"0",
      entryBps:"0",exitBps:"0",offset:0,...overrides,events:[
        {op:"donate",amount:"10"},{op:"mint",amount:"0"},{op:"deposit",amount:"0"},
        {op:"withdraw",amount:"0"},{op:"redeem",amount:"0"}
      ]};
    const report = await compare(t,cache);
    assert.ok(report.match,JSON.stringify({overrides,mismatch:report.mismatch}));
    assert.equal(report.observed[0].result,"10");
    if (!overrides.entryBps) assert.equal(report.observed[0].maxWithdraw,null);
  }
  console.log("Verified 4 EVM reports with the Lean kernel, rejected a changed balance and checked 30 word-boundary calls");
}
