// Run in the repository root after lake build and npm ci --ignore-scripts.
import {compare as compareAccrual, certificate as certifyAccrual} from "../tests/accrual/compare.mjs";
import {readFileSync,writeFileSync} from "node:fs";
import {compare as compareCancel} from "../tests/centrifuge/compare.mjs";
import {certificate as certifyCancel} from "../tests/centrifuge/certificate.mjs";
import {compare as compareMulti} from "../tests/multi/compare.mjs";
import {certificate as certifyMulti} from "../tests/multi/certificate.mjs";
import {compare} from "../tests/oz/compare.mjs";
import {certificate,checkCertificate} from "../tests/oz/certificate.mjs";

try {
  const args = process.argv.slice(2);
  const [input,flag,proof] = args;
  if (args.length !== 1 && !(args.length === 3 && flag === "--certificate" && proof.endsWith(".lean"))) {
    throw Error("usage: node scripts/compare.mjs INPUT.json [--certificate OUTPUT.lean]");
  }
  const t = JSON.parse(readFileSync(input,"utf8"));
  const [observe, certify] = t.mode === "accrual" ? [compareAccrual, certifyAccrual]
    : t.mode === "cancel" ? [compareCancel, certifyCancel]
    : t.mode === "multi" ? [compareMulti, certifyMulti] : [compare, certificate];
  const report = await observe(t);
  if (!report.match) {
    process.exitCode = 1;
  } else if (proof) {
    const text = certify(t, report.observed);
    checkCertificate(text);
    writeFileSync(proof,text,{flag:"wx",mode:0o600});
    report.certificate = proof;
  }
  if (t.mode === "accrual" && report.match) {
    const {mode, input, observed} = report;
    console.log(JSON.stringify({mode, input, observed}));
  } else console.log(JSON.stringify(report));
} catch (err) {
  const message = String(err.stdout || err.message).trim();
  console.error(JSON.stringify({error:message}));
  process.exitCode = 2;
}
