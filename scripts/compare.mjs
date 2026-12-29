// Run in the repository root after lake build and npm ci --ignore-scripts.
import {compare as compareAccrual} from "../tests/accrual/compare.mjs";
import {execFileSync} from "node:child_process";
import {mkdtempSync,readFileSync,rmSync,writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {compare as compareCancel} from "../tests/centrifuge/compare.mjs";
import {certificate as certifyCancel} from "../tests/centrifuge/certificate.mjs";
import {compare as compareMulti} from "../tests/multi/compare.mjs";
import {certificate as certifyMulti} from "../tests/multi/certificate.mjs";
import {compare} from "../tests/oz/compare.mjs";
import {certificate,checkCertificate} from "../tests/oz/certificate.mjs";

async function accrual(input, t, proof) {
  // Validate the original source before deploying with JSON.parse's values.
  // Print exactly the bytes bound to the certificate.
  execFileSync(".lake/build/bin/vault", [input], {maxBuffer:32 << 20});
  const report = await compareAccrual(t);
  if (!report.match) {
    console.log(JSON.stringify(report));
    process.exitCode = 1;
    return;
  }
  const bytes = JSON.stringify(report.trace, null, 2) + "\n";
  if (proof) {
    const dir = mkdtempSync(join(tmpdir(), "vault-accrual-"));
    try {
      const trace = join(dir, "trace.json");
      writeFileSync(trace, bytes);
      execFileSync("python3", ["scripts/verify_accrual.py", "--write", "--", input, trace, proof],
        {stdio:["ignore","pipe","pipe"]});
    } finally {
      rmSync(dir, {recursive:true, force:true});
    }
  }
  process.stdout.write(bytes);
}

async function main() {
  const args = process.argv.slice(2);
  const [input,flag,proof] = args;
  if (args.length !== 1 && !(args.length === 3 && flag === "--certificate" && proof.endsWith(".lean"))) {
    throw Error("usage: node scripts/compare.mjs INPUT.json [--certificate OUTPUT.lean]");
  }
  const t = JSON.parse(readFileSync(input,"utf8"));
  if (t.mode === "accrual") return accrual(input, t, proof);
  const [observe, certify] = t.mode === "cancel" ? [compareCancel, certifyCancel]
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
  console.log(JSON.stringify(report));
}

try {
  await main();
} catch (err) {
  const message = String(err.stdout || "").trim() || String(err.stderr || "").trim() || err.message;
  console.error(JSON.stringify({error:message}));
  process.exitCode = 2;
}
