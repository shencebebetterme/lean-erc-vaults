import assert from "node:assert/strict";
import {writeFileSync} from "node:fs";
import {capture, schedule} from "./compare.mjs";

const files = process.argv.slice(2);
assert.equal(files.length, 3, "usage: node tests/custody/capture.mjs GOOD.json LATE.json DOUBLE.json");
const runs = [[schedule(), false], [schedule(18), false], [schedule(), true]];
for (const [i, [actions, fault]] of runs.entries()) {
  const trace = await capture(actions, fault);
  writeFileSync(files[i], JSON.stringify(trace, null, 2) + "\n", {flag:"wx"});
}
