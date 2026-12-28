// The command and the regression suites share the same Solidity adapters.
import {isDeepStrictEqual} from "node:util";
import {compile, development, lean} from "./evm.mjs";
import {release} from "./extract.mjs";
import {observeAdmin} from "./admin.mjs";
import {observeEpoch} from "./epoch.mjs";
import {observeSync,observeQuotes} from "./sync.mjs";

function profile(t) {
  switch (t?.mode) {
  case "oz-quotes":
  case "oz-execute":
    return ["Sync.sol",release,"prague",t.mode === "oz-execute" ? observeSync : observeQuotes];
  case "oz-admin": return ["Admin.sol",development,"osaka",observeAdmin];
  case "oz-epoch": return ["Epoch.sol",development,"osaka",observeEpoch];
  default: throw Error("expected oz-quotes, oz-execute, oz-admin or oz-epoch");
  }
}

// Report the first differing leaf, preserving the event index in the path.
export function difference(expected,actual,path=[]) {
  if (isDeepStrictEqual(expected,actual)) return null;
  if (expected && actual && typeof expected === "object" && typeof actual === "object" &&
    Array.isArray(expected) === Array.isArray(actual)) {
    const keys = new Set([...Object.keys(expected),...Object.keys(actual)]);
    for (const k of keys) {
      const field = difference(expected[k],actual[k],[...path, Array.isArray(actual) ? Number(k) : k]);
      if (field) return field;
    }
  }
  return {path,expected,actual};
}

export async function compare(t, cache=new Map()) {
  const [file,revision,hardfork,observe] = profile(t);
  const [expected] = lean([t]);
  if (!cache.has(file)) cache.set(file,compile(file,revision,hardfork));
  const plain = t.entryBps === "0" && t.exitBps === "0";
  const fixture = file === "Sync.sol" ? (plain ? "PlainVault" : "FeeVault")
    : file === "Epoch.sol" ? "EpochVault" : "AdminVault";
  const {data,errors} = await observe(cache.get(file),t,plain);
  const mismatch = difference(expected,data);
  return {match:!mismatch,mode:t.mode,fixture,revision,hardfork,mismatch,reverts:errors,observed:data};
}
