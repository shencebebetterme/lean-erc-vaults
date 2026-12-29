import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import solc from "solc-cf";

export const revision = "051718ed55e3db59ed713596441e1dc837b8d461"; // v3.3.0
const forge = "1eea5bae12ae557d589f9f0f0edae2faa47cb262";
const cache = ".centrifuge-src";
const git = (...args) => execFileSync("git", ["--git-dir=" + cache, ...args],
  {encoding: "utf8", stdio: ["ignore", "pipe", "pipe"]});

function ensure(repo, sha) {
  if (!existsSync(cache)) git("init", "--bare", "--quiet");
  try {
    git("cat-file", "-e", sha + "^{commit}");
  } catch {
    git("fetch", "-q", "--depth=1", "--no-tags", "https://github.com/" + repo + ".git", sha);
    git("update-ref", "refs/pins/" + sha, sha);
  }
}

export function compile({custody = false} = {}) {
  const fixture = custody ? "../custody/Escrow.sol" : "Environment.sol";
  assert.match(solc.version(), /^0\.8\.28\+/);
  ensure("centrifuge/protocol", revision);
  assert.equal(git("rev-parse", revision + ":lib/forge-std").trim(), forge);
  ensure("foundry-rs/forge-std", forge);
  const vault = "src/vaults/AsyncVault.sol";
  const manager = "src/vaults/AsyncRequestManager.sol";
  const input = {
    language: "Solidity",
    sources: {
      [vault]: {content: git("show", revision + ":" + vault)},
      [manager]: {content: git("show", revision + ":" + manager)},
      "Environment.sol": {content: readFileSync(new URL(fixture, import.meta.url), "utf8")}
    },
    settings: {
      optimizer: {enabled: true, runs: 1}, evmVersion: "cancun",
      metadata: {appendCBOR: false, bytecodeHash: "none"},
      outputSelection: {"*": {"*": ["abi", "evm.bytecode.object"]}}
    }
  };
  const output = JSON.parse(solc.compile(JSON.stringify(input), {
    import(path) {
      if (path === "forge-std/interfaces/IERC165.sol")
        return {contents: git("show", forge + ":src/interfaces/IERC165.sol")};
      assert.match(path, /^src\/[\w/.-]+\.sol$/);
      return {contents: git("show", revision + ":" + path)};
    }
  }));
  const errors = (output.errors ?? []).filter(e => e.severity === "error");
  assert.deepEqual(errors.map(e => e.formattedMessage), []);
  console.error(`Centrifuge ${revision} | solc ${solc.version()} | cancun`);
  return {
    contracts: {...output.contracts[vault], ...output.contracts[manager], ...output.contracts["Environment.sol"]},
    hardfork: "cancun"
  };
}
