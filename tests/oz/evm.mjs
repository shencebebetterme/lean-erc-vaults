import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import { Common, Mainnet } from "@ethereumjs/common";
import { createEVM } from "@ethereumjs/evm";
import { createAddressFromString } from "@ethereumjs/util";
import { Interface, concat, getBytes, hexlify } from "ethers";
import solc from "solc";

const repo = "https://github.com/OpenZeppelin/openzeppelin-contracts.git";
const cache = ".oz-src";
const git = (...args) => execFileSync("git", ["--git-dir=" + cache, ...args],
  { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });

export function compile(file, revision, hardfork = "prague") {
  if (!existsSync(cache)) git("init", "--bare", "--quiet");
  try {
    git("cat-file", "-e", revision + "^{commit}");
  } catch {
    git("fetch", "-q", "--depth=1", "--no-tags", repo, revision);
    git("update-ref", "refs/pins/" + revision, revision);
  }
  // Read the actual Git objects, independent of a working tree or node_modules.
  const input = {
    language: "Solidity",
    sources: { [file]: { content: readFileSync(new URL(file, import.meta.url), "utf8") } },
    settings: {
      optimizer: { enabled: true, runs: 200 }, evmVersion: hardfork,
      outputSelection: { "*": { "*": ["abi", "evm.bytecode.object"], "": ["ast"] } }
    }
  };
  const output = JSON.parse(solc.compile(JSON.stringify(input), {
    import(path) {
      assert.match(path, /^contracts\/[\w/.-]+\.sol$/);
      return { contents: git("show", revision + ":" + path) };
    }
  }));
  const errors = (output.errors ?? []).filter(e => e.severity === "error");
  assert.deepEqual(errors.map(e => e.formattedMessage), []);
  const contracts = { ...output.contracts[file],
    ERC20Mock: output.contracts["contracts/mocks/token/ERC20Mock.sol"].ERC20Mock };
  console.error(`${file} | OpenZeppelin ${revision} | solc ${solc.version()} | ${hardfork}`);
  return {contracts, hardfork, sources:output.sources};
}

export const development = "2b7bc6f0a0e919d94291716647d6df32204ed40e";
export const user = "0x1111111111111111111111111111111111111111";
export const other = "0x2222222222222222222222222222222222222222";
export const treasury = "0x3333333333333333333333333333333333333333";
export const max = (1n << 256n) - 1n;
const address = createAddressFromString;

export async function sandbox({contracts, hardfork}) {
  const evm = await createEVM({common:new Common({chain:Mainnet, hardfork})});
  assert.equal(evm.common.hardfork(), hardfork);
  // Each top-level deployment or call is independent. Keep committed
  // storage but discard the per-transaction refund and warm-access context.
  async function transaction(options) {
    try {
      return await evm.runCall(options);
    } finally {
      evm.stateManager.originalStorageCache.clear();
      await evm.journal.cleanup();
    }
  }
  return async function deploy(name, ...args) {
    const artifact = contracts[name];
    const iface = new Interface(artifact.abi);
    const init = concat(["0x" + artifact.evm.bytecode.object, iface.encodeDeploy(args)]);
    const { createdAddress, execResult } = await transaction({
      caller: address(user), data: getBytes(init), gasLimit: 20_000_000n
    });
    assert.ok(!execResult.exceptionError && createdAddress,
      `deploy ${name} failed: ${execResult.exceptionError?.error} ${hexlify(execResult.returnValue)}`);
    async function call(method, args = [], sender = user, allowRevert = false, record = false) {
      const data = getBytes(iface.encodeFunctionData(method, args));
      const { execResult: result } = await transaction({
        caller: address(sender), to: createdAddress, data,
        isStatic: iface.getFunction(method).constant, gasLimit: 10_000_000n
      });
      // Optional raw transcript for independent ABI checks. Includes token logs.
      const trace = record ? { raw: {
        from: sender, to: createdAddress.toString(), data: hexlify(data),
        returnData: hexlify(result.returnValue),
        logs: (result.logs ?? []).map(([from, topics, bytes]) =>
          ({address: hexlify(from), topics: topics.map(hexlify), data: hexlify(bytes)}))
      }} : {};
      if (result.exceptionError) {
        const reason = hexlify(result.returnValue);
        assert.equal(result.exceptionError.error, "revert", `${method}: unexpected EVM failure`);
        assert.ok(allowRevert, `${method}(${args}) reverted: ${reason}`);
        assert.ok(reason.length >= 10, `${method}: missing revert selector`);
        assert.equal(result.logs?.length ?? 0, 0);
        return { ...trace, result: null, error: reason.slice(0, 10), revertData: reason, events: [] };
      }
      const values = iface.decodeFunctionResult(method, result.returnValue);
      const events = (result.logs ?? []).filter(([from]) => hexlify(from) === createdAddress.toString())
        .map(([, topics, data]) => iface.parseLog({ topics: topics.map(hexlify), data: hexlify(data) }));
      return { ...trace, result: values.length ? values[0].toString() : "ok", events };
    }
    const read = async (method, ...args) => (await call(method, args)).result;
    return { address: createdAddress.toString(), call, read };
  };
}

export async function setupAsync(artifacts, name, t) {
  const deploy = await sandbox(artifacts);
  const asset = await deploy("ERC20Mock");
  const vault = await deploy(name,asset.address);
  await asset.call("mint",[vault.address,t.reserve]);
  for (const [controller,who] of [["alice",user],["bob",other]]) {
    await asset.call("mint",[who,t[controller]]);
    await asset.call("approve",[vault.address,max],who);
  }
  return {asset,vault};
}

export function lean(inputs) {
  const raw = execFileSync(".lake/build/bin/vault", [], {
    encoding: "utf8", maxBuffer: 32 << 20, input: inputs.map(j => JSON.stringify(j)).join("\n")
  });
  const results = raw.trim().split("\n").map(s => JSON.parse(s));
  assert.equal(results.length, inputs.length);
  return results;
}
