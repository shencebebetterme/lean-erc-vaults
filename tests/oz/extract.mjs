// Fail-closed translation of the straight-line quote subset from solc's typed AST.
// This handles two fixture contracts and the exact pinned OpenZeppelin revision.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

export const release = "cab19933c33c2ad1d4c7a84864a3601dddfd16f3";
const methods = ["convertToShares","convertToAssets","previewDeposit","previewMint",
  "previewWithdraw","previewRedeem"];
const ty = x => x.typeDescriptions.typeString;
const signature = f => f.name + "(" + f.parameters.parameters.map(ty).join(",") + ")";
const op = (tag, ...xs) => ({tag, xs});
const matchOne = (xs, label) => {
  assert.equal(xs.length, 1, label);
  return xs[0];
};

function translator(sources, contractName) {
  const contracts = Object.values(sources).flatMap(s =>
    s.ast.nodes.filter(n => n.nodeType === "ContractDefinition"));
  const target = matchOne(contracts.filter(c => c.name === contractName), contractName);
  const bases = target.linearizedBaseContracts.map(i => matchOne(contracts.filter(c => c.id === i), String(i)));
  const declarations = new Map(contracts.flatMap(c => c.nodes.map(n => [n.id,{contract:c.name,node:n}])));
  const functions = bases.flatMap(c => c.nodes.filter(n => n.nodeType === "FunctionDefinition"));
  function dispatch(sig) {
    const fn = functions.find(f => signature(f) === sig);
    assert.ok(fn, sig);
    return fn;
  }
  function resolve(id) {
    const d = declarations.get(id);
    assert.ok(d, "unknown declaration " + id);
    return d;
  }

  function expr(e, env) {
    switch (e.nodeType) {
    case "Literal": {
      assert.ok(e.kind === "number" && !e.subdenomination);
      assert.match(e.value, /^(0|[1-9][0-9]*)(e[0-9]+)?$/);
      const n = Number(e.value);
      assert.ok(Number.isSafeInteger(n));
      return op("lit", String(n));
    }
    case "Identifier": {
      if (env.has(e.referencedDeclaration)) return env.get(e.referencedDeclaration);
      const {contract,node} = resolve(e.referencedDeclaration);
      assert.equal(node.nodeType, "VariableDeclaration");
      if (node.constant) return expr(node.value, env);
      assert.equal(contract, contractName);
      assert.equal(node.mutability, "immutable");
      const leaf = {offset:"offset",entry:"entry",exitFee:"exit"}[node.name];
      assert.ok(leaf, node.name);
      return op(leaf);
    }
    case "MemberAccess":
      assert.equal(ty(e), "enum Math.Rounding");
      assert.ok(["Ceil","Floor"].includes(e.memberName));
      return op(e.memberName.toLowerCase());
    case "BinaryOperation": {
      const tag = {"+":"add","-":"sub","**":"pow"}[e.operator];
      assert.ok(tag && ty(e) === "uint256", "unsupported arithmetic " + e.src);
      return op(tag, expr(e.leftExpression,env), expr(e.rightExpression,env));
    }
    case "FunctionCall": {
      assert.equal(e.kind, "functionCall");
      const args = e.arguments.map(a => expr(a,env));
      const callee = e.expression;
      const {contract, node:f} = resolve(callee.referencedDeclaration);
      assert.equal(f.nodeType, "FunctionDefinition");
      if (callee.nodeType === "MemberAccess") {
        if (contract === "Math") {
          assert.equal(signature(f), "mulDiv(uint256,uint256,uint256,enum Math.Rounding)");
          assert.equal(args.length,3);
          const [b,d,r] = args;
          assert.ok(["floor","ceil"].includes(r.tag));
          return op("mulDiv",r,expr(callee.expression,env),b,d);
        }
        assert.equal(callee.expression.name,"super");
        return apply(f,args); // explicit base call resolved by solc
      }
      assert.equal(callee.nodeType,"Identifier");
      return apply(f.virtual ? dispatch(signature(f)) : f, args);
    }
    default: throw new Error("unsupported expression " + e.nodeType);
    }
  }

  function apply(f,args) {
    const {contract} = resolve(f.id);
    assert.equal(f.parameters.parameters.length, args.length);
    assert.equal(f.modifiers.length,0);
    assert.ok(["pure","view"].includes(f.stateMutability));
    assert.equal(f.returnParameters.parameters.length,1);
    // Abstract state observations: the argument of maxWithdraw denotes the owner's balance.
    if (contract === "ERC4626" && signature(f) === "totalAssets()") return op("assets");
    if (contract === "ERC20" && signature(f) === "totalSupply()") return op("supply");
    if (contract === "ERC20" && signature(f) === "balanceOf(address)") {
      assert.deepEqual(args,[op("arg")]);
      return op("arg");
    }
    const env = new Map(f.parameters.parameters.map((n,i) => [n.id,args[i]]));
    const statements = [...f.body.statements];
    const last = statements.pop();
    assert.equal(last.nodeType, "Return");
    for (const s of statements) {
      assert.equal(s.nodeType, "VariableDeclarationStatement");
      const d = matchOne(s.declarations, "single assignment");
      assert.equal(ty(d),"uint256");
      env.set(d.id,expr(s.initialValue,env));
    }
    return expr(last.expression,env);
  }

  return (name, type = "uint256") => apply(dispatch(name+"("+type+")"), [op("arg")]);
}

function render(e, depth = 4) {
  if (typeof e === "string") return e;
  if (!e.xs.length) return "."+e.tag;
  const children = e.xs.map(x => render(x, depth+2));
  const short = "(."+e.tag+" "+children.join(" ")+")";
  if (short.length+depth <= 100 && !short.includes("\n")) return short;
  const sep = "\n"+" ".repeat(depth+2);
  return "(."+e.tag+sep+children.join(sep)+")";
}

export function generate(sources) {
  const out = ["import Vault.OZ.QuoteExpr", "",
    "-- Generated by tests/oz/extract.mjs from solc 0.8.35. Regenerate with npm run extract.",
    "-- OpenZeppelin/openzeppelin-contracts " + release, "", "namespace Vault.OZ.Ast", ""];
  for (const [label,name] of [["plain","PlainVault"],["fees","FeeVault"]]) {
    const translate = translator(sources,name);
    out.push("def "+label+" : Method → Expr");
    for (const m of methods) out.push("  | ."+m+" =>\n    "+render(translate(m)));
    out.push("", "def "+label+"MaxWithdraw : Expr :=", "    "+render(translate("maxWithdraw","address")), "");
  }
  return [...out,"end Vault.OZ.Ast",""].join("\n");
}

export function checkExtraction(sources) {
  const expected = readFileSync("Vault/OZ/Generated.lean","utf8");
  assert.equal(generate(sources),expected,"solc quote AST changed, review npm run extract");
  // Negative controls on a detached AST. A basis point change must affect the
  // generated text, and unsupported extra statements must fail translation.
  const altered = structuredClone(sources);
  const fee = altered["contracts/mocks/docs/ERC4626Fees.sol"].ast.nodes.find(n => n.name === "ERC4626Fees");
  const scale = fee.nodes.find(n => n.name === "_BASIS_POINT_SCALE");
  scale.value.value = "9999";
  const changed = generate(altered);
  assert.equal(changed.replaceAll(".lit 9999", ".lit 10000"),expected);
  assert.notEqual(changed,expected);
  fee.nodes.find(n => n.name === "previewDeposit").body.statements.unshift({nodeType:"IfStatement"});
  assert.throws(() => generate(altered), /IfStatement/);
  console.log("solc AST agrees with 14 committed Lean expressions");
}
