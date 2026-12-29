import Vault.Multi.Json

/-!
Offline checker for this local fixture's transaction transcript. It
reconstructs calldata, return or revert bytes and the ordered ERC-20 and
ERC-4626 logs. It trusts the address binding, supplied inputs and the ABI
constants. It does not authenticate a block or run bytecode.
-/
namespace Vault.Multi.Abi
open Lean

private def hexWord (n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  String.ofList (List.replicate (64 - digits.length) '0' ++ digits)

private def addressWord (a : String) := "000000000000000000000000" ++ (a.drop 2).toString
private def topic (a : String) := "0x" ++ addressWord a
private def zero := "0x0000000000000000000000000000000000000000"

private def bind (m : Market) (obj : Json) : Except String (Nat → String) := do
  let ids := m.addresses
  Cli.fields obj (ids.map toString)
  let pairs ← ids.mapM fun k => do
    let a ← obj.getObjValAs? String (toString k)
    unless a.length == 42 && a.startsWith "0x" && a == a.toLower && a != zero &&
        (a.drop 2).toString.toList.all Char.isHexDigit do
      throw s!"invalid address for {k}"
    return (k, a)
  unless (pairs.map Prod.snd).Nodup do throw "duplicate address"
  return fun k => (pairs.lookup k).getD zero

private def selector : Op → String
  | .deposit => "0x6e553f65"
  | .mint => "0x94bf804d"
  | .withdraw => "0xb460af94"
  | .redeem => "0xba087652"

-- Custom errors of tests/multi/Multi.sol. Unknown labels fail before dispatch.
private def revertBytes : Fault → String
  | .funds => "0x827b255a"
  | .shares => "0x9d27cf7e"
  | .liquidity => "0xf6a2c5e5"
  | .unauthorized => "0x82b42900"
  | .overflow => "0x35278d12"
  | .unknownUser | .unknownVault => ""

private def log (address : String) (topics : List String) (data : String) := Json.mkObj [
  ("address", toJson address), ("topics", toJson topics), ("data", toJson ("0x" ++ data))]

private def transfer (token sender receiver : String) (amount : Nat) :=
  log token ["0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef",
    topic sender, topic receiver] (hexWord amount)

private def logs (addr : Nat → String) (e : Entry) (c : Call) (q : Flow) :=
  let vault := addr c.vault
  let asset := addr e.asset
  let common := addr e.share
  let sender := addr c.caller
  let receiver := addr c.receiver
  let owner := addr c.owner
  if c.op.isEntry then
    [transfer asset sender vault q.assetsIn, transfer common zero receiver q.issued,
     log vault ["0xdcbc1c05240f31ff3ad067ef1ee35ce4997762752e3a095284754544f4c709d7",
       topic sender, topic receiver] (hexWord q.assetsIn ++ hexWord q.issued)]
  else
    [transfer common owner zero q.burned, transfer asset vault receiver q.assetsOut,
     log vault ["0xfbde797d201c681b91056529119e0b02407c7bb96a4a2c75c01fc9667232c8db",
       topic sender, topic receiver, topic owner] (hexWord q.assetsOut ++ hexWord q.burned)]

private def transaction (addr : Nat → String) (e : Entry) (c : Call) (f : Frame) :=
  let args := hexWord c.amount ++ addressWord (addr c.receiver) ++
    (if c.op.isEntry then "" else addressWord (addr c.owner))
  let (out, events) := match f.receipt with
    | .ok q => ("0x" ++ hexWord (q.result c.op), logs addr e c q)
    | .reject err => (revertBytes err, [])
  Json.mkObj [
    ("from", toJson (addr c.caller)), ("to", toJson (addr c.vault)),
    ("data", toJson (selector c.op ++ args)), ("returnData", toJson out), ("logs", toJson events)]

def handle (j : Json) : Except String Json := do
  let p ← Cli.parse (← j.getObjVal? "request")
  let addr ← bind p.market (← j.getObjVal? "addresses")
  let raw ← j.getObjValAs? (List Json) "calls"
  let t := replay p.market p.funds p.calls
  let rows := t.newest.reverse
  unless raw.length == p.calls.length && raw.length == rows.length do throw "call count mismatch"
  let mut index := 0
  let mut reverts := 0
  for c in p.calls, f in rows, call in raw do
    let some e := p.market.entry c.vault | throw "unregistered vault"
    unless transaction addr e c f == call do throw s!"ABI mismatch at calls[{index}]"
    if let .reject _ := f.receipt then reverts := reverts + 1
    index := index + 1
  unless (← j.getObjVal? "observed") == Cli.report p t do throw "observations disagree with replay"
  return Json.mkObj [("checked", toJson index), ("reverted", toJson reverts),
    ("share", toJson (addr p.market.share)), ("dust", toJson (toString t.book.dust))]

end Vault.Multi.Abi
