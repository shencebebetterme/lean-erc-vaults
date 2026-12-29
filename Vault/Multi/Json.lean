import Vault.Multi.Accounting
import Vault.OZ.Json

namespace Vault.Multi.Cli
open Lean
open Vault.OZ.Cli (word uint)

def fields (j : Json) (names : List String) : Except String Unit := do
  let obj ← j.getObj?
  for (key, _) in obj do
    unless names.contains key do throw s!"unexpected field {key}"
  for key in names do
    unless obj.contains key do throw s!"missing field {key}"

private def label (j : Json) : Except String Nat := do
  let i ← fromJson? (α := Nat) j
  unless 0 < i ∧ i < 2^32 do throw "expected a positive uint32 label"
  return i

private def readID (j : Json) (name : String) : Except String Nat := do
  label (← j.getObjVal? name)

private def number (j : Json) (name : String) : Except String Nat := do
  let n ← word j name
  unless n < 2^128 do throw s!"{name} exceeds uint128 profile"
  return n

private def entry (j : Json) : Except String Entry := do
  fields j ["vault", "asset", "share", "supports", "lookup", "price"]
  let lookup ← j.getObjVal? "lookup"
  return ⟨← readID j "vault", ← readID j "asset", ← readID j "share",
    ← j.getObjValAs? Bool "supports", ← if lookup == .null then pure none else some <$> label lookup,
    ← number j "price"⟩

private def registry (j : Json) : Except String Market := do
  let entries ← (← j.getObjValAs? (List Json) "entries").mapM entry
  let users ← (← j.getObjValAs? (List Json) "users").mapM label
  let m : Market := ⟨← readID j "share", ← j.getObjValAs? (Option Bool) "shareSupports",
    ← number j "sharePrice", entries, users⟩
  unless m.Linked do throw "inconsistent ERC-7575 entry, share, interface or lookup"
  unless m.Priced do throw "all prices must be positive"
  unless m.Valid do throw "expected nonempty users and distinct address labels"
  return m

private def user (m : Market) (j : Json) (name : String) : Except String Nat := do
  let who ← readID j name
  unless who ∈ m.users do throw s!"unregistered {name}"
  return who

private def seed (m : Market) (j : Json) : Except String Seed := do
  let raw ← j.getObjValAs? (List Json) "funds"
  let funds : Seed ← raw.mapM fun r => do
    fields r ["user", "asset", "amount"]
    let a ← readID r "asset"
    unless (m.forAsset a).isSome do throw "unregistered asset"
    return ((a, ← user m r "user"), ← number r "amount")
  unless (funds.map Prod.fst).Nodup do throw "duplicate funding row"
  for e in m.entries do
    unless wallets m (opening funds) e.asset < 2^128 do throw "initial asset supply exceeds uint128"
  return funds

private def event (m : Market) (j : Json) : Except String Call := do
  let op ← match ← j.getObjValAs? String "op" with
    | "deposit" => pure Op.deposit
    | "mint" => pure Op.mint
    | "withdraw" => pure Op.withdraw
    | "redeem" => pure Op.redeem
    | _ => throw "unknown ERC-7575 operation"
  let keys := ["op", "vault", "caller", "receiver", "amount"]
  fields j (if op.isEntry then keys else "owner" :: keys)
  let v ← readID j "vault"
  unless (m.entry v).isSome do throw "unregistered vault"
  let r ← user m j "receiver"
  return ⟨v, op, ← number j "amount", ← user m j "caller", r,
    ← if op.isEntry then pure r else user m j "owner"⟩

private def fault : Fault → String
  | .unknownVault => "unknownVault"
  | .unknownUser => "unknownUser"
  | .unauthorized => "unauthorized"
  | .funds => "funds"
  | .shares => "shares"
  | .liquidity => "liquidity"
  | .overflow => "overflow"

private def frame (c : Call) (f : Frame) : Json :=
  let status := match f.receipt with
    | .ok q => [("result", uint (q.result c.op)), ("assets", uint (q.assetsIn + q.assetsOut)),
        ("shares", uint (q.issued + q.burned))]
    | .reject err => [("result", Json.null), ("reason", toJson (fault err))]
  Json.mkObj (status ++ [
    ("supply", uint f.supply), ("dust", uint f.dust),
    ("reserves", toJson (f.reserves.map uint)), ("holders", toJson (f.holders.map uint)),
    ("wallets", toJson (f.wallets.map (List.map uint)))])

structure Input where
  market : Market
  funds : Seed
  calls : List Call

def parse (j : Json) : Except String Input := do
  unless (← j.getObjValAs? String "mode") == "multi" do throw "expected multi request"
  fields j ["mode", "share", "shareSupports", "sharePrice", "users", "entries", "funds", "events"]
  let m ← registry j
  let funds ← seed m j
  let mut cs := #[]
  for e in ← j.getObjValAs? (Array Json) "events" do
    match event m e with
    | .ok c => cs := cs.push c
    | .error msg => throw s!"events[{cs.size}] {msg}"
  return ⟨m, funds, cs.toList⟩

def report (p : Input) (t : Journal) : Json :=
  let m := p.market
  Json.mkObj [
    ("steps", toJson (List.zipWith frame p.calls t.newest.reverse)),
    ("outsideBefore", uint (outside m (opening p.funds))), ("outsideAfter", uint (outside m t.book)),
    ("backing", uint (backing m t.book)), ("dust", uint t.book.dust)]

def handle (j : Json) : Except String Json := do
  let p ← parse j
  return report p (replay p.market p.funds p.calls)

end Vault.Multi.Cli
