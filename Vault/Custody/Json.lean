import Vault.Custody.History
import Vault.Accrual.Json

namespace Vault.Custody.Cli
open Lean
open Vault.Multi.Cli (fields)
open Vault.OZ.Cli (word uint)

private def action (j : Json) : Except String Action := do
  match ← j.getObjValAs? String "op" with
  | "request" =>
    fields j ["op", "amount"]
    return .request (← word j "amount")
  | "settle" =>
    fields j ["op", "filled", "cancelled"]
    return .settle (← word j "filled") (← word j "cancelled")
  | "cancel" =>
    fields j ["op"]
    return .cancel
  | "claim" =>
    fields j ["op", "amount"]
    return .claim (← word j "amount")
  | "refund" =>
    fields j ["op"]
    return .refund
  | _ => throw "unsupported custody action"

private def reading (b : Reading) : Json := Json.mkObj [
  ("pending", uint b.row.pending), ("ready", uint b.row.ready),
  ("refund", uint b.row.refund), ("locked", toJson b.row.locked),
  ("maxMint", uint b.maxMint), ("ownerAssets", uint b.ownerAssets),
  ("escrowAssets", uint b.escrowAssets), ("receiverAssets", uint b.receiverAssets),
  ("escrowShares", uint b.escrowShares), ("receiverShares", uint b.receiverShares),
  ("assetSupply", uint b.assetSupply), ("shareSupply", uint b.shareSupply)]

private def mismatch (i : Nat) (part : String) (expected actual : Json) : Json :=
  Json.mkObj [("valid", toJson false), ("mismatch", toJson i), ("part", toJson part),
    ("expected", expected), ("actual", actual)]

/-- Compare canonical raw ABI bytes as well as the twelve getter values.
    The certificate path also checks the decoded literals with 'check'. -/
def handle (j : Json) : Except String Json := do
  fields j ["mode", "initial", "steps"]
  let initial ← j.getObjVal? "initial"
  let rows ← j.getObjValAs? (Array Json) "steps"
  unless 0 < rows.size ∧ rows.size ≤ 64 do throw "expected 1 to 64 custody calls"
  let mut s : State := {}
  let start := reading (snapshot s)
  unless initial == start do return mismatch 0 "initial" start initial
  let mut reverts := 0
  let mut logCount := 0
  for row in rows, i in [:rows.size] do
    fields row ["action", "success", "call", "after"]
    let a ← action (← row.getObjVal? "action")
    unless supported s a do throw s!"step {i} exceeds uint64 or pending callback bound"
    let f := expected s a
    let ok ← row.getObjValAs? Bool "success"
    unless f.success == ok do return mismatch i "success" (toJson f.success) (toJson ok)
    let tx := Accrual.Cli.transaction f.call
    let raw ← row.getObjVal? "call"
    unless tx == raw do
      let observed ← raw.getObjValAs? (Array Json) "logs"
      let receipts ← tx.getObjValAs? (Array Json) "logs"
      -- Only a duplicated positive transfer qualifies for an overpayment
      -- counterexample. Other mismatches receive no such classification.
      if a == .refund && receipts.size == 2 && observed == receipts.extract 0 1 ++ receipts then
        let detail (n : Nat) (b : Json) := Json.mkObj [
          ("logs", toJson n), ("receiverAssets", b)]
        let actual ← (← row.getObjVal? "after").getObjVal? "receiverAssets"
        return mismatch i "refund transfer mismatch"
          (detail receipts.size (uint f.after.receiverAssets)) (detail observed.size actual)
      return mismatch i "call" tx raw
    let after ← row.getObjVal? "after"
    let view := reading f.after
    unless after == view do return mismatch i "after" view after
    if !ok then reverts := reverts + 1
    logCount := logCount + f.call.logs.length
    s := (transition s a).2
  return Json.mkObj [
    ("valid", toJson true), ("checked", toJson rows.size), ("prefixes", toJson (rows.size + 1)),
    ("reverts", toJson reverts), ("logs", toJson logCount), ("posted", uint s.totals.posted),
    ("filled", uint s.totals.filled), ("refunds", uint s.totals.returned),
    ("shares", uint (2 * s.totals.claimed))]

end Vault.Custody.Cli
