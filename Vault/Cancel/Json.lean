import Vault.Cancel.History
import Vault.OZ.Json

namespace Vault.Cancel.Cli
open Lean
open Vault.OZ.Cli (amount uint)

/-- Reject misspelled or extraneous fields. In particular users cannot
    request a partial cancellation or supply a settlement caller. -/
private def fields (j : Json) (names : List String) : Except String Unit := do
  for (key, _) in ← j.getObj? do
    unless names.contains key do throw s!"unexpected field {key}"

/-- Account labels are bounded so that JS/Python comparisons remain exact. -/
private def label (j : Json) (name : String) : Except String Nat := do
  let i ← j.getObjValAs? Nat name
  unless 0 < i ∧ i < 2^32 do throw s!"{name} must be a positive uint32 label"
  return i

def event (j : Json) : Except String Event := do
  let op ← j.getObjValAs? String "op"
  let c ← label j "controller"
  if op == "setOperator" then
    fields j ["op", "controller", "operator", "enabled"]
    return .setOperator c (← label j "operator") (← j.getObjValAs? Bool "enabled")
  let side ← match ← j.getObjValAs? String "side" with
    | "deposit" => pure Side.deposit
    | "redeem" => pure Side.redeem
    | _ => throw "side must be deposit or redeem"
  let base := ["op", "controller", "side"]
  let key : Key := ⟨c, side⟩
  if op == "settle" then
    fields j (base ++ ["filled", "cancelled"])
    return .act key (.settle (← amount j "filled") (← amount j "cancelled"))
  let caller ← label j "caller"
  let user := "caller" :: base
  match op with
  | "request" =>
    fields j ("amount" :: user)
    return .act key (.request caller (← amount j "amount"))
  | "cancel" =>
    fields j user
    return .act key (.cancel caller)
  | "claim" =>
    fields j (user ++ ["receiver", "amount"])
    return .act key (.claim caller (← label j "receiver") (← amount j "amount"))
  | "claimCancel" =>
    fields j ("receiver" :: user)
    return .act key (.claimCancel caller (← label j "receiver"))
  | _ => throw "unknown cancellation profile operation"

private def fault : Fault → String
  | .selfOperator => "selfOperator"
  | .unauthorized => "unauthorized"
  | .zero => "zero"
  | .overflow => "overflow"
  | .pendingCancellation => "pendingCancellation"
  | .noPending => "noPending"
  | .noCancellation => "noCancellation"
  | .excessSettlement => "excessSettlement"
  | .excessClaim => "excessClaim"

private def balances (r : Row) : List (String × Json) := [
  ("pending", uint r.pending), ("claimable", uint r.ready),
  ("pendingCancel", toJson r.locked), ("claimableCancel", uint r.refund)]

private def frame (f : Frame) : Json :=
  let status := match f.receipt with
    | .ok n => [("result", uint n)]
    | .reject reason => [("result", Json.null), ("reason", toJson (fault reason))]
  Json.mkObj (status ++ ((f.row.map balances).getD []))

private def report (t : Trace) (k : Key) : Json :=
  let a := totals k t
  Json.mkObj ([
    ("controller", toJson k.controller),
    ("side", toJson (if k.side == .deposit then "deposit" else "redeem")),
    ("posted", uint a.posted), ("filled", uint a.filled), ("cancelled", uint a.cancelled),
    ("claimed", uint a.claimed), ("returned", uint a.returned), ("starts", uint a.starts),
    ("watermark", uint a.watermark)]
    ++ balances (t.book.get k))

def handle (j : Json) : Except String Json := do
  fields j ["mode", "id", "events"]
  unless (← j.getObjValAs? String "id") == "0" do throw "cancel profile requires request ID 0"
  let raw ← j.getObjValAs? (Array Json) "events"
  let mut es := #[]
  for e in raw do
    match event e with
    | .ok x => es := es.push x
    | .error msg => throw s!"events[{es.size}] {msg}"
  let t := replay es.toList
  return Json.mkObj [
    ("steps", toJson (t.newest.reverse.map frame)),
    ("rows", toJson (t.book.rows.map (fun p => report t p.1)))]

end Vault.Cancel.Cli
