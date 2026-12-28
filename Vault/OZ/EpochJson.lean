import Vault.OZ.EpochState
import Vault.OZ.Json

namespace Vault.OZ.Cli
open Lean Epoch

def epochEvent (j : Json) : Except String Epoch.Event := do
  let name ← j.getObjValAs? String "op"
  if name == "bumpEpoch" || name == "fulfillDeposit" || name == "fulfillRedeem" then
    if (j.getObjVal? "controller").isOk || (j.getObjVal? "viaOperator").isOk then
      throw "epoch-wide actions have no controller or operator"
    if name == "bumpEpoch" then return { op := .bumpEpoch }
    let i ← amount j "epoch"
    if name == "fulfillDeposit" then return { op := .fulfillDeposit i (← amount j "shares") }
    return { op := .fulfillRedeem i (← amount j "assets") }
  let (who, via) ← userFields j
  let op ← match name with
    | "setOperator" => do
      if via then throw "setOperator must be sent by the controller"
      pure (Epoch.Action.setOperator (← j.getObjValAs? Bool "enabled"))
    | "requestDeposit" => do pure (.requestDeposit (← amount j "assets"))
    | "requestRedeem" => do pure (.requestRedeem (← amount j "shares"))
    | "deposit" => do pure (.claimDeposit .input (← amount j "assets"))
    | "mint" => do pure (.claimDeposit .output (← amount j "shares"))
    | "redeem" => do pure (.claimRedeem .input (← amount j "shares"))
    | "withdraw" => do pure (.claimRedeem .output (← amount j "assets"))
    | _ => throw "unknown Epoch action"
  return ⟨op, who, via⟩

def epochUser (s : Epoch.State) (c : Admin.Controller) := Json.mkObj [
  ("wallet", uint (s.wallets.get c)), ("shares", uint (s.shares.get c)),
  ("operator", toJson (s.authorized c)),
  ("depositEpochs", toJson ((memberships c s.dep).map uint)),
  ("redeemEpochs", toJson ((memberships c s.red).map uint)),
  ("maxDeposit", uint (capacity c .input s.dep)), ("maxMint", uint (capacity c .output s.dep)),
  ("maxRedeem", uint (capacity c .input s.red)), ("maxWithdraw", uint (capacity c .output s.red))]

def epochBatch (b : Batch) := Json.mkObj [
  ("input", uint b.total), ("output", uint b.output),
  ("alicePending", uint (b.pending .alice)), ("bobPending", uint (b.pending .bob)),
  ("aliceClaimable", uint (b.ready .alice)), ("bobClaimable", uint (b.ready .bob))]

def epochJson (s : Epoch.State) (v : Option Nat) : Json := Json.mkObj [
  ("alice", epochUser s .alice), ("bob", epochUser s .bob),
  ("result", (v.map uint).getD .null), ("reserve", uint s.reserve),
  ("epoch", uint s.dep.length), ("totalAssets", uint s.totalAssets),
  ("totalSupply", uint s.shares.total), ("outstanding", uint s.outstanding),
  ("totalPendingDepositAssets", uint (inputs s.dep)),
  ("totalPendingRedeemShares", uint (inputs s.red)),
  ("deposits", toJson (s.dep.map epochBatch)), ("redemptions", toJson (s.red.map epochBatch))]

def epoch (j : Json) : Except String Json := do
  let mut s : Epoch.State := {
    reserve := ← amount j "reserve",
    wallets := ⟨← amount j "alice", ← amount j "bob"⟩}
  let events ← j.getObjValAs? (Array Json) "events"
  -- Every snapshot includes both per-epoch histories, including empty rows.
  unless events.size ≤ 1024 do throw "too many Epoch events"
  let mut results := #[]
  for raw in events do
    let (v,t) := Epoch.execute s (← epochEvent raw)
    s := t
    results := results.push (epochJson s v)
  return .arr results

end Vault.OZ.Cli
