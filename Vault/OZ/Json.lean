import Vault.OZ.AdminState
import Vault.OZ.Execution
import Lean.Data.Json

namespace Vault.OZ.Cli
open Lean

/-- JS consumers must preserve all 256 bits even above 2^53. -/
def word (j : Json) (k : String) : Except String Nat := do
  let s ← j.getObjValAs? String k
  unless s.length ≤ 78 do throw s!"{k} exceeds uint256"
  let some x := s.toNat? | throw s!"{k} must be an unsigned decimal string"
  unless toString x == s && x < limit do throw s!"noncanonical or out-of-range {k}"
  return x

def uint (n : Nat) : Json := .str (toString n)

def config (j : Json) : Except String Config := do
  let offset ← j.getObjValAs? Nat "offset"
  unless offset < 256 do throw "offset exceeds uint8"
  return ⟨offset, ← word j "entryBps", ← word j "exitBps"⟩

def quotes (j : Json) : Except String Json := do
  let c ← config j
  let p : Pool := ⟨← word j "assets", ← word j "shares"⟩
  let a ← word j "a"
  let s ← word j "s"
  let q := fun m x => ((checked c p m x).map uint).getD .null
  return Json.mkObj [
    ("convertToShares", q .convertToShares a), ("convertToAssets", q .convertToAssets s),
    ("previewDeposit", q .previewDeposit a), ("previewMint", q .previewMint s),
    ("previewWithdraw", q .previewWithdraw a), ("previewRedeem", q .previewRedeem s)]

def toAction : String → Except String Action
  | "deposit" => .ok .deposit
  | "mint" => .ok .mint
  | "withdraw" => .ok .withdraw
  | "redeem" => .ok .redeem
  | "donate" => .ok .donate
  | _ => .error "unknown vault action"

def snapshot (c : Config) (s : Ledger) (ret : Option Nat) : Json :=
  Json.mkObj [
    ("result", (ret.map uint).getD .null),
    ("wallet", uint s.wallet), ("reserve", uint s.reserve),
    ("treasury", uint s.treasury), ("owned", uint s.owned),
    ("supply", uint s.pool.shares),
    ("maxWithdraw", ((checked c s.pool .previewRedeem s.owned).map uint).getD .null)]

def trace (j : Json) : Except String Json := do
  let c ← config j
  let mut s : Ledger := ⟨← word j "wallet", ← word j "reserve", 0,
    ← word j "owned", ← word j "others"⟩
  unless s.assets < limit && s.pool.shares < limit do throw "invalid initial supply"
  let mut results := #[]
  for e in ← j.getObjValAs? (Array Json) "events" do
    let (ret, t) := execute c s (← toAction (← e.getObjValAs? String "op")) (← word e "amount")
    s := t
    results := results.push (snapshot c s ret)
  return .arr results


open Admin

/-- A bounded test profile keeps the asynchronous state well within word width. -/
def amount (j : Json) (k : String) : Except String Nat := do
  let x ← word j k
  unless x < 2^128 do throw s!"{k} exceeds async profile"
  return x

def adminCall (j : Json) : Except String Call := do
  match ← j.getObjValAs? String "op" with
  | "setOperator" => return .setOperator (← j.getObjValAs? Bool "enabled")
  | "requestDeposit" => return .requestDeposit (← amount j "assets")
  | "requestRedeem" => return .requestRedeem (← amount j "shares")
  | "fulfillDeposit" => return .fulfillDeposit (← amount j "assets") (← amount j "shares")
  | "fulfillRedeem" => return .fulfillRedeem (← amount j "shares") (← amount j "assets")
  | "deposit" => return .claimDeposit .input (← amount j "assets")
  | "mint" => return .claimDeposit .output (← amount j "shares")
  | "withdraw" => return .claimRedeem .output (← amount j "assets")
  | "redeem" => return .claimRedeem .input (← amount j "shares")
  | _ => throw "unknown Admin action"

def userFields (j : Json) : Except String (Controller × Bool) := do
  let who ← match ← j.getObjValAs? String "controller" with
    | "alice" => pure Controller.alice
    | "bob" => pure Controller.bob
    | _ => throw "unknown controller"
  let via ← match j.getObjVal? "viaOperator" with
    | .ok x => x.getBool?
    | .error _ => pure false
  return (who, via)

def adminEvent (j : Json) : Except String Admin.Event := do
  let (who, via) ← userFields j
  let op ← adminCall j
  match op with
  | .fulfillDeposit .. | .fulfillRedeem .. | .setOperator .. =>
    if via then throw "viaOperator only applies to requests and claims"
  | _ => pure ()
  return ⟨who, op, via⟩

def accountJson (a : Account) := Json.mkObj [
  ("wallet", uint a.wallet), ("shares", uint a.shares), ("operator", toJson a.operator),
  ("pendingDeposit", uint a.dep.pending), ("maxDeposit", uint a.dep.ready),
  ("maxMint", uint a.dep.owed), ("pendingRedeem", uint a.red.pending),
  ("maxRedeem", uint a.red.ready), ("maxWithdraw", uint a.red.owed)]

def adminJson (s : State) (v : Option Nat) : Json := Json.mkObj [
  ("alice", accountJson s.alice), ("bob", accountJson s.bob),
  ("result", (v.map uint).getD .null), ("reserve", uint s.reserve),
  ("totalAssets", uint s.totalAssets), ("totalSupply", uint s.totalSupply),
  ("totalPendingDepositAssets", uint s.pendingDeposits),
  ("totalPendingRedeemShares", uint s.pendingRedeems), ("outstanding", uint s.outstanding)]

def admin (j : Json) : Except String Json := do
  let mut s : State := ⟨← amount j "reserve", {wallet := ← amount j "alice"},
    {wallet := ← amount j "bob"}⟩
  let events ← j.getObjValAs? (Array Json) "events"
  unless events.size < 65536 do throw "too many Admin events"
  let mut results := #[]
  for raw in events do
    let (v,t) := Admin.execute s (← adminEvent raw)
    s := t
    results := results.push (adminJson s v)
  return .arr results

end Vault.OZ.Cli
