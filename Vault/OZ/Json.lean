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

end Vault.OZ.Cli
