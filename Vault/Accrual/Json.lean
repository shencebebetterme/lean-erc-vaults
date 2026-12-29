import Vault.Accrual.Ledger
import Vault.Multi.Json

namespace Vault.Accrual.Cli
open Lean
open Vault.Multi.Cli (fields)
open Vault.OZ.Cli (word uint)

private def bounded (j : Json) (key : String) (limit : Nat) : Except String Nat := do
  let n ← word j key
  unless n < limit do throw s!"{key} must be below {limit}"
  return n

private def frame (shares : Nat) (f : Frame) : Json :=
  let b := f.2
  Json.mkObj [("accepted", toJson f.1), ("time", uint b.time),
    ("totalAssets", uint b.assets), ("totalSupply", uint shares), ("mark", uint b.mark),
    ("income", uint b.income), ("losses", uint b.losses), ("management", uint b.management),
    ("performance", uint b.performance), ("treasury", uint (b.management + b.performance))]

def simulate (j : Json) : Except String (List Json) := do
  fields j ["mode", "time", "assets", "interestBps", "managementBps", "performanceBps", "ticks"]
  unless (← j.getObjValAs? String "mode") == "accrual" do throw "expected accrual input"
  let rates : Rates := ⟨← bounded j "interestBps" 10001, ← bounded j "managementBps" 10001,
    ← bounded j "performanceBps" 10001⟩
  let a ← bounded j "assets" (2^128)
  unless 0 < a do throw "expected positive initial deposit"
  let b := start (← bounded j "time" (2^64)) a
  let ticks ← j.getObjValAs? (List Json) "ticks"
  unless !ticks.isEmpty do throw "empty checkpoint list"
  let mut s := b
  let mut rows := #[]
  for t in ticks do
    fields t ["time", "loss"]
    let f := step rates s ⟨← bounded t "time" (2^64), ← bounded t "loss" (2^128)⟩
    rows := rows.push (frame a f)
    s := f.2
  return rows.toList

def check (j : Json) : Except String Json := do
  fields j ["mode", "input", "observed"]
  let rows ← simulate (← j.getObjVal? "input")
  let observed ← j.getObjValAs? (List Json) "observed"
  for row in rows, actual in observed, i in [:rows.length] do
    unless row == actual do
      return Json.mkObj [("mismatch", toJson i), ("expected", row), ("actual", actual)]
  unless rows.length == observed.length do
    return Json.mkObj [("mismatch", toJson (min rows.length observed.length)),
      ("expectedCount", toJson rows.length), ("actualCount", toJson observed.length)]
  return Json.mkObj [("checked", toJson rows.length)]

end Vault.Accrual.Cli
