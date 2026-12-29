import Vault.Accrual.Abi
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

private def digits (width n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList (List.replicate (width - ds.length) '0' ++ ds)

private def hex (width n : Nat) := toJson ("0x" ++ digits width n)

private def words (xs : List Nat) := String.join (xs.map (digits 64))

private def entry (e : Abi.Log) : Json := Json.mkObj [
  ("address", hex 40 e.emitter), ("topics", toJson (e.topics.map (hex 64))),
  ("data", toJson ("0x" ++ words e.words))]

private def transaction (c : Abi.Call) : Json :=
  let out := match c.output with
    | .empty => toJson "0x"
    | .word n => hex 64 n
    | .revert selector => hex 8 selector
  Json.mkObj [("from", hex 40 c.sender), ("to", hex 40 c.recipient),
    ("data", toJson ("0x" ++ digits 8 c.selector ++ words c.args)),
    ("returnData", out), ("logs", toJson (c.logs.map entry))]

private structure Request where
  rates : Rates
  initial : Book
  ticks : Array Tick

private def parse (j : Json) : Except String Request := do
  fields j ["mode", "time", "assets", "interestBps", "managementBps", "performanceBps", "ticks"]
  unless (← j.getObjValAs? String "mode") == "accrual" do throw "expected accrual input"
  let rates : Rates := ⟨← bounded j "interestBps" 10001, ← bounded j "managementBps" 10001,
    ← bounded j "performanceBps" 10001⟩
  let a ← bounded j "assets" (2^128)
  unless 0 < a do throw "expected positive initial deposit"
  let b := start (← bounded j "time" (2^64)) a
  let raw ← j.getObjValAs? (Array Json) "ticks"
  unless !raw.isEmpty do throw "empty checkpoint list"
  let ticks ← raw.mapM fun t => do
    fields t ["time", "loss"]
    return Tick.mk (← bounded t "time" (2^64)) (← bounded t "loss" (2^128))
  return ⟨rates, b, ticks⟩

def simulate (j : Json) : Except String (List Json) := do
  let req ← parse j
  let mut s := req.initial
  let mut rows := #[]
  for t in req.ticks do
    let f := step req.rates s t
    rows := rows.push (frame req.initial.assets f)
    s := f.2
  return rows.toList

private def mismatch (i : Nat) (part : String) (expected actual : Json) : Json :=
  Json.mkObj [("mismatch", toJson i), ("part", toJson part),
    ("expected", expected), ("actual", actual)]

/-- The legacy normalized trace is useful for inspecting getter values.
The EVM mode additionally requires every call, receipt and ordered log. -/
def check (j : Json) : Except String Json := do
  let evm := (← j.getObjValAs? String "mode") == "accrual-evm"
  let keys := ["mode", "input", "observed"]
  fields j (if evm then "deposit" :: "calls" :: keys else keys)
  let req ← parse (← j.getObjVal? "input")
  let observed ← j.getObjValAs? (Array Json) "observed"
  let calls ← if evm then j.getObjValAs? (Array Json) "calls" else pure #[]
  if evm then
    let expected := transaction (Abi.deposit req.initial.assets)
    let actual ← j.getObjVal? "deposit"
    unless expected == actual do return mismatch 0 "deposit" expected actual
  let mut s := req.initial
  for t in req.ticks, i in [:req.ticks.size] do
    let f := step req.rates s t
    let expected := frame req.initial.assets f
    let actual := observed[i]?.getD .null
    unless expected == actual do return mismatch i "observed" expected actual
    if evm then
      let tx := transaction (Abi.checkpoint req.rates s t)
      let raw := calls[i]?.getD .null
      unless tx == raw do return mismatch i "calls" tx raw
    s := f.2
  let n := req.ticks.size
  if observed.size > n then return mismatch n "observed" .null observed[n]!
  if evm && calls.size > n then return mismatch n "calls" .null calls[n]!
  return Json.mkObj [("checked", toJson n)]

end Vault.Accrual.Cli
