import Vault.Accrual.Json
import Vault.Cancel.Json
import Vault.OZ.EpochJson
import Vault.OZ.Json
import Vault
import Lean.Data.Json
import Vault.Custody.Json

open Lean Vault

open Vault.Async

def quotes (p : Pool) (a s fee : Nat) : Json := Json.mkObj [
  ("deposit", toJson (deposit p a fee)), ("mint", toJson (mint p s fee)),
  ("withdraw", toJson (withdraw p a fee)), ("redeem", toJson (redeem p s fee))]

def parseEvent (id : Nat) (j : Json) : Except String Event := do
  unless (← j.getObjValAs? Nat "id") == id do throw "mixed request IDs"
  match ← j.getObjValAs? String "op" with
  | "request" => return .request (← j.getObjValAs? Nat "controller") (← j.getObjValAs? Nat "amount")
  | "claim" => return .claim (← j.getObjValAs? Nat "controller") (← j.getObjValAs? Nat "amount")
  | "fill" =>
    return .fill (← j.getObjValAs? (Option Nat) "controller")
      (← j.getObjValAs? Nat "num") (← j.getObjValAs? Nat "den")
  | _ => throw "unknown event"

def snapshot (rate : Pool) (b : Book) : Json :=
  toJson (b.rows.map fun r => Json.mkObj [
    ("controller", toJson r.controller), ("total", toJson r.total),
    ("pending", toJson r.pending), ("claimable", toJson r.ready),
    ("claimed", toJson r.claimed), ("paid", toJson (paid rate r))])

def handle (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "mode" with
  | "accrual" => toJson <$> Accrual.Cli.simulate j
  | "accrual-trace" | "accrual-evm" => Accrual.Cli.check j
  | "multi" => Multi.Cli.handle j
  | "multi-trace" => Multi.Abi.handle j
  | "cancel" => Cancel.Cli.handle j
  | "custody-evm" => Custody.Cli.handle j
  | "oz-admin" => OZ.Cli.admin j
  | "oz-epoch" => OZ.Cli.epoch j
  | "oz-quotes" => OZ.Cli.quotes j
  | "oz-execute" => OZ.Cli.trace j
  | "sync" =>
    let p : Pool := ⟨← j.getObjValAs? Nat "assets", ← j.getObjValAs? Nat "shares"⟩
    let a ← j.getObjValAs? Nat "a"
    let s ← j.getObjValAs? Nat "s"
    let preview ← j.getObjValAs? Nat "previewBps"
    let actual ← j.getObjValAs? Nat "actualBps"
    unless actual ≤ preview do throw "actualBps exceeds previewBps"
    return Json.mkObj [("convertToShares", toJson (p.toShares a)),
      ("convertToAssets", toJson (p.toAssets s)), ("preview", quotes p a s preview),
      ("actual", quotes p a s actual)]
  | "async" =>
    let id ← j.getObjValAs? Nat "id"
    let num ← j.getObjValAs? Nat "rateNum"
    let den ← j.getObjValAs? Nat "rateDen"
    unless num > 0 && den > 0 do throw "rate must be positive"
    let rate : Pool := ⟨den-1, num-1⟩
    let events ← j.getObjValAs? (List Json) "events"
    let mut book : Book := {}
    let mut i := 0
    for raw in events do
      let event ← parseEvent id raw
      match step id book event with
      | none => return Json.mkObj [("valid", .bool false), ("index", toJson i),
          ("rows", snapshot rate book)]
      | some b => book := b
      i := i+1
    return Json.mkObj [("valid", .bool true), ("rows", snapshot rate book)]
  | _ => throw "unknown vault mode"


-- In valid JSON each colon outside a string introduces one object member.
-- Lean's parser otherwise silently overwrites duplicate (even escaped) keys.
private def memberCount (s : String) : Nat := Id.run do
  let mut count := 0
  let mut quoted := false
  let mut escaped := false
  for c in s do
    if escaped then escaped := false
    else if c == '\\' then escaped := true
    else if c == '"' then quoted := !quoted
    else if !quoted && c == ':' then count := count + 1
  return count

private partial def parsedMembers : Json → Nat
  | .obj kvs => kvs.foldl (fun n _ v => n + 1 + parsedMembers v) 0
  | .arr xs => xs.foldl (fun n v => n + parsedMembers v) 0
  | _ => 0

private def parseRequest (input : String) : Except String Json := do
  let j ← Json.parse input
  unless memberCount input == parsedMembers j do throw "duplicate JSON key"
  return j

def emit (input : String) : IO UInt32 := do
  match parseRequest input >>= handle with
  | .ok output =>
    IO.println output.compress
    return if (output.getObjVal? "mismatch").isOk then 1 else 0
  | .error msg =>
    IO.println (Json.mkObj [("error", toJson msg)]).compress
    return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    try emit (← IO.FS.readFile file)
    catch err =>
      IO.println (Json.mkObj [("error", toJson err.toString)]).compress
      return 2
  | [] =>
    let stdin ← IO.getStdin
    let mut status := 0
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      status := max status (← emit line)
    return status
  | _ =>
    IO.eprintln "Usage: vault [file.json] (default: JSON lines on stdin)"
    return 2
