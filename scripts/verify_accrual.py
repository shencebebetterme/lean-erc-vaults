#!/usr/bin/env python3
"""Bind byte-exact input and EVM trace files to a reconstructed accrual proof.

Lean runs only on generated literals in a private temporary directory. The
certificate argument is only compared as bytes or opened for creation.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]


class Mismatch(Exception):
    """A well-formed request, observation or proof disagrees with its peer."""


def unique(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def invalid_number(_):
    raise ValueError("amounts and times must be unsigned decimal strings")


def parse(data):
    obj = json.loads(data.decode("utf8"), object_pairs_hook=unique,
                     parse_int=invalid_number, parse_float=invalid_number,
                     parse_constant=invalid_number)
    if not isinstance(obj, dict):
        raise ValueError("expected a JSON object")
    return obj


def replay(request, trace):
    if request.get("mode") != "accrual" or trace.get("mode") != "accrual-evm":
        raise ValueError("expected accrual input and accrual-evm trace with raw calls")
    if request != trace.get("input"):
        raise Mismatch("input mismatch with recorded request")
    result = subprocess.run([ROOT / ".lake/build/bin/vault"], cwd=ROOT,
                            input=json.dumps(trace) + "\n", capture_output=True, text=True)
    if result.returncode == 1:
        raise Mismatch("trace mismatch " + result.stdout.strip())
    if result.returncode != 0:
        raise ValueError("vault validation failed " + (result.stdout or result.stderr).strip())
    if json.loads(result.stdout) != {"checked": len(request["ticks"])}:
        raise ValueError("unexpected vault report")


# Only canonical numerals and a fixed vocabulary of Lean constructors reach
# the proof. None of the file names or arbitrary strings are interpolated.
def nat(x):
    if not isinstance(x, str) or not re.fullmatch(r"0|[1-9][0-9]{0,77}", x):
        raise ValueError("invalid unsigned decimal")
    return x


def flag(x):
    if type(x) is not bool:
        raise ValueError("invalid accepted flag")
    return "true" if x else "false"


def raw(x):
    if not isinstance(x, str) or not re.fullmatch(r"0x(?:[0-9a-f]{2})*", x):
        raise ValueError("invalid lowercase ABI bytes")
    return x[2:]


def fixed(x, width):
    data = raw(x)
    if len(data) != width:
        raise ValueError("wrong ABI field length")
    return "0x" + data


def words(data):
    if len(data) % 64:
        raise ValueError("unaligned ABI data")
    return "[" + ", ".join(str(int(data[i:i+64], 16)) for i in range(0, len(data), 64)) + "]"


def log_literal(log):
    topics = ", ".join(fixed(t, 64) for t in log["topics"])
    return f'⟨{fixed(log["address"], 40)}, [{topics}], {words(raw(log["data"]))}⟩'


def call_literal(call):
    data = raw(call["data"])
    if len(data) < 8:
        raise ValueError("missing selector")
    out = raw(call["returnData"])
    if not out:
        result = ".empty"
    elif len(out) == 8:
        result = ".revert 0x" + out
    elif len(out) == 64:
        result = ".word " + str(int(out, 16))
    else:
        raise ValueError("unexpected ABI return length")
    logs = ",\n    ".join(log_literal(e) for e in call["logs"])
    return (f'⟨{fixed(call["from"], 40)}, {fixed(call["to"], 40)}, '
            f'0x{data[:8]}, {words(data[8:])}, {result}, [\n    {logs}]⟩')


def reading(row):
    book = ", ".join(nat(row[k]) for k in
                     ("time", "totalAssets", "mark", "income", "losses", "management", "performance"))
    return (f'(({flag(row["accepted"])}, ⟨{book}⟩), '
            f'{nat(row["totalSupply"])}, {nat(row["treasury"])})')


def certificate(request_bytes, trace_bytes):
    req, trace = parse(request_bytes), parse(trace_bytes)
    replay(req, trace)
    ticks = ",\n  ".join(f'⟨{nat(t["time"])}, {nat(t["loss"])}⟩' for t in req["ticks"])
    rows = ",\n  ".join(reading(row) for row in trace["observed"])
    calls = ",\n  ".join(call_literal(c) for c in trace["calls"])
    rates = ", ".join(nat(req[k]) for k in ("interestBps", "managementBps", "performanceBps"))
    proof = f"""import Vault.Accrual.Abi

-- Rebuild with scripts/verify_accrual.py. It checks both byte digests outside Lean.
-- Input SHA-256 {hashlib.sha256(request_bytes).hexdigest()}
-- Trace SHA-256 {hashlib.sha256(trace_bytes).hexdigest()}
open Vault.Accrual
namespace ConcreteVault.Accrual
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def rates : Rates := ⟨{rates}⟩
def capital : Nat := {nat(req["assets"])}
def openingTime : Nat := {nat(req["time"])}
def initial := start openingTime capital
def ticks : List Tick := [
  {ticks}]

-- Actual getter results, share supply and underlying balance of the fee recipient.
def observed : List Reading := [
  {rows}]

-- ABI literals decoded from the recorded calls, including reverts and ordered logs.
def deposit : Abi.Call :=
  {call_literal(trace["deposit"])}

def observedCalls : List Abi.Call := [
  {calls}]

theorem profile :
    0 < capital ∧ capital < 2^128 ∧ openingTime < 2^64 ∧
    rates.interest ≤ 10000 ∧ rates.management ≤ 10000 ∧ rates.performance ≤ 10000 ∧
    ticks ≠ [] ∧ (∀ t ∈ ticks, t.time < 2^64 ∧ t.loss < 2^128) := by decide +kernel

theorem agrees : readings rates openingTime capital ticks = observed := by decide +kernel

theorem recorded :
    Abi.deposit capital = deposit ∧ Abi.calls rates initial ticks = observedCalls := by
  decide +kernel

theorem accounted : ∀ row ∈ observed, Accounted rates capital row := by
  rw [← agrees]
  exact every_reading (by decide +kernel) openingTime capital ticks

theorem reconciled :
    (observedCalls.map Abi.receipts).sum = Abi.finalTreasury observed := by
  rw [← recorded.2, ← agrees]
  exact Abi.treasury_balance rates openingTime capital ticks

#print axioms profile
#print axioms agrees
#print axioms recorded
#print axioms accounted
#print axioms reconciled
end ConcreteVault.Accrual
"""
    return proof.encode("utf8"), len(req["ticks"])


def verify(args):
    proof, checked = certificate(args.input.read_bytes(), args.trace.read_bytes())
    if not args.write and proof != args.proof.read_bytes():
        raise Mismatch("certificate mismatch with input or trace bytes")
    with tempfile.TemporaryDirectory(prefix="vault-accrual-") as directory:
        generated = Path(directory) / "Accrual.lean"
        generated.write_bytes(proof)
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", generated],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode:
            raise ValueError("kernel check failed " + (result.stdout or result.stderr).strip())
    if args.write:
        with open(args.proof, "xb", opener=lambda name, flags: os.open(name, flags, 0o600)) as target:
            target.write(proof)
    return {"checked": checked}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("trace", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--write", action="store_true", help="create a new, checked certificate")
    try:
        print(json.dumps(verify(parser.parse_args())))
        return 0
    except Mismatch as err:
        print(json.dumps({"error": str(err)}), file=sys.stderr)
        return 1
    except (OSError, ValueError, RecursionError, KeyError, TypeError) as err:
        print(json.dumps({"error": str(err)}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
