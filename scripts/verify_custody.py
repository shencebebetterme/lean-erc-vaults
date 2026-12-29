#!/usr/bin/env python3
"""Replay a local async custody recording and optionally issue or verify a Lean certificate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from verify_accrual import ROOT, call_literal, flag, nat, parse


def fields(value, *names):
    if not isinstance(value, dict) or value.keys() != set(names):
        raise ValueError("expected exactly these fields: " + ", ".join(names))


def amount(value, bits=256):
    text = nat(value)
    if int(text) >= 1 << bits:
        raise ValueError(f"amount outside uint{bits}")
    return text


def action_literal(action):
    if not isinstance(action, dict):
        raise ValueError("expected action object")
    op = action.get("op")
    if op in ("cancel", "refund"):
        fields(action, "op")
        return "." + op
    if op in ("request", "claim"):
        fields(action, "op", "amount")
        return "." + op + " " + amount(action["amount"], 64)
    if op == "settle":
        fields(action, "op", "filled", "cancelled")
        return ".settle " + amount(action["filled"], 64) + " " + amount(action["cancelled"], 64)
    raise ValueError("unsupported custody action")


def reading_literal(row):
    row_keys = ("pending", "ready", "refund")
    balances = ("maxMint", "ownerAssets", "escrowAssets", "receiverAssets",
                "escrowShares", "receiverShares", "assetSupply", "shareSupply")
    fields(row, *row_keys, "locked", *balances)
    ledger = ", ".join(amount(row[k]) for k in row_keys)
    actual = ", ".join(amount(row[k]) for k in balances)
    return f'⟨⟨{ledger}, {flag(row["locked"])}⟩, {actual}⟩'


def frame_literal(frame):
    fields(frame, "action", "success", "call", "after")
    tx = frame["call"]
    fields(tx, "from", "to", "data", "returnData", "logs")
    if not isinstance(tx["logs"], list):
        raise ValueError("expected log array")
    for log in tx["logs"]:
        fields(log, "address", "topics", "data")
        if not isinstance(log["topics"], list):
            raise ValueError("expected topics array")
    # The shared ABI encoder accepts canonical lowercase hex only. It
    # decodes addresses, selectors, return/revert bytes and aligned words.
    return (f'⟨{action_literal(frame["action"])}, {flag(frame["success"])},\n'
            f'   {call_literal(tx)},\n   {reading_literal(frame["after"])}⟩')


def record_literal(trace):
    fields(trace, "mode", "initial", "steps")
    if trace["mode"] != "custody-evm":
        raise ValueError("expected custody-evm recording")
    if not isinstance(trace["steps"], list) or not 1 <= len(trace["steps"]) <= 64:
        raise ValueError("expected 1 to 64 custody calls")
    steps = ",\n  ".join(frame_literal(frame) for frame in trace["steps"])
    return f'⟨{reading_literal(trace["initial"])}, [\n  {steps}]⟩'


def certificate(raw, literal, mismatch):
    # Only fixed constructors, bounded numerals and a host-computed digest
    # enter Lean. No free-form text or input path is part of the source.
    header = f"""import Vault.Custody.History

-- scripts/verify_custody.py binds the original JSON bytes outside Lean.
-- SHA-256 {hashlib.sha256(raw).hexdigest()}
open Vault.Custody
namespace ConcreteVault.Custody
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def sample : Record :=
  {literal}

"""
    if mismatch is not None:
        if type(mismatch) is not int or not 0 <= mismatch < 64:
            raise ValueError("invalid mismatch index")
        return (header + f"""theorem rejected : ¬ (check sample = true) := by decide +kernel

theorem overpaid :
    (journal sample {mismatch+1}).flow.refunds > (journal sample {mismatch+1}).flow.cancelled :=
  by decide +kernel

theorem violation : ¬ (∀ n, Balanced (journal sample n)) := by
  intro h
  exact Nat.not_le_of_gt overpaid (h {mismatch+1}).1

end ConcreteVault.Custody
""").encode()
    return (header + """theorem checked : check sample = true := by decide +kernel

theorem result : ∀ n, Balanced (journal sample n) :=
  Vault.Custody.every_prefix checked

theorem drained (i d : Nat) : NoRepeat (journal sample i) (journal sample (i + d)) :=
  Vault.Custody.no_repeat checked i d

theorem reverted {xs ys : List Frame} {f : Frame}
    (splitAt : sample.steps = xs ++ f :: ys) (bad : f.success = false) :
    f.after = (xs.foldl readFrame ⟨{}, sample.initial⟩).last ∧ f.call.logs = [] ∧
    ∃ selector, selector ≠ 0 ∧ f.call.output = .revert selector :=
  Vault.Custody.observed_rollback checked splitAt bad

end ConcreteVault.Custody
""").encode()


def kernel(proof):
    # Never run Lean on the candidate path. Even when the candidate agrees,
    # compile a new file containing only our own reconstructed source.
    with tempfile.TemporaryDirectory(prefix="vault-custody-") as directory:
        source = Path(directory) / "Custody.lean"
        source.write_bytes(proof)
        proc = subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000",
                               "-DwarningAsError=true", source], cwd=ROOT,
                              capture_output=True, text=True, timeout=180)
        if proc.returncode:
            raise ValueError("kernel check failed " + (proc.stdout or proc.stderr)[-2000:])


def run(args):
    with args.trace.open("rb") as stream:
        raw = stream.read(1_048_577)
    try:
        if len(raw) > 1_048_576:
            raise ValueError("record exceeds 1 MiB")
        trace = parse(raw)
        literal = record_literal(trace)
    except (ValueError, KeyError, RecursionError, TypeError) as error:
        if args.verify:
            raise ValueError(f"certificate mismatch with invalid recording: {error}") from error
        raise
    proc = subprocess.run([ROOT / ".lake/build/bin/vault"], cwd=ROOT,
                          input=json.dumps(trace) + "\n", capture_output=True, text=True, timeout=60)
    report = json.loads(proc.stdout)
    if proc.returncode == 0 and report.get("valid") is True:
        proof = certificate(raw, literal, None)
    elif proc.returncode == 1 and report.get("valid") is False and "mismatch" in report:
        # A duplicated refund has a separate certificate of failure, with
        # an actual counterexample to the positive prefix theorem. Other
        # mismatches are diagnosed without issuing any proof.
        if report.get("part") != "refund transfer mismatch":
            if args.verify:
                raise ValueError("certificate mismatch with unsupported fault")
            return 1, report
        proof = certificate(raw, literal, report["mismatch"])
    else:
        if args.verify:
            raise ValueError("certificate mismatch with invalid recording")
        raise ValueError(report.get("error", "vault replay failed"))
    if args.verify:
        with args.verify.open("rb") as candidate:
            if proof != candidate.read(len(proof) + 1):
                raise ValueError("certificate mismatch")
    if args.write or args.verify:
        kernel(proof)
    if args.write:
        with open(args.write, "xb", opener=lambda name, mode: os.open(name, mode, 0o600)) as out:
            out.write(proof)
    return proc.returncode, report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace", type=Path)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, help="create a fresh kernel-checked .lean file")
    mode.add_argument("--verify", type=Path, help="compare bytes and kernel-check fresh source")
    try:
        status, report = run(cli.parse_args())
        print(json.dumps(report, sort_keys=True))
        return status
    except (OSError, ValueError, KeyError, RecursionError, TypeError, subprocess.TimeoutExpired) as error:
        print(json.dumps({"error": str(error)}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
