"""Test exact local EVM observations, byte binding and typed rejection offline."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path("scripts").resolve()))
import verify_custody as issuer


VAULT = ".lake/build/bin/vault"
CLI = [sys.executable, "-S", "scripts/verify_custody.py"]
NAMES = ["custody", "custody-late-fill", "custody-double-refund"]
FILES = [Path(f"examples/{name}.evm.json") for name in NAMES]
GOOD, LATE, BAD = FILES
sample, late, faulty = [issuer.parse(p.read_bytes()) for p in FILES]
expected = dict(valid=True, checked=21, prefixes=22, reverts=4, logs=28, posted="115",
                filled="51", refunds="64", shares="102")
reports = [expected, dict(expected, filled="59", refunds="56", shares="118"),
           dict(valid=False, mismatch=7, part="refund transfer mismatch",
                actual=dict(logs=3, receiverAssets="40"), expected=dict(logs=2, receiverAssets="20"))]


def invoke(argv, code=0, **kwargs):
    proc = subprocess.run(argv, text=True, capture_output=True, timeout=180, **kwargs)
    assert proc.returncode == code, (argv, proc.returncode, proc.stdout[:500], proc.stderr[:2000])
    return proc


def verify(*args, code=0):
    p = invoke(CLI + list(args), code)
    if code == 2:
        return json.loads(p.stderr)["error"]
    return json.loads(p.stdout)


def batch(rows, code):
    data = "".join(json.dumps(row) + "\n" for row in rows)
    lines = invoke([VAULT], code, input=data).stdout.splitlines()
    return [json.loads(line) for line in lines]


def prefix_checks():
    for trace in (sample, late):
        parts = [dict(trace, steps=trace["steps"][:i]) for i in range(1, 22)]
        for doc, report in zip(parts, batch(parts, 0), strict=True):
            frames = doc["steps"]
            end = frames[-1]["after"]
            assert report["valid"] and report["checked"] == len(frames)
            assert report["prefixes"] == len(frames) + 1
            assert report["reverts"] == sum(not f["success"] for f in frames)
            assert report["logs"] == sum(len(f["call"]["logs"]) for f in frames)
            assert report["shares"] == end["receiverShares"]
            assert report["refunds"] == end["receiverAssets"]
            assert 2 * int(report["posted"]) >= int(report["shares"]) + 2 * int(report["refunds"])


def changed(value):
    if type(value) is bool:
        return not value
    if value == "0x":
        return "0x00000000"
    if value.startswith("0x"):
        return value[:-1] + ("1" if value[-1] == "0" else "0")
    return str(int(value) + 1)


def mutations():
    """Only change one observation at a time. Preserve the JSON wire types."""
    for key, value in sample["initial"].items():
        yield dict(sample, initial={**sample["initial"], key:changed(value)}), 0
    for i, step in enumerate(sample["steps"]):
        def edit(path, replace=changed):
            doc = deepcopy(sample)
            target = doc["steps"][i]
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = replace(target[path[-1]])
            return doc, i

        yield edit(["success"])
        for key in step["after"]:
            yield edit(["after", key])
        for key in ("from", "to", "data", "returnData"):
            yield edit(["call", key])
        logs = step["call"]["logs"]
        for j, event in enumerate(logs):
            base = ["call", "logs", j]
            yield edit(base + ["address"])
            yield edit(base + ["data"])
            for k in range(len(event["topics"])):
                yield edit(base + ["topics", k])
        if len(logs) > 1:
            yield edit(["call", "logs"], lambda xs: xs[::-1])
        if logs:
            yield edit(["call", "logs"], lambda xs: xs[:-1])
        elif not step["success"]:
            yield edit(["call", "logs"], lambda _: sample["steps"][0]["call"]["logs"])
        action = step["action"]
        if action["op"] in ("claim", "request"):
            yield edit(["action", "amount"])
        elif action["op"] == "settle":
            for key in ("filled", "cancelled"):
                if action[key] != "0":
                    yield edit(["action", key], lambda n: str(int(n) - 1))
        else:
            yield edit(["action", "op"], lambda op: "cancel" if op == "refund" else "refund")


def mutation_checks():
    cases = list(mutations())
    for start in range(0, len(cases), 50):
        block = cases[start:start+50]
        answers = batch([doc for doc, _ in block], 1)
        for (_, i), answer in zip(block, answers, strict=True):
            assert not answer["valid"] and answer["mismatch"] == i, answer
    return len(cases)


def malformed():
    raw = GOOD.read_text()
    yield raw.replace('"mode":', '"mo\\u0064e":"custody-evm","mode":')
    yield raw.replace('"pending":', '"pend\\u0069ng":"90","pending":', 1)
    yield raw.replace('"op": "request"', '"op": "redeem"', 1)
    yield raw.replace('"op": "request"', '"op": "request", "id": "0"', 1)
    yield raw.replace('"logs": [', '"extra": null, "logs": [', 1)
    yield raw.replace('"success": true', '"success": "true"', 1)
    yield raw.replace('"0x85b77f45', '"0x85B77f45', 1)
    yield raw.replace('"0x85b77f45', '"0x85b77f4500', 1)
    yield raw.replace('"filled": "30"', '"filled": "101"', 1)
    for amount in (0, True, 1.5, "007", "-1", "1e3", str(1 << 64), "1\n#eval 0"):
        yield raw.replace('"amount": "70"', '"amount": ' + json.dumps(amount), 1)
    yield json.dumps(dict(sample, steps=[]))
    yield json.dumps(dict(sample, steps=sample["steps"] * 4))
    yield raw + " " * (1 << 20)


def binding_checks(folder):
    copies = []
    for i, path in enumerate(FILES):
        code = 1 if i == 2 else 0
        proof = folder / f"Proof{i}.lean"
        assert verify(path, "--write", proof, code=code) == reports[i]
        source = proof.read_bytes()
        assert not proof.stat().st_mode & 0o077
        assert hashlib.sha256(path.read_bytes()).hexdigest().encode() in source
        if i != 1:
            assert source == Path(f"examples/proofs/{NAMES[i]}.lean").read_bytes()
        assert verify(path, "--verify", proof, code=code) == reports[i]
        copy = folder / f"moved {i}.json"
        copy.write_bytes(path.read_bytes())
        assert verify(copy, "--verify", proof, code=code) == reports[i]
        copy.write_bytes(path.read_bytes() + b"\n")
        assert "certificate mismatch" in verify(copy, "--verify", proof, code=2)
        fresh = folder / f"Moved{i}.lean"
        assert verify(copy, "--write", fresh, code=code) == reports[i]
        assert fresh.read_bytes() != source
        assert "certificate mismatch" in verify(path, "--verify", fresh, code=2)
        copies.append(proof)
    for i, path in enumerate(FILES):
        for j, proof in enumerate(copies):
            if i != j:
                assert "certificate mismatch" in verify(path, "--verify", proof, code=2)
    for i in (0, 2):
        candidate = folder / "Untrusted.lean"
        marker = folder / "must-not-run"
        source = copies[i].read_bytes()
        for data in (source[:-1], source + f'\n#eval IO.FS.writeFile "{marker}" "ran"\n'.encode()):
            candidate.write_bytes(data)
            assert "certificate mismatch" in verify(FILES[i], "--verify", candidate, code=2)
            assert not marker.exists() and candidate.read_bytes() == data
        verify(FILES[i], "--write", copies[i], code=2)
        assert copies[i].read_bytes() == source


def input_checks(folder):
    path = folder / "Variant.json"
    proof = folder / "Absent.lean"
    invalid = list(malformed())
    for raw in invalid:
        path.write_text(raw)
        assert verify(path, "--write", proof, code=2)
        assert not proof.exists()
    # A different mismatch is diagnosed without signing an overpayment.
    reordered = deepcopy(sample)
    reordered["steps"][7]["call"]["logs"].reverse()
    path.write_text(json.dumps(reordered))
    assert verify(path, "--write", proof, code=1)["part"] == "call"
    assert not proof.exists()
    # Repeated empty pulls are admitted up to the exact 64-frame bound.
    long = dict(sample, steps=sample["steps"][:9] + sample["steps"][8:9] * 55)
    path.write_text(json.dumps(long))
    assert verify(path, "--write", proof)["checked"] == 64
    assert verify(path, "--verify", proof)["refunds"] == "20"
    return len(invalid)


def typed_fault():
    template = Path("tests/custody/Fault.lean.in").read_text()
    for name, doc in zip(["REGULAR", "LATE", "FAULT"], [sample, late, faulty], strict=True):
        assert template.count(name) == 1
        template = template.replace(name, issuer.record_literal(doc))
    issuer.kernel(template.encode())


prefix_checks()
modified = mutation_checks()
with tempfile.TemporaryDirectory(prefix="vault-offline-") as scratch:
    folder = Path(scratch)
    invalid = input_checks(folder)
    binding_checks(folder)
typed_fault()
print(f"Custody verified 42 prefixes, rejected {modified} mutations and {invalid} malformed or "
      "unsupported records, kernel-checked both valid schedules and the real duplicate refund")
