"""Offline raw EVM and certificate tampering regressions. No external packages."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile


REQUEST = Path("examples/accrual.json")
TRACE = Path("examples/accrual.evm.json")
PROOF = Path("examples/proofs/accrual.lean")
VAULT = ".lake/build/bin/vault"
VERIFIER = [sys.executable, "scripts/verify_accrual.py"]
sample = json.loads(REQUEST.read_bytes())
trace = json.loads(TRACE.read_bytes())
negative = Path("examples/accrual-invalid.json")


def invoke(args, expected=0, **kwargs):
    result = subprocess.run(args, text=True, capture_output=True, **kwargs)
    assert result.returncode == expected, (args, result.returncode, result.stdout[:400], result.stderr)
    return result


def altered(value):
    if type(value) is bool:
        return not value
    if value == "0x":
        return "0x00"
    if value.startswith("0x"):
        return value[:-1] + ("1" if value[-1] == "0" else "0")
    return str(int(value) + 1)


# Mutate every getter, every transaction and every log, including rolled-back frames.
mutations = []


def mutate(path, index, part):
    doc = deepcopy(trace)
    parent = doc
    for k in path[:-1]:
        parent = parent[k]
    parent[path[-1]] = altered(parent[path[-1]])
    mutations.append((doc, index, part))


for i, row in enumerate(trace["observed"]):
    for k in row:
        mutate(["observed", i, k], i, "observed")

for path, i in [(["deposit"], 0)] + [(["calls", i], i) for i in range(len(trace["calls"]))]:
    call = trace["deposit"] if path[0] == "deposit" else trace["calls"][i]
    for k in ("from", "to", "data", "returnData"):
        mutate(path + [k], i, path[0])
    for j, log in enumerate(call["logs"]):
        for k in ("address", "data"):
            mutate(path + ["logs", j, k], i, path[0])
        for n in range(len(log["topics"])):
            mutate(path + ["logs", j, "topics", n], i, path[0])

for case in ("truncate", "extend", "reorder", "rollback"):
    doc = deepcopy(trace)
    if case == "truncate":
        doc["calls"].pop()
        index = 7
    elif case == "extend":
        doc["calls"].append(doc["calls"][-1])
        index = 8
    elif case == "reorder":
        doc["calls"][0]["logs"][2:] = reversed(doc["calls"][0]["logs"][2:])
        index = 0
    else:
        doc["calls"][1]["logs"].append(doc["calls"][0]["logs"][2])
        index = 1
    mutations.append((doc, index, "calls"))

# Changing the loss on a stale call leaves every balance unchanged. Only
# the original request and calldata distinguish the two simulations.
stale = deepcopy(trace)
stale["input"]["ticks"][1]["loss"] = "42"
normalized = dict(mode="accrual-trace", input=stale["input"], observed=stale["observed"])
assert json.loads(invoke([VAULT], input=json.dumps(normalized)).stdout) == {"checked": 8}
mutations.append((stale, 1, "calls"))

lines = "".join(json.dumps(doc) + "\n" for doc, _, _ in mutations)
results = invoke([VAULT], 1, input=lines).stdout.splitlines()
for (_, index, part), line in zip(mutations, results, strict=True):
    report = json.loads(line)
    assert (report["mismatch"], report["part"]) == (index, part)

duplicate = REQUEST.read_text().replace('"assets":', '"ass\\u0065ts":"0","assets":')
nested = REQUEST.read_text().replace('"loss":"0"', '"loss":"8","loss":"0"', 1)
for data in (duplicate, nested):
    p = invoke([VAULT], 2, input=json.dumps(json.loads(data)) + "\n" + "".join(data.splitlines()))
    assert json.loads(p.stdout.splitlines()[1]) == {"error": "duplicate JSON key"}

with tempfile.TemporaryDirectory() as directory:
    folder = Path(directory)
    fresh = folder / "Report.lean"
    req = folder / "input.json"
    record = folder / "record.json"
    candidate = folder / "supplied.lean"
    marker = folder / "must_not_exist"

    def check(original=REQUEST, observed=TRACE, proof=fresh, code=0, message=None, write=False):
        p = invoke(VERIFIER + (["--write"] if write else []) + [original, observed, proof], code)
        if not code:
            assert json.loads(p.stdout) == {"checked": len(sample["ticks"])}
        elif message:
            assert message in json.loads(p.stderr)["error"], p.stderr

    check(write=True)
    check()
    assert not fresh.stat().st_mode & 0o077
    assert fresh.read_bytes() == PROOF.read_bytes()
    check(code=2, write=True)
    assert fresh.read_bytes() == PROOF.read_bytes()
    req.write_bytes(REQUEST.read_bytes() + b"\n")
    record.write_bytes(TRACE.read_bytes() + b"\n")
    check(original=req, code=1, message="certificate mismatch")
    check(observed=record, code=1, message="certificate mismatch")
    req.write_text(duplicate)
    check(original=req, code=2, message="duplicate JSON key")
    req.write_text(json.dumps(stale["input"]))
    check(original=req, code=1, message="input mismatch")
    check(observed=negative, proof=candidate, code=1, message="trace mismatch", write=True)
    assert not candidate.exists()
    record.write_text(json.dumps(normalized))
    check(observed=record, proof=candidate, code=2, message="accrual-evm", write=True)
    assert not candidate.exists()
    record.write_text(json.dumps(mutations[-2][0]))
    check(observed=record, proof=candidate, code=1, message="trace mismatch", write=True)
    assert not candidate.exists()
    candidate.write_text(PROOF.read_text() + f'\n#eval IO.FS.writeFile "{marker}" "ran"\n')
    check(proof=candidate, code=1, message="certificate mismatch")
    assert not marker.exists()

    # These two failing Lean files use the fresh trusted template only.
    # No externally supplied Lean source is run.
    for before, after in [("true, ⟨94608000, 10252", "true, ⟨94608000, 10100"), ("[200]⟩", "[201]⟩")]:
        source = fresh.read_text()
        assert source.count(before) == 1
        forged = folder / "Forged.lean"
        forged.write_text(source.replace(before, after))
        p = invoke(["lake", "env", "lean", "-DwarningAsError=true", forged], 1)
        assert "decide" in p.stdout or "reduced" in p.stdout, p.stdout[:500]

print(f"Rejected {len(mutations)} EVM mutations and checked input, trace and kernel proof binding")
