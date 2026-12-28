from pathlib import Path
from fractions import Fraction
from itertools import product
import json
from math import ceil, floor
import subprocess


def run(inputs, code=0):
    p = subprocess.run([".lake/build/bin/vault"], text=True, capture_output=True,
                       input="".join(json.dumps(j) + "\n" for j in inputs))
    assert p.returncode == code, (p.stderr, p.stdout[:500])
    results = list(map(json.loads, p.stdout.splitlines()))
    assert len(inputs) == len(results)
    return results


def prices(rate, a, s, b):
    # Independent fee-on-total / fee-on-raw calculation with exact rationals.
    def after(x):
        return x - ceil(Fraction(x*b, 10000+b))

    def before(x):
        return x + ceil(Fraction(x*b, 10000))

    return dict(deposit=floor(after(a)*rate), mint=before(ceil(s/rate)),
                withdraw=ceil(before(a)*rate), redeem=after(floor(s/rate)))


cases = [dict(mode="sync", assets=x, shares=y, a=a, s=s, previewBps=b, actualBps=b//2)
         for x, y, a, s, b in product([0, 1, 117, 2**128], [0, 1, 23, 2**130],
                                      [0, 1, 25, 2**256-1], [0, 2, 607], [0, 1, 100, 12345])]
for j, r in zip(cases, run(cases)):
    rate = Fraction(j["shares"]+1, j["assets"]+1)
    assert r["convertToShares"] == floor(j["a"]*rate)
    assert r["convertToAssets"] == floor(j["s"]/rate)
    for key in ["preview", "actual"]:
        assert r[key] == prices(rate, j["a"], j["s"], j[key+"Bps"])


def trace(id_, *events):
    rows = []
    for op, c, *args in events:
        fields = dict(num=args[0], den=args[1]) if op == "fill" else dict(amount=args[0])
        rows.append(dict(op=op, id=id_, controller=c, **fields))
    return dict(mode="async", id=id_, rateNum=3, rateDen=2, events=rows)


a, b, half = ("request", 1, 10), ("request", 2, 20), ("fill", None, 1, 2)
take = ("claim", 1, 5)
bad = [trace(3, a, take), trace(3, a, half, take, take), trace(3, a, half, b),
       trace(3, a, ("request", 2, 3), half), trace(0, a, half),
       trace(3, a, ("fill", 1, 1, 2)), trace(3, a, ("fill", None, 1, 0)),
       trace(3, a, ("claim", 2, 1)), trace(3, a, ("fill", None, 3, 2))]
for j, r in zip(bad, run(bad)):
    assert not r["valid"] and r["index"] == len(j["events"])-1
batch, split, zero = run([trace(3, a, b, half, take),
                          trace(3, a, b, half, ("claim", 1, 1), ("claim", 1, 4)),
                          trace(0, a, b, ("fill", 1, 1, 2), a)])
assert batch == split
assert batch["rows"] == [dict(controller=1, total=10, pending=5, claimable=0, claimed=5, paid=7),
                         dict(controller=2, total=20, pending=10, claimable=10, claimed=0, paid=0)]
assert zero["rows"][0]["pending"] == 15 and zero["rows"][0]["claimable"] == 5
assert zero["rows"][1]["pending"] == 20 and len(zero["rows"]) == 2
mixed = trace(0, a, b)
mixed["events"][1]["id"] = 3
run([mixed, dict(trace(0), rateDen=0), dict(cases[0], actualBps=9)], 2)
print(f"{len(cases)} rational quote comparisons and 15 trace/input checks passed")


quotes = json.loads(Path("examples/oz-quotes.json").read_text())
history = json.loads(Path("examples/oz-execute.json").read_text())
q, tx = run([quotes, history])
assert q == dict(convertToAssets="99", convertToShares="91", previewDeposit="90",
                 previewMint="100", previewWithdraw="93", previewRedeem="98")
assert tx[2] == dict(tx[1], result=None)
assert tx[-1] == dict(wallet="997", reserve="1", treasury="2", supply="0",
                      owned="0", result="99", maxWithdraw="0")
run([dict(quotes, offset=256), dict(quotes, s=str(2**256)), dict(quotes, a="001"),
     dict(quotes, a=101), dict(history, reserve=str(2**256-1))], 2)

admin = json.loads(Path("examples/oz-admin.json").read_text())
states, = run([admin])
assert [s["result"] for s in states] == ["0","0","0","62","50","0","0",None,"0","2","99"]
assert states[7] == dict(states[6], result=None)
assert (states[7]["reserve"], states[7]["totalAssets"]) == ("125", "100")
assert (states[3]["totalSupply"], states[3]["outstanding"]) == ("62","125")
assert states[-1]["alice"]["wallet"] == "100" and states[-1]["bob"]["pendingDeposit"] == "25"
run([dict(admin, alice=str(2**128)), dict(admin,events=[dict(admin["events"][1], viaOperator=True)])], 2)
print("OZ snapshots and traces passed")
