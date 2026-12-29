"""Offline counterexamples and exact rational replay for the accrual CLI."""
from copy import deepcopy
from fractions import Fraction
from json import dumps, loads
from math import floor
from pathlib import Path
from random import Random
from subprocess import run


def check(doc, code=0):
    p = run([".lake/build/bin/vault"], input=dumps(doc) + "\n",
            capture_output=True, text=True)
    assert p.returncode == code, (p.returncode, p.stdout, p.stderr)
    return loads(p.stdout)


trace = loads(Path("examples/accrual.evm.json").read_text())
assert check(trace) == {"checked": 8}
bad = loads(Path("examples/accrual-invalid.json").read_text())
assert check(bad, 1)["mismatch"] == 3
for key, value in trace["observed"][0].items():
    changed = deepcopy(trace)
    changed["observed"][0][key] = False if value is True else str(int(value) + 1)
    assert check(changed, 1)["mismatch"] == 0
assert check(dict(trace, observed=trace["observed"][:-1]), 1)["mismatch"] == 7
assert check(dict(trace, observed=trace["observed"] * 2), 1)["mismatch"] == 8
sample = trace["input"]
for patch in [dict(assets="0"), dict(assets=str(2**128)), dict(time=str(2**64)),
              dict(interestBps="01"), dict(managementBps=200), dict(performanceBps="10001"),
              dict(ticks=[]), dict(ticks=[dict(time="1", loss="-1")]), dict(typo="0")]:
    assert "error" in check({**sample, **patch}, 2)

rng = Random(7540)
for _ in range(24):
    capital = rng.randrange(1, 2**112)
    interest, management, performance = (rng.randrange(10001) for _ in range(3))
    ticks = [dict(time=str(rng.randrange(-1, 2) + i * 123456), loss=str(rng.randrange(2**91)))
             for i in range(1, 51)]
    frames = check(dict(sample, assets=str(capital), interestBps=str(interest),
                        managementBps=str(management), performanceBps=str(performance), ticks=ticks))
    assets = mark = capital
    income = losses = mgmt = perf = time = 0
    for t, row in zip(ticks, frames, strict=True):
        now, loss = int(t["time"]), int(t["loss"])
        basis = Fraction(assets * (now - time), 365 * 86400 * 10000)
        gain = floor(basis * interest)
        accepted = now > time and loss <= assets + gain < 2**128 and income + gain < 2**128
        if accepted:
            income += gain
            losses += loss
            assets += gain - loss
            charge = min(assets, floor(basis * management))
            mgmt += charge
            assets -= charge
            bonus = floor(Fraction(max(assets - mark, 0) * performance, 10000))
            perf += bonus
            mark = max(assets, mark)
            assets -= bonus
            time = now
        assert assets + losses + mgmt + perf == capital + income
        assert row == dict(accepted=accepted, time=str(time), totalAssets=str(assets),
                           totalSupply=str(capital), mark=str(mark), income=str(income),
                           losses=str(losses), management=str(mgmt), performance=str(perf),
                           treasury=str(mgmt + perf))
print("Accrual trace, CLI failures and 1200 rational checkpoints checked")
