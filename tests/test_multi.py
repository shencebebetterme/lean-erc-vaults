"""Independent rational model and raw EVM transcript mutation tests. Standard library only."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from math import ceil, floor
from pathlib import Path
import random
import subprocess


MAX = 2**128-1
BASE = json.loads(Path("examples/multi.json").read_text())
OBS = json.loads(Path("examples/multi.evm.json").read_text())
counts = Counter()


def run(cases, status=0):
    inputs = "".join(json.dumps(t, separators=(",", ":")) + "\n" for t in cases)
    proc = subprocess.run([".lake/build/bin/vault"], input=inputs, text=True,
                          capture_output=True, check=False)
    rows = [json.loads(row) for row in proc.stdout.splitlines()]
    assert proc.returncode == status and len(rows) == len(cases), (proc.returncode, proc.stderr)
    return rows


def check(t, report):
    unit = int(t["sharePrice"])
    prices = {e["asset"]: int(e["price"]) for e in t["entries"]}
    assets = {e["vault"]: e["asset"] for e in t["entries"]}
    wallets = Counter({(f["asset"], f["user"]): int(f["amount"]) for f in t["funds"]})
    supply = {a: sum(wallets[a, u] for u in t["users"]) for a in prices}
    reserve, shares = Counter(), Counter()
    before = sum(supply[a]*prices[a] for a in prices)
    dust = 0
    assert len(report["steps"]) == len(t["events"])
    for idx, (c, row) in enumerate(zip(t["events"], report["steps"])):
        op, user, receiver, amount = c["op"], c["caller"], c["receiver"], int(c["amount"])
        a = assets[c["vault"]]
        price = prices[a]
        incoming = op in ("deposit", "mint")
        by_assets = op in ("deposit", "withdraw")
        n = Fraction(amount*price, unit) if by_assets else Fraction(amount*unit, price)
        result = floor(n) if op in ("deposit", "redeem") else ceil(n)
        cash, lot = (amount, result) if by_assets else (result, amount)
        loss = (cash*price - lot*unit) * (1 if incoming else -1)
        assert 0 <= loss < (unit if by_assets else price)
        reason = None
        if incoming:
            if cash > wallets[a, user]:
                reason = "funds"
            elif lot + shares.total() >= 2**256:
                reason = "overflow"
            else:
                reserve[a] += cash
                wallets[a, user] -= cash
                shares[receiver] += lot
        elif c["owner"] != user:
            reason = "unauthorized"
        elif lot > shares[user]:
            reason = "shares"
        elif cash > reserve[a]:
            reason = "liquidity"
        else:
            reserve[a] -= cash
            wallets[a, receiver] += cash
            shares[user] -= lot
        counts[reason or op] += 1
        if reason:
            expected = dict(reason=reason, result=None)
        else:
            dust += loss
            expected = dict(assets=str(cash), shares=str(lot), result=str(result))
        for token in prices:
            assert supply[token] == reserve[token] + sum(wallets[token, u] for u in t["users"])
        expected.update(supply=str(shares.total()), dust=str(dust),
                        holders=[str(shares[u]) for u in t["users"]],
                        reserves=[str(reserve[a]) for a in prices],
                        wallets=[[str(wallets[a, u]) for u in t["users"]] for a in prices])
        assert expected == row, (idx, c, expected, row)
    backing = sum(reserve[a]*prices[a] for a in prices)
    after = sum(wallets[a, u]*p for a, p in prices.items() for u in t["users"]) + shares.total()*unit
    assert backing == shares.total()*unit + dust and before == after + dust
    assert report == dict(steps=report["steps"], backing=str(backing), dust=str(dust),
                          outsideBefore=str(before), outsideAfter=str(after))


def call(vault, op, amount, caller, receiver, owner=None):
    out = dict(op=op, vault=vault, amount=str(amount), caller=caller, receiver=receiver)
    if op in ("withdraw", "redeem"):
        out["owner"] = caller if owner is None else owner
    return out


def histories():
    yield BASE
    yield dict(BASE, events=[])
    yield dict(BASE, shareSupports=None, entries=[dict(e, lookup=None) for e in BASE["entries"]])
    # Two entries can each issue almost 2^256 shares. A shared supply cannot hold both.
    yield dict(BASE, sharePrice="1",
               entries=[dict(e, price=str(MAX)) for e in BASE["entries"]],
               funds=[dict(f, amount=str(MAX)) for f in BASE["funds"]],
               events=[call(101, "deposit", MAX, 1, 1), call(102, "deposit", MAX, 2, 2),
                       call(102, "withdraw", MAX, 1, 2), call(101, "redeem", MAX, 1, 2)])
    yield dict(BASE, sharePrice=str(MAX),
               entries=[dict(e, price="1") for e in BASE["entries"]],
               events=[call(101, "mint", MAX, 1, 1), call(102, "deposit", 1, 2, 2)])
    ops = ("deposit", "mint", "withdraw", "redeem")
    alphabet = [call(v, op, n, caller, 3-caller)
                for v, caller in [(101, 1), (102, 2)]
                for op, n in zip(ops, (7, 7, 3, 5))]
    for seq in product(alphabet, repeat=4):
        yield dict(BASE, events=seq)
    rng = random.Random(7575)
    for i in range(64):
        users = [2, 1, 2**32-1, 3]
        entries = BASE["entries"] + [dict(vault=103, asset=13, share=900, supports=True,
                                          lookup=None, price="1")]
        if i % 2:
            entries.append(dict(vault=104, asset=14, share=900, supports=True, lookup=104, price="1"))
        rng.shuffle(entries)
        entries = [dict(e, price=str(rng.randint(1, 17))) for e in entries]
        funds = [dict(user=u, asset=e["asset"], amount=str(rng.randint(10, 150)))
                 for e in entries for u in users]
        es = [call(rng.choice(entries)["vault"], rng.choice(ops), rng.randrange(21),
                   rng.choice(users), rng.choice(users), rng.choice(users) if i % 5 == 0 else None)
              for _ in range(64)]
        yield dict(BASE, entries=entries, users=users, sharePrice=str(rng.randint(1, 17)),
                   funds=funds, events=es)


def mutate(obj, path, value):
    result = cur = deepcopy(obj)
    for k in path[:-1]:
        cur = cur[k]
    cur[path[-1]] = value
    return result


def invalid():
    yield json.loads(Path("examples/multi-invalid.json").read_text())
    for path, values in [
        (["shareSupports"], [False, 1, "true"]), (["sharePrice"], ["0", "01", 5, str(MAX+1)]),
        (["users"], [[], [1, 1], [1, 2, 0], [1, 2, 2**32], [1, 2, 12], [1, 2, 900]]),
        (["entries"], [[], BASE["entries"][:1]]), (["entries", 0, "price"], ["0", "1.5", "-1"]),
        (["entries", 0, "vault"], [102, 900]), (["entries", 0, "lookup"], [102, 0, False]),
        (["entries", 0, "asset"], [12, 101]), (["entries", 0, "supports"], [False, None]),
        (["funds", 0, "user"], [3, "1"]), (["funds", 1, "asset"], [99]),
        (["funds"], [BASE["funds"]*2, BASE["funds"] + [dict(user=2, asset=11, amount=str(MAX))]]),
        (["events", 0, "op"], ["approve", "Deposit"]), (["events", 0, "vault"], [100, "101"]),
        (["events", 0, "amount"], [0, "-1", "00", str(MAX+1)]),
        (["events", 0, "owner"], [1]), (["events", 0, "receiver"], [3]),
        (["events", 1, "owner"], [3]), (["feeBps"], [0])]:
        for value in values:
            yield mutate(BASE, path, value)
    for path in [["entries", 0, "lookup"], ["events", 1, "owner"], ["shareSupports"]]:
        obj = deepcopy(BASE)
        cur = obj
        for k in path[:-1]:
            cur = cur[k]
        del cur[path[-1]]
        yield obj


def tampered():
    calls = OBS["calls"]
    log = calls[0]["logs"]
    for path, value in [
        (["addresses", "1"], OBS["addresses"]["2"]), (["addresses", "2"], "0x" + "0"*40),
        (["addresses", "1"], "0x" + "g"*40), (["addresses", "999"], "0x" + "5"*40),
        (["calls"], calls[:-1]), (["calls"], calls + calls[:1]),
        (["calls", 0, "data"], calls[0]["data"] + "00"), (["calls", 0, "from"], calls[1]["from"]),
        (["calls", 0, "to"], calls[1]["to"]), (["calls", 0, "returnData"], "0x08"),
        (["calls", 1, "returnData"], calls[5]["returnData"]), (["calls", 1, "logs"], log),
        (["calls", 0, "logs"], list(reversed(log))), (["calls", 0, "logs"], log[1:]),
        (["calls", 0, "logs", 0, "address"], log[1]["address"]),
        (["calls", 0, "logs", 1, "topics", 2], log[0]["topics"][1]),
        (["calls", 0, "logs", 2, "data"], log[2]["data"][:-1] + "9"),
        (["observed", "steps", 3, "holders", 1], "6"), (["observed", "dust"], "11"),
        (["request", "events", 0, "amount"], "8")]:
        yield mutate(OBS, path, value)


cases = list(histories())
for t, report in zip(cases, run(cases)):
    check(t, report)
assert set(counts) == {"deposit", "mint", "withdraw", "redeem", "liquidity", "shares",
                       "unauthorized", "funds", "overflow"}
bad = list(invalid())
changed = list(tampered())
for t, report in zip(bad + changed, run(bad + changed, 2)):
    assert "error" in report, (t, report)
assert OBS["request"] == BASE and OBS["observed"] == run([BASE])[0]
assert run([OBS]) == [dict(checked=9, reverted=4, dust="12", share=OBS["addresses"]["900"])]
print(f"ERC-7575 matched {len(cases)} histories and {counts.total()} calls. "
      f"Rejected {len(bad)} malformed requests and {len(changed)} transcript mutations.")
