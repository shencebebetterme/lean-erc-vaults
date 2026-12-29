"""Compare every cancellation observation against cumulative journal counters.

The oracle derives all three outstanding balances by subtraction and represents
the pending lock by the request watermark at the most recent cancellation.
"""
import json
import random
import subprocess
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

MAX = 2**128 - 1
counts = Counter()


def run(cases, code=0):
    result = subprocess.run([".lake/build/bin/vault"], text=True, capture_output=True,
                            input="".join(json.dumps(j) + "\n" for j in cases))
    assert result.returncode == code, (result.stderr, result.stdout[:300])
    out = list(map(json.loads, result.stdout.splitlines()))
    assert len(out) == len(cases)
    return out


def view(a):
    spent = a["filled"] + a["cancelled"]
    return dict(pending=str(a["posted"] - spent),
                pendingCancel=spent < a["watermark"],
                claimable=str(a["filled"] - a["claimed"]),
                claimableCancel=str(a["cancelled"] - a["returned"]))


def apply(a, e, allowed):
    op = e["op"]
    n = int(e.get("amount", 0))
    state = view(a)
    p, ready, refund = (int(state[k]) for k in ("pending", "claimable", "claimableCancel"))
    assert 0 <= min(p, ready, refund) <= max(p, ready, refund) <= MAX
    locked = state["pendingCancel"]
    if not allowed and (op != "request" or e["side"] != "redeem"):
        return "unauthorized"
    if op == "request":
        if not n:
            return "zero"
        if locked:
            return "pendingCancellation"
        if n > MAX-p:
            return "overflow"
        if not allowed:
            return "unauthorized"
        a["posted"] += n
    elif op == "cancel":
        if not p:
            return "noPending"
        if locked:
            return "pendingCancellation"
        a["starts"] += 1
        a["watermark"] = a["posted"]
    elif op == "settle":
        f, c = int(e["filled"]), int(e["cancelled"])
        if not p:
            return "noPending"
        if c and not locked:
            return "noCancellation"
        if f+c > p:
            return "excessSettlement"
        if f > MAX-ready or c > MAX-refund:
            return "overflow"
        a["filled"] += f
        a["cancelled"] += c
    elif op == "claimCancel":
        a["returned"] = a["cancelled"]
        return refund
    else:
        assert op == "claim"
        if n > ready:
            return "excessClaim"
        a["claimed"] += n
        return n
    return 0


def check(case, out):
    sums = defaultdict(Counter)
    touched = set()
    operators = defaultdict(set)
    assert len(case["events"]) == len(out["steps"])
    for i, (e, actual) in enumerate(zip(case["events"], out["steps"])):
        c = e["controller"]
        balances = {}
        if e["op"] == "setOperator":
            agent = e["operator"]
            result = "selfOperator" if agent == c else 0
            if agent != c:
                fn = operators[c].add if e["enabled"] else operators[c].discard
                fn(agent)
        else:
            k = (c, e["side"])
            sender = e.get("caller", c)
            result = apply(sums[k], e, sender == c or sender in operators[c])
            if isinstance(result, int):
                touched.add(k)
            balances = view(sums[k])
        if isinstance(result, int):
            expected = dict(result=str(result))
            counts["ok"] += 1
        else:
            expected = dict(result=None, reason=result)
            counts[result] += 1
        assert expected | balances == actual, (case, i, expected, balances, actual)
    rows = {(r["controller"], r["side"]): r for r in out["rows"]}
    assert len(rows) == len(out["rows"]) and rows.keys() == touched
    for k, row in rows.items():
        names = ("posted", "filled", "cancelled", "claimed", "returned", "starts", "watermark")
        expected = {name: str(sums[k][name]) for name in names}
        assert row == dict(controller=k[0], side=k[1], **view(sums[k]), **expected)


def trace(*events):
    return dict(mode="cancel", id="0", events=events)


def action(op, amount=1, cancelled=0, side="deposit", controller=1, caller=1):
    event = dict(op=op, side=side, controller=controller)
    if op == "settle":
        return dict(event, filled=str(amount), cancelled=str(cancelled))
    event["caller"] = caller
    if op in ("claim", "request"):
        event["amount"] = str(amount)
    if op in ("claim", "claimCancel"):
        event["receiver"] = 3
    return event


post = action("request", 2)
cancel = action("cancel")
pull = action("claimCancel")
alphabet = [post, cancel, pull, action("claim"), action("settle"),
            action("settle", 0, 1), action("settle", 1, 1), action("settle", 3)]
cases = [trace(*events) for events in product(alphabet, repeat=4)]
cases += [trace(), json.loads(Path("examples/cancellation.json").read_text()),
          trace(action("request", MAX), post, action("settle", MAX), post,
                action("settle", 2), action("claim", MAX), cancel, action("settle", 0, 2),
                action("request", MAX), cancel, action("settle", 0, MAX), pull,
                action("settle", 0, MAX), pull, pull)]
rng = random.Random(7887)
for _ in range(96):
    events = []
    for _ in range(64):
        op = rng.choice(["setOperator", "request", "request", "claim", "claimCancel",
                         "cancel", "settle", "settle", "settle"])
        c = rng.choice([1, 2, 2**32-1])
        if op == "setOperator":
            events.append(dict(op=op, controller=c, operator=rng.choice([c, 3, 4]),
                               enabled=rng.choice([True, False])))
        else:
            events.append(action(op, rng.randrange(6), rng.choice([0, 0, 1, 2]),
                                 rng.choice(["deposit", "redeem"]), c, rng.choice([c, c, 3, 4])))
    cases.append(trace(*events))
for case, out in zip(cases, run(cases)):
    check(case, out)

invalid = [dict(trace(), id=x) for x in ("1", "00", 0, None)]
invalid += [trace(dict(post, amount=x)) for x in (2, "00", "2.5", "-1", str(MAX+1))]
invalid += [trace(dict(post, caller=x)) for x in (0, -1, 1.5, "1", 2**32)]
invalid += [dict(trace(), owner=1), trace(dict(cancel, amount="1")), trace(dict(pull, receiver=0)),
            trace(dict(post, op="mint")), trace(dict(cancel, side="stake")),
            trace(dict(action("settle"), caller=1)), trace(dict(action("settle"), filled=0)),
            trace(dict(op="setOperator", controller=1, operator=2, enabled="true"))]
for case, row in zip(invalid, run(invalid, 2)):
    assert "error" in row, (case, row)
assert set(counts) == {"ok", "zero", "overflow", "pendingCancellation", "noPending",
                       "noCancellation", "excessSettlement", "excessClaim", "unauthorized", "selfOperator"}
print(f"ERC-7887 matched {len(cases)} histories, {counts.total()} calls and {len(invalid)} malformed inputs")
