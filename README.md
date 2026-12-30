# Lean ERC Vaults

Reconcile vault shares, fees, withdrawals and cancellations with recorded contract calls and token transfers.

[中文说明](README.zh-CN.md) · [Vault CLI](#run-the-vault-checks) · [Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-erc-vaults) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **The vault reported a refund of 20. The receiver got 40. Both token supplies still balanced.**

When a cancellation overlaps a partial fill, reconcile each transfer against the refunds the vault approved. In this local EVM experiment a [substitute escrow](tests/custody/Escrow.sol) transfers the same refund twice.

## Detecting a double refund during partial fills

With [Lean 4.35.0](lean-toolchain), Lake and Python 3.10+ installed, run these commands offline from the repository root. The Python verifier uses only the standard library. No EVM is needed.

```sh
lake build
python3 -S scripts/verify_custody.py examples/custody.evm.json \
  --verify examples/proofs/custody.lean

# Counterexample, expected exit 1
python3 -S scripts/verify_custody.py examples/custody-double-refund.evm.json \
  --verify examples/proofs/custody-double-refund.lean
```

The [original run](examples/custody.evm.json) exits 0 with `prefixes` equal to 22, counting the initial state and 21 calls. The [fault run](examples/custody-double-refund.evm.json) exits 1 with `refund transfer mismatch`. Inspect `steps[7].call.logs`, counting from zero. There are three logs instead of two. The extra ERC-20 `Transfer` brings `receiverAssets` to 40 instead of 20.

Check the escrow before accepting this refund. The controller posted 70 assets and then 30. After the vault filled 30, the controller requested cancellation and claimed 24 shares for 12 of those assets. The next settlement filled another 10 and approved just 20 for refund. Even with the extra transfer, 24 shares plus 40 assets come to only 104 share units. The original 100 assets were worth 200 shares.

In the [refusal certificate](examples/proofs/custody-double-refund.lean), `overpaid` proves that refunds exceeded approved cancellations after eight calls. `violation` uses that counterexample to refute the claim that every prefix satisfies `Balanced`. The table compares the closing amounts in the complete recordings.

| Recording | Fill and refund approved while locked | Final shares received | Final assets refunded |
| --- | --- | ---: | ---: |
| [Original](examples/custody.evm.json) | 10 and 20 | 102 | 64 |
| [More filled before cancellation completes](examples/custody-late-fill.evm.json) | 18 and 12 | 118 | 56 |
| [Duplicate transfer](examples/custody-double-refund.evm.json) | 10 and 20 | 102 | 84 |

Both accepted schedules have 21 calls, including four reverts. Both post
115 assets in total. A fresh deposit of 15 arrives before the previous
refund of 40 is collected. The [checker](scripts/verify_custody.py)
compares the ABI calls, success flags, return or revert bytes, ordered logs
and twelve getter values before the run and after each call.

### Issue and verify custody certificates

```sh
out="$(mktemp -d)"
python3 scripts/verify_custody.py examples/custody.evm.json --write "$out/Proof.lean"
python3 scripts/verify_custody.py examples/custody.evm.json --verify "$out/Proof.lean"
python3 scripts/verify_custody.py examples/custody-late-fill.evm.json
status=0
python3 scripts/verify_custody.py examples/custody-double-refund.evm.json --verify examples/proofs/custody-double-refund.lean || status=$?
test "$status" -eq 1
```

Exit 0 means agreement. Exit 1 reports the first mismatch. A duplicate
positive refund transfer at index 7 produces a [proof of rejection](examples/proofs/custody-double-refund.lean)
with `--write`, and its verification also exits 1. Other mismatches
produce diagnostics only. Invalid input, stale proofs and tool errors exit
2. Both certificate commands reconstruct source from the typed record,
bind the original JSON bytes by SHA-256 outside Lean and run Lean with
`--trust=0` on fresh source only. Verification compares the supplied file
byte for byte first. Writing requires a new path.

The [positive certificate](examples/proofs/custody.lean) invokes
[`every_prefix`](Vault/Custody/History.lean). It sums actual ERC-20 transfers
and vault settlement events independently at each prefix. Refunds cannot
exceed cancellations. Shares paid cannot exceed twice the filled assets.
The proof reconciles both balances, open claims, escrow backing and the
cancellation lock. `no_repeat` rules out paying a drained balance again
until another matching settlement. `observed_rollback` gives unchanged
readings and empty logs on reverts.

Use a UTF-8 `custody-evm` object of at most 1 MiB with an initial reading
and 1–64 steps. Follow the example keys exactly. Action amounts are
canonical unsigned decimal uint64 strings. The [ABI model](Vault/Custody/Abi.lean)
uses the fixed local deployment and unpacks three amounts across a word
boundary in the 81-byte callback. The model assumes bounded, authorized
callbacks, request ID zero, one deposit owner, a distinct receiver, two
shares per asset, 1,000 owner assets and 2,000 prefunded shares. These are
fixture policies beyond the [ERC lifecycle](docs/cancellation.md).
The host supplies JSON and ABI decoding, complete observations, deployment
identity and getter results. The proof covers the record. It gives no
bytecode equivalence, live-chain, redemption or variable-price guarantee.

### Capture the calls on a local EVM

To recapture all three records, use Node 24 and Git. The runner compiles
unmodified Centrifuge v3.3.0 AsyncVault and AsyncRequestManager plus
OpenZeppelin v5.7.0 ERC20Mock tokens on an in-process Cancun EVM. The
[local substitute escrow](tests/custody/Escrow.sol) injects the fault.
The registry, gateway and spoke are also local test fixtures. The
[comparison](tests/custody/run.mjs) covers 461 matching calls with 113
reverts and a separate 21-call fault run. The [offline tests](tests/test_custody.py)
reject 571 mutations and 20 malformed or unsupported records.

```sh
npm ci --ignore-scripts
npm run test:custody
out="$(mktemp -d)"
node tests/custody/capture.mjs "$out/custody.evm.json" "$out/custody-late-fill.evm.json" "$out/custody-double-refund.evm.json"
```

## Run the vault checks

Model vault deposits, redemptions, asynchronous claims and cancellations in Lean 4. Check share accounting against recorded contract calls and receipts. Interest, fees and high-water marks follow explicit model policies beyond the ERC interfaces.

```sh
lake build
lake exe vault examples/multi.json
lake exe vault examples/multi.evm.json
lake exe vault examples/quotes.json
lake exe vault examples/batch.json
lake exe vault examples/cancellation.json
scripts/check.sh
```

Elan can install Lean. There are no external Lean dependencies. With no file,
`.lake/build/bin/vault` reads JSON lines. In `async`, invalid transitions produce
`valid:false` with a zero-based index and the last accepted state (exit 0).
Invalid model parameters or malformed required fields produce an error (exit 2).

## Interest, management fees and high-water marks

A vault opens with 10,000 assets and 10,000 shares. After a year it earns
1,000, pays 200 for management and pays 160 on the remaining 800 gain.
The high-water mark is 10,800. After a loss, assets recover from 9,492 to
10,252 before performance fees. The old mark still stands. Charging 20%
of that 760 recovery would take 152 too much.

```sh
.lake/build/bin/vault examples/accrual.json
.lake/build/bin/vault examples/accrual.evm.json
.lake/build/bin/vault examples/accrual-invalid.json  # mismatch at index 3, exit 1
python3 scripts/verify_accrual.py examples/accrual.json examples/accrual.evm.json examples/proofs/accrual.lean
```

The [input](examples/accrual.json) uses canonical unsigned decimal strings.
Times are uint64 seconds. Loss and positive initial capital fit uint128.
Rates are 0–10,000 basis points. Each checkpoint uses opening assets times
annual rate times elapsed seconds divided by 315,360,000,000, rounded down,
for both interest and management. Subtract losses after interest, cap
management at remaining assets, then charge the floored performance fee
only on amounts above the old mark. Raise the mark to the larger of its
old value and assets before performance fees, even when the fee rounds to
zero. Checkpoint frequency can affect compounding and rounding.
Non-increasing time, uncovered loss or uint128 overflow of assets before
loss or cumulative income reverts the whole checkpoint. Replay continues.

[Ledger.lean](Vault/Accrual/Ledger.lean) proves for arbitrary histories that
assets + losses + both fees = initial assets + income at every step
(`every_frame`, performance rate ≤ 10,000), and accepted times cannot be
reused even with a different reported loss (`no_repeat_time`). The sum of
assessed gains equals the increase in the mark (`unique_basis`).
Total performance fees cannot exceed a single floored
charge on that increase (`aggregate_cap`). The per-frame theorem `every_reading`
also covers rejected calls, fixed supply and the treasury balance.

The [record](examples/accrual.evm.json) in `accrual-evm` mode contains the
deposit, each checkpoint's calldata, return or revert bytes, ordered logs and
ten observed fields per checkpoint. A retry with a different loss can leave
every balance unchanged. Its calldata still has to match. [Abi.lean](Vault/Accrual/Abi.lean)
reconstructs these transactions for the fixed local deployment and proves
that summing the underlying token's fee transfers yields the final treasury
balance (`treasury_balance`). The older `accrual-trace` mode checks only
the normalized fields and cannot be used for these certificates.

After `lake build`, [the verifier](scripts/verify_accrual.py) uses only Python's
standard library and Lean. It rejects duplicate keys, compares the request
with the embedded input and replays the whole record. It then rebuilds the
[certificate](examples/proofs/accrual.lean) from the actual readings and
decoded ABI words, compares every byte and runs Lean only on its own fresh
copy. SHA-256 digests of both original files are checked by the verifier
outside Lean. Even an extra newline requires a new certificate.

```sh
out="$(mktemp -d)"
python3 scripts/verify_accrual.py --write examples/accrual.json examples/accrual.evm.json "$out/Report.lean"
python3 scripts/verify_accrual.py examples/accrual.json examples/accrual.evm.json "$out/Report.lean"
```

To reproduce the EVM observations, add Node 24 and Git. Output paths for
proofs must be new.

```sh
npm ci --ignore-scripts
npm run test:accrual
out="$(mktemp -d)"
node scripts/compare.mjs examples/accrual.json --certificate "$out/Report.lean" > "$out/trace.json"
python3 scripts/verify_accrual.py examples/accrual.json "$out/trace.json" "$out/Report.lean"
```

The checker exits 0 for agreement including modeled reverts, 1 for the first
different frame, call, length or certificate, and 2 for invalid input or
tool failure. [Offline regressions](tests/test_accrual_evidence.py) mutate
221 records and test proof substitution. The [differential test](tests/accrual/run.mjs)
exercises 125 checkpoints including 21 reverts, isolated income overflow,
zero-rounded bonuses and the uint64 clock limit.
The [Solidity fixture](tests/oz/Accrual.sol) uses OpenZeppelin
v5.7.0 ERC-4626 deposit and balance reads, mock token mint/burn and actual
fee transfers on a local EVM. The fee policy is specific to this fixture.
ERC-4626 supplies the vault interface. Assume fixed shares after deposit,
a trusted clock and loss feed, and no outside transfers. The kernel checks
the declared profile, literal observations, decoded transactions and the
fee reconciliation. JSON/ABI extraction, fixture identity and getter reads
remain trusted. A consistent trace does not establish where it came from.
Bytecode correctness, access control, variable supply and live-chain data
are outside the claim.

## ERC-7575 shared shares across assets

In [a nine-call replay](examples/multi.json), Alice deposits seven A for
Bob. His eight shares buy ten B at the quoted price. The B vault has zero
liquidity, so redemption reverts. After funding B, Bob can spend those
same shares. [Check the EVM transcript](examples/multi.evm.json) offline
with the second example above, or inspect the [kernel proof](examples/proofs/multi.lean).

[The profile and proof guide](docs/multi.md) separates ERC-7575 discovery
and receiver/owner rules from the model's fixed prices. [Accounting.lean](Vault/Multi/Accounting.lean)
proves per-asset conservation and the common supply identity without price
assumptions. Fixed positive prices additionally explain all changes in
aggregate wallet and share value by rounding, including the 12 units left
in this example. A [price-change counterexample](tests/Examples.lean)
shows why the assumption matters.

Run `npm ci --ignore-scripts && npm run test:multi` with Node 24 and Git to
recreate the local EVM run. The [test contracts](tests/multi/Multi.sol)
cover a direct-owner, external-share subset. They omit delegated exits,
limits, fees, yield and oracle verification.

## ERC-7887 cancellation and Centrifuge

What happens if a vault continues filling a request while the controller
is trying to cancel it? In [cancellation.json](examples/cancellation.json)
the controller requests 100 assets, sees 30 filled and requests cancellation.
Another 10 fill. Two separate pulls recover 20 and 40 assets. The controller
can claim 40 shares at par. A new deposit of 5 is already pending by the
time the final refund is collected.

[The cancellation profile](docs/cancellation.md) extends ERC-7540 at ID
zero. It handles both directions, multiple controllers, revocable operators,
partial settlement and repeated claims. Rejected calls roll back and replay
continues. [History proofs](Vault/Cancel/History.lean) show exactly when
the lock is active and bound ordinary claims plus refunds by accepted input
for every controller and direction, across arbitrary histories.

After `npm ci --ignore-scripts`, run `npm run test:centrifuge` for the
local EVM comparison against Centrifuge v3.3.0. The tests use the upstream
vault and request manager with simulated external services and a fixed
price at par. Run `node scripts/compare.mjs examples/cancellation.json`
or inspect the [kernel-checked replay](examples/proofs/cancellation.lean).

## OpenZeppelin differential tests

[Reproduce the Solidity comparison](docs/openzeppelin.md) or try
`lake exe vault examples/oz-execute.json`. The OZ modes include separate
entry and exit fees, decimal offsets, uint256 checks, actual token transfers
and rollback in the reference ledger. Run `npm ci --ignore-scripts && npm test`
with Node 24 and Git to include EVM tests.

[Compare your own JSON and export a kernel-checked report](docs/openzeppelin.md#compare-your-own-input-and-export-a-proof).
Run `node scripts/compare.mjs examples/oz-execute.json` for the observed
EVM balances and revert selectors. Add `--certificate Report.lean` to create
a replayable proof in a new file. The same command supports all four OZ modes.
Inspect the [saved Epoch proof](examples/proofs/epoch.lean) or run
`scripts/check.sh` to recheck [all saved proofs](examples/proofs) without Node.

Use `lake exe vault examples/oz-admin.json` for a two-controller ERC-7540
Admin trace with blended rates, operator checks and a rejected fulfillment.

The [Epoch strategy](docs/openzeppelin.md#erc-7540-epoch) uses nonzero
request IDs. Try `lake exe vault examples/oz-epoch.json` for out-of-order
fulfillment, FIFO eligibility, changing residual prices and the last claim.

For ERC-4626, CI [extracts 14 arithmetic expressions from solc](docs/openzeppelin.md#from-compiler-output-to-checked-expressions).
Lean proves the value and arithmetic guards agree with the executable model.
[Stateful pricing](Vault/OZ/Rate.lean) also proves the adjusted share price
cannot decrease within a closed, single-caller history at fixed fees.

## Synchronous quotes

[ERC-4626](https://eips.ethereum.org/EIPS/eip-4626) leaves room for different
pricing policies. [Sync.lean](Vault/Sync.lean) uses one virtual asset and
one virtual share (offset zero), giving a 1:1 empty pool. Both fee-free
conversions round down. Input `a` is assets, `s` is shares. All four quotes
are independent, successful calls against the same snapshot. Execution may
discount the quoted fee. Fees are in basis points of the net asset amount.

| Operation | Calculation | Bound proved by preview_bounds |
| --- | --- | --- |
| Deposit a | Remove fee, floor to shares | preview ≤ actual |
| Mint s | Ceiling to assets, add fee | actual ≤ preview |
| Withdraw a | Add fee, ceiling to shares | actual ≤ preview |
| Redeem s | Floor to assets, remove fee | preview ≤ actual |

`fee_accounting` proves that net assets plus the rounded fee on the total
equal the gross amount. `roundtrip` bounds deposit followed by redemption
at an unchanged rate. Compare the [a16z properties](https://github.com/a16z/erc4626-tests)
and [OpenZeppelin formulas](https://docs.openzeppelin.com/contracts/5.x/erc4626).
[Tests](tests/test_cli.py) compare 768 cases to an independent Python
rational calculation, including numbers above machine word size.

## Asynchronous ledger

[ERC-7540](https://ercs.ethereum.org/ERCS/erc-7540) distinguishes pending,
claimable and claimed amounts. A trace models one direction and one ID.
Use assets as input and shares as output for deposits, the reverse for
redemptions. Async previews are unavailable. The caller supplies one positive,
fixed net output/input ratio for the entire trace. There is no extra async fee.

| Event | Rule |
| --- | --- |
| request | Add positive input for the controller. A nonzero batch closes to new requests on its first fill. |
| fill | Release num/den of remaining pending input. For nonzero IDs the controller must be null and every row must divide exactly. For ID zero name one controller. |
| claim | Consume positive claimable input only. Output is the change in floor of cumulative claimed input times the rate. |

In [batch.json](examples/batch.json) the half fill releases 5 and 10 units.
Controller 1 takes 5 and receives 7. Another claim by controller 1 fails until
a new fill. Inspect [the transitions](Vault/Async.lean) and [proofs](Vault.lean).
`trace_balanced` maintains total = pending + ready + claimed per row.
`pro_rata` proves the batch map and exact fraction. `aggregate_zero`,
`claim_consumes`, `no_skip`, `no_double_claim`, `payout` and `common_rate`
describe aggregation, consumption and cumulative pricing.

The strict divisibility and batch closure rules are policy choices.
A host combining books must enforce a vault-wide ID mode, trusted controller
authorization and one book per direction/ID. The model uses unbounded
naturals. It excludes contract execution, transfer limits, token balances,
yield, reentrancy and solvency. [OpenZeppelin's async strategies](https://docs.openzeppelin.com/community-contracts/erc7540)
allow other rate policies. No Solidity implementation is certified here.

## Proof checks

`scripts/check.sh` runs [the dependency audit](tests/Audit.lean) and replays
the library and CLI modules with `leanchecker`. The audit checks every
imported project theorem, including private and generated lemmas. It
rejects additional axiom declarations and dependencies outside `propext`,
`Classical.choice` and `Quot.sound`.
