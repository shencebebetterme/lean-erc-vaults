# A cancellation can race a fill

A controller requests a deposit of 100 assets. The vault fills 30. The controller then
requests cancellation of the remaining 70. While that request is pending, the
vault fills 10 more, confirms a refund of 20, then confirms the last 40.
The controller can claim 40 shares and recover 60 assets. At no point can
both kinds of claim spend the same input.

Run the [complete example](../examples/cancellation.json) with
`lake exe vault examples/cancellation.json`. It includes a second controller,
a redemption, a blocked request, operator revocation and a fresh request
before the last refund is collected.

| Step index | Controller 1, deposit | Pending | Normal claimable | Refund claimable | Locked |
| --- | --- | ---: | ---: | ---: | --- |
| 1 | Fill 30 | 70 | 30 | 0 | No |
| 3 | Operator submits cancellation | 70 | 30 | 0 | Yes |
| 4 | Reject a new deposit | 70 | 30 | 0 | Yes |
| 7 | Fill 10 and cancel 20 | 40 | 40 | 20 | Yes |
| 8 | Operator takes the normal claim | 40 | 0 | 20 | Yes |
| 10 | Reject refund by revoked operator | 40 | 0 | 20 | Yes |
| 11 | Controller pulls 20 | 40 | 0 | 0 | Yes |
| 12 | Cancel 40 | 0 | 0 | 40 | No |
| 13 | Accept a fresh deposit of 5 | 5 | 0 | 40 | No |
| 14–15 | Pull 40, then zero | 5 | 0 | 0 | No |

## Specification choices

The [ERC-7887 draft at aaf6c12](https://github.com/ethereum/ERCs/blob/aaf6c12c34e1c832320614835d33ca14b74184fd/ERCS/erc-7887.md)
is pinned to 18 March 2025. It extends the [ERC-7540 lifecycle at c0c9eb3](https://github.com/ethereum/ERCs/blob/c0c9eb341d0f7c290140850af7ce0a2abed58900/ERCS/erc-7540.md).
This profile chooses one asynchronous vault with request ID zero, owner
equal to controller, and a separate position for each controller and
direction. A controller may authorize an operator across both directions.
The amount-free cancellation command covers the entire outstanding input.
While pending, the cancellation blocks new requests for that key. Neither
submitting the cancellation nor settling it pays the user. A separate
authorized claim pulls the refund to a receiver.

The draft's [claim method descriptions](https://github.com/ethereum/ERCs/blob/aaf6c12c34e1c832320614835d33ca14b74184fd/ERCS/erc-7887.md#claimcancelredeemrequest)
and [event declarations](https://github.com/ethereum/ERCs/blob/aaf6c12c34e1c832320614835d33ca14b74184fd/ERCS/erc-7887.md#events)
differ in naming and some unit labels. We follow the declared
`CancelDepositClaim` and `CancelRedeemClaim` events and the claimable views.
A deposit refund pays assets. A redemption refund pays shares.

Several choices follow the Centrifuge implementation. Each settlement may
split input between normal fulfillment and cancellation. Normal fulfillment
can finish a request even after cancellation was requested. The lock clears
exactly when no input remains pending. Earlier refunds can remain claimable
across new requests. A refund claim withdraws the entire available refund,
possibly zero. These policies and the fixed price at par limit the profile.

## Input and output

Use `{"mode":"cancel","id":"0","events":[]}`. Every event includes `op`
and `controller`. All events except `setOperator` also include `side`,
either `deposit` or `redeem`. Unknown fields are rejected. Account labels
are JSON integers from 1 through 4294967295. Quantities are canonical
unsigned decimal **strings** below 2^128. Each live balance is capped
separately. Cumulative totals use arbitrary precision.

| op | Other fields | Effect |
| --- | --- | --- |
| setOperator | operator, enabled (boolean) | The controller grants or revokes authority. Self-approval fails. |
| request | caller, amount | Add positive input to the controller's pending balance. |
| cancel | caller | Lock a positive pending balance. Repeating the request while locked fails. |
| settle | filled, cancelled | Trusted settlement input. Positive cancellation requires a lock. |
| claim | caller, receiver, amount | Pull some or all of the normal output at par. |
| claimCancel | caller, receiver | Pull all available cancelled input. |

`steps` is chronological. Successful claims return the amount as `result`.
Other successes return `"0"`. A rejection has `result: null` and a
`reason`, leaves the state untouched, and allows replay to continue.
Except for operator updates, each step includes the affected key's four
post-call views. In the local EVM fixture, an unauthorized redeem request
without an allowance can first fail a quantity or lock check. The model
preserves that diagnostic order.

`rows` lists keys with at least one accepted action, most recently updated
first. In each row, `posted`, `filled`, `cancelled`, `claimed` and `returned`
are lifetime totals. `starts` counts successful cancellations. `watermark`
is cumulative input posted at the last accepted cancellation, initially
zero. A rejected action contributes nothing.

## What was proved

[Ledger](../Vault/Cancel/Ledger.lean) computes positions.
[History](../Vault/Cancel/History.lean) independently folds accepted inputs
and actual payouts from the journal. For **every** event list and **every**
key, `trace_safe`, `accounted` and `disjoint_bounds` imply

```text
posted    = pending + filled + cancelled
filled    = claimable + claimed
cancelled = claimableCancel + returned
claimed + returned ≤ posted
```

Amounts use the original request unit at par. The proof never sums
unrelated controllers or directions. The identities also hold for every
prefix including rejected calls. `cancellation_window` proves that the
pending flag is true exactly when `filled + cancelled < watermark`. While
locked, the remaining pending amount equals that difference and no new
input has been accepted past the watermark. `refund_requires_cancel`
connects positive refunds to an actual cancellation and settlement.

[Transition lemmas](../Vault/Cancel/Transitions.lean) cover authorization,
operator revocation, isolation of other keys, rollback of every rejection,
lock and unlock rules, and zero payout on a second immediate refund claim.
[Python checks](../tests/test_cancel.py) derive outstanding balances from
cumulative counters. They cover all 4,096 length-four histories over an
eight-operation alphabet, seeded multi-controller histories, boundary cases
and malformed inputs.

## Centrifuge comparison and replay proof

From the repository root, use Elan, Git, Python 3.10+ and Node 24.

```sh
lake build
npm ci --ignore-scripts
npm run test:centrifuge
proofdir="$(mktemp -d)"
node scripts/compare.mjs examples/cancellation.json --certificate "$proofdir/Refund.lean"
lake env lean -DwarningAsError=true "$proofdir/Refund.lean"
```

The [compiler adapter](../tests/centrifuge/compile.mjs) fetches exact Git
objects from [Centrifuge v3.3.0](https://github.com/centrifuge/protocol/tree/051718ed55e3db59ed713596441e1dc837b8d461)
and its [forge-std dependency](https://github.com/foundry-rs/forge-std/blob/1eea5bae12ae557d589f9f0f0edae2faa47cb262/src/interfaces/IERC165.sol).
It caches them under `.centrifuge-src`. Solidity 0.8.28 compiles two
unmodified contracts for a local Cancun EVM.

* [AsyncVault](https://github.com/centrifuge/protocol/blob/051718ed55e3db59ed713596441e1dc837b8d461/src/vaults/AsyncVault.sol#L69-L93)
  and [BaseVaults](https://github.com/centrifuge/protocol/blob/051718ed55e3db59ed713596441e1dc837b8d461/src/vaults/BaseVaults.sol#L266-L288)
  perform controller checks and expose the two ERC-7887 interfaces.
* [AsyncRequestManager](https://github.com/centrifuge/protocol/blob/051718ed55e3db59ed713596441e1dc837b8d461/src/vaults/AsyncRequestManager.sol#L261-L328)
  applies the settlement callback and updates remaining pending balances.
  [Separate refund handlers](https://github.com/centrifuge/protocol/blob/051718ed55e3db59ed713596441e1dc837b8d461/src/vaults/AsyncRequestManager.sol#L462-L516)
  clear and pay the refund balance.

The [adapter](../tests/centrifuge/compare.mjs) checks ERC-165 responses
`0x8bf840e3` and `0xe76cffc7`, cancellation request and claim logs,
payout amounts, receivers and approval changes. After every call it
rereads both directions of each participating controller. Two senders
query the cancellation views. The report compares normalized returns,
revert reasons and the four affected views. In the shared
`NoPendingRequest` case it uses the unchanged pending amount to distinguish
an absent request from an absent cancellation. The raw revert selector is
also reported.

The [saved certificate](../examples/proofs/cancellation.lean) lets Lean's
kernel recompute the literal event history and normalized observations
with `decide +kernel`. It derives safety for every key from that journal.
`scripts/check.sh` rechecks it offline after toolchain installation.
`npm run test:centrifuge` also compares the generated file byte for byte,
rejects a mutated balance, and tests both directions and uint128 limits.
Proof files contain the supplied account labels and amounts.

## Boundaries

[Environment.sol](../tests/centrifuge/Environment.sol) supplies a simulated
registry, transfer hooks, token responses, spoke, escrow and messaging.
It records withdrawals without implementing token balances. Lean records
receiver labels in the journal. The EVM adapter checks payment destinations. Accounts have
sufficient funds, no third-party share allowances and no transfer
restrictions. The simulated hub submits settlement messages directly.
It supplies equal input and output quantities at equal token decimals.
The model trusts controller identities, authorization of hub callbacks
and external message delivery.

Lean rejects over-settlement of an outstanding request. The upstream
manager clamps the pending balance at zero. To keep this assumption
explicit, the comparison refuses such a callback before sending it.
The harness can test partial callback schedules without establishing that
the full hub produces each schedule. Neither the compiler, EVM, adapter,
source provenance nor simulated services have a proof of equivalence.
The ledger theorems establish accounting safety under the stated profile.
They give no liveness, solvency or deployed-contract guarantee.
