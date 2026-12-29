# Shared shares and local liquidity

[中文](multi.zh-CN.md) · [Project](../README.md)

Can someone enter through asset A and redeem the shares for B?
The [nine-call example](../examples/multi.json) first shows a failure.
Bob has eight shares, enough to request ten B. The B vault holds zero B.
After Bob funds B in return for shares issued to Alice, Bob spends his
original shares through B. Both vaults use one external share ledger.

```sh
lake build
lake exe vault examples/multi.json
lake exe vault examples/multi.evm.json
lake env lean -DwarningAsError=true examples/proofs/multi.lean
```

The first command after the build runs the abstract ledger. The second
reconstructs ABI bytes and balances for the saved local EVM run, checking
nine calls including four reverts. The last replays the normalized
observations in the Lean kernel. All three run offline with Lean installed.

## Walkthrough

A, B and the share are worth 6, 4 and 5 units per smallest token unit
respectively. The first deposit buys ⌊7 × 6 / 5⌋ = 8 shares.
The vault retains 42 − 40 = 2 units of rounding value.

| Step | Operation | Result | A, B reserves | Alice, Bob shares | Retained value |
| ---: | --- | --- | --- | --- | ---: |
| 0 | Alice deposits 7 A for Bob | Issue 8 | 7, 0 | 0, 8 | 2 |
| 1 | Bob redeems 8 via B | Insufficient B | 7, 0 | 0, 8 | 2 |
| 2 | Bob mints 7 for Alice via B | Pay 9 B | 7, 9 | 7, 8 | 3 |
| 3 | Bob withdraws 3 B to Alice | Burn 3 | 7, 6 | 7, 5 | 6 |
| 4 | Bob redeems 5 via B | Pay 6 B | 7, 0 | 7, 0 | 7 |
| 5 | Bob tries to spend Alice's shares | Unauthorized | 7, 0 | 7, 0 | 7 |
| 6 | Alice withdraws 7 A | Needs 9 shares | 7, 0 | 7, 0 | 7 |
| 7 | Bob deposits 31 B | Has 27 B | 7, 0 | 7, 0 | 7 |
| 8 | Alice redeems 7 via A | Pay 5 A | 2, 0 | 0, 0 | 12 |

After all shares burn, two A remain. Their value of 12 equals the
decrease in aggregate wallet and share value from 300 to 288. No policy
for distributing this residual is assumed.

## Standard and model choices

| Source | Requirement or assumption |
| --- | --- |
| [ERC-7575](https://github.com/ethereum/ERCs/blob/bb17ed70c740dded2fda53b33ee2d855a54c8810/ERCS/erc-7575.md#specification) | Entries must implement the ERC-4626 surface excluding its ERC-20 methods and events. Each exposes a non-reverting `share()`. The external-share case credits the entry receiver and debits the exit owner. Multi-asset entries must agree on that share. |
| [Discovery](https://eips.ethereum.org/EIPS/eip-7575#share-to-vault-lookup) | Each vault must answer true for ERC-165 ID `0x2f0a18c5`. The share-side interface is recommended and must answer true for `0xf815c03d` when implemented. The reverse method `vault(asset)` and `VaultUpdate` event are recommended. Missing reverse discovery is acceptable. An observed answer must agree with this registry. |
| [ERC-4626](https://github.com/ethereum/ERCs/blob/cf8bff877b00d56cec0c60007a25bae0937d0d03/ERCS/erc-4626.md#security-considerations) | Both `convertTo*` views must round down. The four mutable rounding directions below implement the vault-favoring guidance. With fixed prices, zero fees and no slippage, successful calls equal their previews. |
| This profile | One external share, a distinct contract and token per asset, a fixed set of users, zero initial reserves and shares, direct-owner exits, unrestricted preapproved assets. No third-party share allowances. The fixture covers a subset of the required surface and flows. |
| Additional price policy | One positive, fixed value per atomic unit of each asset and share throughout a history. Token decimals must already be incorporated into those values. No fees, yield, transfers outside the model, rebasing, donations or repricing. |

The standard also permits a vault to act as its own share token and
describes pipes. Both are outside this profile. ERC-7575 specifies neither
these prices nor liquidity in any particular asset.

## Proof map

[Market.lean](../Vault/Multi/Market.lean) separates `Linked` from
`Priced`. Given a coherent registry, `discover` and `common_share` prove
two-way resolution in the local table and one share across distinct
assets. The following quotes use asset price p, share price u and input n.

| Call | Returned quantity | Retained value is below |
| --- | --- | ---: |
| deposit | ⌊n p / u⌋ shares | u |
| mint | ⌈n u / p⌉ assets | p |
| withdraw | ⌈n p / u⌉ shares | u |
| redeem | ⌊n u / p⌋ assets | p |

`rounding` proves the nonnegative remainder and strict bound for all
inputs. `quote_fits` proves that the CLI's input widths yield word-sized
quantities. `cross_entry` composes deposit at price p with full redemption
at price r. The quoted output k satisfies k r ≤ n p < k r + u + r.
The calculation says nothing about whether the exit vault has k tokens.

[Ledger.lean](../Vault/Multi/Ledger.lean) proves receiver credit, owner
debit, settlement of the correct wallet, isolation of other assets and
rollback. [Accounting.lean](../Vault/Multi/Accounting.lean) proves the
following for arbitrary histories, including every prefix.

* `trace_units` only needs distinct user labels. Every asset's wallet
  balances plus its reserve remain constant. Share supply equals the sum
  of holders' balances and stays below 2²⁵⁶.
* `trace_backed` uses distinct assets and the common fixed prices.
  Weighted reserves equal share supply times u plus accumulated rounding
  value. `every_frame` transfers these equalities to each exported row.
* `outside_bound` states that over any extension of a history the
  aggregate wallet and share value falls exactly by the additional
  rounding value. It concerns all participants together.

[Counterexamples](../tests/Examples.lean) show that charging floor for
a withdrawal would pay out 12 units of value for 10, and changing a
valuation can break the backing equation despite a valid registry.
[An inconsistent share](../examples/multi-invalid.json) fails preflight
with exit status 2.

## Data format

In `multi`, labels are positive uint32 JSON numbers. Use distinct labels
for share, users, assets and vaults. Prices and amounts are canonical
decimal strings below 2¹²⁸. Each asset's initial aggregate supply must
also stay below 2¹²⁸. Registry keys are required even when null. Unknown
fields fail. At least two entries and one user are required.

* Each entry gives the `vault`, `asset`, `share`, `price`, vault probe
  `supports` and optional reverse result `lookup`. Use null for an
  unobserved `lookup` or `shareSupports`.
* Each funding row has `user`, `asset` and `amount`. Omitted balances start
  at zero. Duplicate account/asset pairs fail.
* Events contain `op`, `vault`, `amount`, `caller`, `receiver` and, on exits
  only, `owner`. Zero calls and positive deposits rounding to zero shares
  are possible. Malformed requests fail before execution. Rejections
  return `result: null` and a reason, preserve all balances and allow later
  calls to continue.
* `reserves` follow entry order and `holders` follow user order. Each row of
  `wallets` corresponds to one entry with columns in user order.
  Successful steps include the event's `assets` and `shares` and the ABI
  return value in `result`. `dust`, `backing` and `outside*` are unbounded
  accounting values.

## Reproduce the EVM run

Use Node 24 and Git. Installing dependencies and fetching pinned upstream
sources on the first run need network access. No RPC or keys are used.

```sh
npm ci --ignore-scripts
npm run test:multi
out="$(mktemp -d)"
node scripts/compare.mjs examples/multi.json --certificate "$out/Replay.lean" > "$out/trace.json"
lake exe vault "$out/trace.json"
lake env lean -DwarningAsError=true "$out/Replay.lean"
```

The [local Solidity fixture](../tests/multi/Multi.sol) uses
[OpenZeppelin ERC-20 and Math](https://github.com/OpenZeppelin/openzeppelin-contracts/tree/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts).
The [adapter](../tests/multi/compare.mjs) deploys one share plus an asset
and entry per row with Solidity 0.8.35 in a Prague EVM. It checks discovery,
interface probes, update events, both conversions, previews, logs and
the post-call balances of every account and vault. The fixture always
provides reverse discovery, even for inputs omitting the optional probes.

For the [saved transcript](../examples/multi.evm.json) or a fresh
`multi-trace` report, [Abi.lean](../Vault/Multi/Abi.lean) reconstructs
calldata, return or revert bytes, ordered transfers and vault logs from
the request and address map. It recomputes all normalized observations.
A mismatch exits with status 2. Labels, prices, interface observations and
address bindings are trusted. Metadata such as the adapter's `match`
flag is ignored. Log order and custom errors are fixture-specific.

The [kernel certificate](../examples/proofs/multi.lean) verifies the
normalized events and states. It does not prove the JSON parser, ABI
constants, Solidity, compiler, EVM or adapter. [Python](../tests/test_multi.py)
compares 20,504 calls across 4,165 histories with exact rational arithmetic
and rejects 48 malformed requests and 20 transcript mutations.
[The EVM suite](../tests/multi/run.mjs) checks 113 calls including 24
reverts and a supply overflow, reproduces the certificate and rejects
a changed holder balance. Neither deployed contracts nor oracle accuracy,
liveness, economic safety or solvency are certified.
