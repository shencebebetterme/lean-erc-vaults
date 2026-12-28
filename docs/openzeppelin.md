# OpenZeppelin correspondence

## Reproduce

From the repository root, use Elan, Python 3.10+, Git and Node 24.

```sh
npm ci --ignore-scripts
npm test
lake exe vault examples/oz-quotes.json
lake exe vault examples/oz-execute.json
```

`scripts/check.sh` runs the Lean and Python tests without Node. After building,
`npm run test:oz` runs just the Solidity comparisons. The first run fetches
the exact upstream Git objects into ignored `.oz-src/`. Further runs use those
objects directly. [The harness](../tests/oz/evm.mjs) compiles the imported
sources with solc-js 0.8.35 (optimizer 200) and runs bytecode in
EthereumJS EVM 10.2.0. No RPC endpoint, private key or funded account is used.

## Compare your own input and export a proof

After `lake build` and `npm ci --ignore-scripts`, start with any of the
four `examples/oz-*.json` files. Edit the quantities or operations, then run
the [comparison command](../scripts/compare.mjs) in the repository root.

```sh
proofdir="$(mktemp -d)"
node scripts/compare.mjs examples/oz-epoch.json --certificate "$proofdir/Epoch.lean"
lake env lean -DwarningAsError=true "$proofdir/Epoch.lean"
```

For a JSON report alone, omit `--certificate`. The command executes the
same Solidity fixtures as CI. With both fee settings zero it uses PlainVault,
otherwise FeeVault. It writes a single JSON document to stdout and compiler
information to stderr. A report contains the revision, fixture, hardfork,
every observed snapshot and a map of reverted calls to error selectors.
In quote mode selectors use method names. State modes use zero-based event
indices. Return code 0 means every compared field agrees. Code 1 reports
the first differing path with Lean's expected and the EVM's actual value.
Input, build, fixture and proof generation failures use code 2. A modeled
revert can be a successful comparison.

The [proof exporter](../tests/oz/certificate.mjs) writes a new file only
after a successful comparison and independent `decide +kernel` check. It
never replaces an existing file. Use synthetic data or a private directory.
The file contains the input parameters and observations in plaintext.
The [replay definitions](../Vault/OZ/Replay.lean) give the following results.

* `agrees` checks the six quote results or the full sequence of
  return values and modeled post-states. A revert has no return value and
  keeps the previous state. For Epoch, each controller's remaining input
  is reconstructed from its pending and claimable amounts.
* `final_state` identifies the last recorded state with the ordinary fold
  of the executor, including the initial state for an empty history.
* `every_step` shows cash conservation in every state. The synchronous
  version also bounds aggregate assets and share supply below 2^256. The
  asynchronous versions establish solvency throughout, with consistent
  epoch numbering in the Epoch version.

The latter two theorems apply to histories. Additional computed views, log
fields, error selectors and bytecode provenance are checked separately by
the JS harness. The proof checks the typed observations as literals. It
cannot attest that a specific network or compiler produced those literals.
Rechecking the file requires the same Lean library and no EVM, Node or RPC.
For long histories, generating and reducing all literals can consume
substantial memory. Start with a short reproducible case.

Inspect the four checked-in proofs for [quotes](../examples/proofs/quotes.lean),
[execution](../examples/proofs/execute.lean), [Admin](../examples/proofs/admin.lean)
and [Epoch](../examples/proofs/epoch.lean). Run [scripts/check.sh](../scripts/check.sh)
to recheck them offline with the Lean toolchain installed. The
[EVM regression checks](../tests/oz/replay.mjs) in `npm run test:oz` regenerate
each proof in memory and compare it byte for byte with the saved file. When
updating a fixture, export to a fresh path as above and review the diff
against the saved proof before replacing it.

The tests also change one reserve value from 101 to 102 and require rejection
by the kernel. Further tests compare 30 state calls at the uint256 and offset
boundaries. A successful donation can coexist with a reverting maxWithdraw
query. The JSON representation uses null for the latter.

## ERC-4626 and fees

The sync target is OpenZeppelin Contracts **v5.7.0**, commit
`cab19933c33c2ad1d4c7a84864a3601dddfd16f3`. [Sync.sol](../tests/oz/Sync.sol)
uses the Prague target, sets parameters and seeds shares. The asset is upstream ERC20Mock. The
fee contract is an upstream documentation example.

| Upstream | Lean correspondence |
| --- | --- |
| [Math.mulDiv, rounded overload](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts/utils/math/Math.sol#L282-L284) | [up_eq](../Vault/OZ/Quotes.lean) derives ceil division from quotient and remainder for a positive denominator. |
| [ERC4626 conversions and max limits](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts/token/ERC20/extensions/ERC4626.sol#L133-L245) | `adjusted_shares` uses S + 10^offset. `mint_le_iff` and `withdraw_le_iff` characterize the smallest input reaching a target. `maxWithdraw_iff` gives the exact share affordability test. |
| [ERC4626Fees previews](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts/mocks/docs/ERC4626Fees.sol#L23-L44) | `source_eq_spec` connects all six methods to the earlier model. `checked_iff` adds word-size guards, including intermediate sums. Full products may exceed 256 bits. |
| [ERC4626Fees transfers](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts/mocks/docs/ERC4626Fees.sol#L47-L77) | [Execution.lean](../Vault/OZ/Execution.lean) proves successful returns equal previews and total assets across the three accounts are conserved, including reverts. |

### From compiler output to checked expressions

The compiler emits a typed AST for the concrete fixtures and imports. The
[extractor](../tests/oz/extract.mjs) follows solc declaration IDs for direct
and super calls, and the fixture's linearized base list for virtual dispatch.
It inlines single assignments and calls in the straight-line arithmetic subset.
Unsupported statements stop extraction. Run `npm run extract` to regenerate
[the 14 expressions](../Vault/OZ/Generated.lean), then review the diff and
run `npm test`. Normal CI regenerates them in memory and compares the exact
text. Two controls change the scale in a copy of the AST and inject a branch.
The first must change the output and the second must stop the translator.

[QuoteExpr.lean](../Vault/OZ/QuoteExpr.lean) defines the value and the
arithmetic preconditions for each operation. In [Correspondence.lean](../Vault/OZ/Correspondence.lean),
`checked_plain_iff` and `checked_fees_iff` relate a successful result
**in both directions** to the ABI input bounds, the definedness of every
extracted arithmetic operation and its evaluated result. This checks
subtraction underflow, ordinary additions, exponentiation, positive divisors
and the rounded result of full-precision mulDiv. `max_withdraw_dispatch`
checks which preview the inherited method selects in each concrete fixture.

The translation and solc remain trusted. The subset treats totalAssets,
totalSupply, owner balance and configured immutables as input observations.
The arithmetic specification of Math.mulDiv is assumed. No correspondence
is asserted for arbitrary Solidity, compiler optimization or assembly.

### Stateful pricing

[Rate.lean](../Vault/OZ/Rate.lean) proves `trace_rate` for a fixed configuration.
Across any sequence of the five modeled actions, the virtual asset/share
ratio (reserve + 1) / (supply + 10^offset) cannot decrease, treasury balance
cannot fall, and other accounts retain their shares. The proof handles the
asymmetry of the fee transfer on redemption. Combined with cash conservation,
`closed_wallet` proves that ending with at least the original number of
shares implies ending with at most the original wallet balance. The EVM
suite checks these inequalities on each contiguous subhistory. The claim
assumes a single acting account, separate treasury, exact transfers, no
external yield and no contributions by other wallets during the history.

### Trace format and a rounding example

All monetary values and fee rates in the OZ modes are canonical decimal
strings, including outputs. Offset is a JSON number in 0…255. In
[oz-quotes](../examples/oz-quotes.json) each method is independent. Null
denotes arithmetic rejection. In [oz-execute](../examples/oz-execute.json)
wallet, reserve and owned are initial customer assets, vault assets and
customer shares. Others holds the remaining shares. Treasury starts at zero.
Each event produces a post-call snapshot. A null result leaves state
unchanged and replay continues. Donate returns the amount transferred.

One differential case has 203 reserve units, 1 owned share, no other
shares, offset 0 and a 100 bp exit fee. The gross conversion is 102.
The preview subtracts 2, so redemption returns 100. The actual treasury
transfer uses feeOnRaw(100) = 1. The vault retains 102. Although
net(gross(x)) = x, gross(net(x)) can be strictly smaller than x.

[The suite](../tests/oz/sync.mjs) checks six methods per snapshot including
zero supply, donations, nonzero offsets, full-width division and arithmetic
panics. Histories compare return values, actual balances, both exit limits,
supply and the Deposit/Withdraw log amounts. The harness fixes a single
caller/owner/receiver, separate treasury, unlimited approval and exact
transfers without callbacks. It tests standard ERC-20 behavior only.

Theorems apply to the manually transcribed Lean semantics. The compiler,
ABI adapter, EVM, arbitrary token implementations and assembly inside
Math.mulDiv remain outside the proof. Executing pinned bytecode supplies
finite evidence for the correspondence.

## ERC-7540 Admin

[Admin.sol](../tests/oz/Admin.sol) composes the upstream [ERC7540AdminMock](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/2b7bc6f0a0e919d94291716647d6df32204ed40e/contracts/mocks/token/ERC7540AdminMock.sol)
with zero temporary custody. This is a **development snapshot**, commit
`2b7bc6f0a0e919d94291716647d6df32204ed40e`. Its Math library requires
Osaka, so the compiler and EVM both target Osaka here. The fixture only exposes
the internal fulfillment methods and outstanding share count. It has no
admin access control and must never be deployed to a network.

```sh
lake exe vault examples/oz-admin.json
```

[The example](../examples/oz-admin.json) starts Alice and Bob with 100
and 25 asset units. The initial reserve and both share balances are zero.
Alice deposits in two fills, 50 for 100 shares and 50 for 25 shares. Her
claimable pair is (100,125). A 50-asset claim mints 62 shares. Taking the
remaining 63 via mint consumes exactly the other 50 assets. Once Alice
requests redemption and Bob queues a new deposit, the contract holds 125
but can promise Alice at most 100. Trying 101 reverts at event index 7.
The trace continues from the unchanged state.

| Source | Verified model property |
| --- | --- |
| [AdminDeposit](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/2b7bc6f0a0e919d94291716647d6df32204ed40e/contracts/token/ERC20/extensions/ERC7540AdminDeposit.sol#L78-L149) and [AdminRedeem](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/2b7bc6f0a0e919d94291716647d6df32204ed40e/contracts/token/ERC20/extensions/ERC7540AdminRedeem.sol#L71-L143) | [Admin.lean](../Vault/OZ/Admin.lean) proves blended partial fills, floor and ceiling claims, both remaining-balance bounds and full residual consumption, including zero-sided pairs. |
| [ERC7540 accounting](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/2b7bc6f0a0e919d94291716647d6df32204ed40e/contracts/token/ERC20/extensions/ERC7540.sol#L259-L304) | [AdminState.lean](../Vault/OZ/AdminState.lean) derives effective assets, outstanding shares and the solvency guard. Requests and claims keep those two pricing inputs stable. Only fulfillment can change them in this profile. |
| [Controller authorization](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/2b7bc6f0a0e919d94291716647d6df32204ed40e/contracts/token/ERC20/extensions/ERC7540.sol#L173-L216) | `isolation` preserves the other account, `trace_safe` establishes solvency and cash conservation across accepted and rejected events. |

In mode `oz-admin` the two controllers are alice and bob. Owner and receiver
are the controller. Set `viaOperator:true` on requests or claims to call as
the other address. Use setOperator with enabled true/false to grant/revoke.
Each controller grants the vault unlimited underlying allowance. There is
no separate share allowance. A fulfillment specifies both assets and shares.
For deposit/withdraw specify assets. For mint/redeem specify shares. Requests
use assets for deposits and shares for redeems. Result is a decimal string
(0 for request ID and successful void fulfillment, 1 for operator approval,
the method return for claims), or null on rollback. All inputs must be
below 2^128, with fewer than 65,536 events. These test limits leave room
for accumulated balances. The model uses natural numbers and does not prove
word safety for arbitrary asynchronous histories.

[The differential driver](../tests/oz/admin.mjs) compares two accounts,
pending amounts, both sides of each claimable balance, operator status,
reserve and accounting totals after every call. Separate assertions check
the four async preview reverts, request IDs and the documented
self-operator revert. The latter is an upstream exception to the general
[setOperator rule](https://ercs.ethereum.org/ERCS/erc-7540#setoperator);
the test preserves this distinction. This suite covers the Admin strategy
with ID zero. The independent `async` model implements a different fixed-rate
batch policy and cannot substitute for the Admin pricing algorithm.

## ERC-7540 Epoch

Run `lake exe vault examples/oz-epoch.json`. [Epoch.sol](../tests/oz/Epoch.sol)
uses [ERC7540ManualEpochMock](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/2b7bc6f0a0e919d94291716647d6df32204ed40e/contracts/mocks/token/ERC7540EpochMock.sol)
from the same **development snapshot** and Osaka target as Admin. The mock
advances both epochs together, starting at 1. It uses mint-on-claim and
burn-on-request. The local wrapper exposes internal fulfillment and bundles
queries. Its unprotected test methods are unsuitable for deployment.

| Upstream action | Lean correspondence |
| --- | --- |
| [EpochDeposit](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/2b7bc6f0a0e919d94291716647d6df32204ed40e/contracts/token/ERC20/extensions/ERC7540EpochDeposit.sol#L220-L424) and [EpochRedeem](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/2b7bc6f0a0e919d94291716647d6df32204ed40e/contracts/token/ERC20/extensions/ERC7540EpochRedeem.sol#L215-L399) | [Epoch.lean](../Vault/OZ/Epoch.lean) proves all controllers move together on positive fulfillment, a zero fill leaves the epoch pending, both use a common remaining rate and the rate cannot decrease as claims round. |
| Queue scan and consumption | [EpochQueue.lean](../Vault/OZ/EpochQueue.lean) proves pending barriers, zero-claim identity, exact consumption and noninterference with the other controller's input. [EpochLimits.lean](../Vault/OZ/EpochLimits.lean) proves the 32-slot cap per controller and direction across arbitrary traces. |
| Pricing and custody | [EpochAccounting.lean](../Vault/OZ/EpochAccounting.lean) and [EpochState.lean](../Vault/OZ/EpochState.lean) prove conservation of cash, solvency and consistent epoch numbering. `mint_residue` and `withdrawal_residue` explain exactly how releasing the final residue affects outstanding shares or available assets. |

### One closed request ID across a history

[EpochLifecycle.lean](../Vault/OZ/EpochLifecycle.lean) tracks one direction
and one ID after a bump has closed that row. The two directions can use the
same numeric ID independently. `trace_tracks` covers arbitrary intervening
transactions, reverts, operator changes and new epochs. It proves all of
the following properties.

* The row stays closed and neither controller's input grows.
  `spent_stays_spent` prevents a drained entitlement from reappearing.
* A pending row stays unchanged until a successful positive fulfillment
  for that exact direction and ID. `positive_fill_required` proves that a
  changed pending row has exactly one such fulfillment in its history.
  Zero fills and rolled-back calls do not count. No funded or exhausted
  row can acquire a second allocation.
* The remaining output is bounded by the original output plus the unique
  allocation. The cross-multiplied remaining price cannot decrease relative
  to that allocation, including across interleaved claims by the two users.

The EVM suite checks these inequalities and event counts directly on
165,234 continuous intervals indexed by closed ID and direction. They
overlap within the same traces. One trace drains Alice's entitlement, leaves
Bob's in place and posts Alice's next order under a new ID.

### Replaying a trace

Amounts, request IDs and epoch numbers are decimal strings. The `oz-epoch`
profile accepts the same two actors and delegation fields as `oz-admin`.
Use `bumpEpoch` to open a new epoch. Use `fulfillDeposit` with `epoch` and
`shares` or `fulfillRedeem` with `epoch` and `assets`. These three operations
act on the entire vault and omit the controller. A request returns its ID.
Void calls return `"0"`. Reverts return null and leave all balances and queues
unchanged. The CLI accepts up to 1,024 events and quantities below 2^128.
In the two per-epoch arrays, position 0 is ID 1. Input is assets in deposits
and shares in redemptions. Output is the remaining amount on the other side.

The [example](../examples/oz-epoch.json) demonstrates three distinct effects.

1. ID 2 is fulfilled before ID 1. Alice has 2 claimable assets in ID 2,
   yet maxDeposit is zero because the older row blocks her queue. Her first
   claim reverts. A controller with no earlier pending row can claim immediately.
2. ID 1 has 3 assets for 2 shares. Alice claims 1 asset for 0 shares. Bob's
   remaining 2 assets now buy both shares. Each claim uses the same remaining
   pool. Exact divisibility preserves the price. A rounded claim can raise it.
   Simultaneous floor quotas in this two-controller model leave at most one
   output unit unallocated at a given snapshot.
3. Alice mints 4 of the 5 shares promised by ID 2. Rounding up consumes both
   assets and releases 1 share from outstanding promises. Later Bob withdraws
   4 assets against 2 shares in ID 3. The remaining asset becomes available
   to the vault. A second redemption is rejected.

[Epoch differential suite](../tests/oz/epoch.mjs) checks 649 transitions in
18 traces, including 105 reverts, full queues in both directions, 128-bit inputs,
zero quotas, operator changes, late fills and mixed histories. Every snapshot
compares both controllers, request status for every ID, queue membership,
all four maxima, reserve, supply, liabilities and outstanding shares. The
manual clock, two controllers and custody assumptions are explicit. The proof
does not cover a timestamp policy, arbitrary hooks, administrator trust or
deployment-level compliance.
