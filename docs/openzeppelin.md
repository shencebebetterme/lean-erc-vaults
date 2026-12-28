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
sources with solc-js 0.8.35 (optimizer 200, Prague) and runs bytecode in
EthereumJS EVM 10.2.0. No RPC endpoint, private key or funded account is used.

## ERC-4626 and fees

The sync target is OpenZeppelin Contracts **v5.7.0**, commit
`cab19933c33c2ad1d4c7a84864a3601dddfd16f3`. [Sync.sol](../tests/oz/Sync.sol)
sets parameters and seeds shares. The asset is upstream ERC20Mock. The
fee contract is an upstream documentation example.

| Upstream | Lean correspondence |
| --- | --- |
| [Math.mulDiv, rounded overload](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts/utils/math/Math.sol#L282-L284) | [up_eq](../Vault/OZ/Quotes.lean) derives ceil division from quotient and remainder for a positive denominator. |
| [ERC4626 conversions and max limits](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts/token/ERC20/extensions/ERC4626.sol#L133-L245) | `adjusted_shares` uses S + 10^offset. `mint_le_iff` and `withdraw_le_iff` characterize the smallest input reaching a target. `maxWithdraw_iff` gives the exact share affordability test. |
| [ERC4626Fees previews](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts/mocks/docs/ERC4626Fees.sol#L23-L44) | `source_eq_spec` connects all six methods to the earlier model. `checked_iff` adds word-size guards, including intermediate sums. Full products may exceed 256 bits. |
| [ERC4626Fees transfers](https://github.com/OpenZeppelin/openzeppelin-contracts/blob/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts/mocks/docs/ERC4626Fees.sol#L47-L77) | [Execution.lean](../Vault/OZ/Execution.lean) proves successful returns equal previews and total assets across the three accounts are conserved, including reverts. |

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
