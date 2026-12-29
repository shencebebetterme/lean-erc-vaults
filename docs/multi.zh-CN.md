# 份额可以通用，流动性仍按资产分开

[English](multi.md) · [项目主页](../README.zh-CN.md)

用 A 资产存入后，可以用拿到的份额赎回 B 吗？
[九步样例](../examples/multi.json)先给出一个失败记录。乙持有 8 份额，按报价能换
10 个 B，但 B 入口储备为零。等到乙用 B 为甲铸造份额，乙就可以从 B 入口
花掉最初从 A 入口得到的份额。两处入口只更新一份共享份额账本。

```sh
lake build
lake exe vault examples/multi.json
lake exe vault examples/multi.evm.json
lake env lean -DwarningAsError=true examples/proofs/multi.lean
```

构建后，三条命令分别执行模型、核对本地 EVM 的 ABI 字节和余额、在 Lean 内核中
复核规范化观察值。安装指定版本的 Lean 后均可离线运行。

## 九步记录

每个最小单位的 A、B 和份额的价格分别为 6、4 和 5。第一步存入 7 个 A 可以得到
⌊7 × 6 / 5⌋ = 8 份额，金库留存 42 − 40 = 2 个价值单位。

| 序号 | 操作 | 结果 | A、B 储备 | 甲、乙份额 | 舍入累计留存 |
| ---: | --- | --- | --- | --- | ---: |
| 0 | 甲存入 7 A，份额给乙 | 增发 8 | 7，0 | 0，8 | 2 |
| 1 | 乙通过 B 赎回 8 份额 | B 储备不足 | 7，0 | 0，8 | 2 |
| 2 | 乙通过 B 为甲铸造 7 份额 | 支付 9 B | 7，9 | 7，8 | 3 |
| 3 | 乙提取 3 B 给甲 | 销毁 3 份额 | 7，6 | 7，5 | 6 |
| 4 | 乙通过 B 赎回 5 份额 | 到账 6 B | 7，0 | 7，0 | 7 |
| 5 | 乙尝试花甲的份额 | 未授权 | 7，0 | 7，0 | 7 |
| 6 | 甲提取 7 A | 需要 9 份额 | 7，0 | 7，0 | 7 |
| 7 | 乙存入 31 B | 余额只有 27 B | 7，0 | 7，0 | 7 |
| 8 | 甲通过 A 赎回 7 份额 | 到账 5 A | 2，0 | 0，0 | 12 |

份额全数销毁后剩余 2 A，价值 12。所有用户钱包和份额的总价值从 300 降到 288，
差额刚好等于留存。模型没有规定如何分配这些剩余资产。

## 规范、策略和证明

* [ERC-7575](https://github.com/ethereum/ERCs/blob/bb17ed70c740dded2fda53b33ee2d855a54c8810/ERCS/erc-7575.md#specification)
  要求入口实现 ERC-4626 中除 ERC-20 方法和事件外的接口，并提供不会回滚的
  `share()`。多资产入口必须关联同一个份额代币。份额外置时，进入增加
  `receiver` 的份额，退出扣减 `owner` 的份额。
* [接口发现](https://eips.ethereum.org/EIPS/eip-7575#share-to-vault-lookup)中，
  入口必须对 ERC-165 标识 `0x2f0a18c5` 返回真。标准建议份额代币支持 ERC-165，
  支持时必须对 `0xf815c03d` 返回真。反查方法 `vault(asset)` 和 `VaultUpdate`
  事件为建议项。本模型容许缺省的反查结果，若提供则须与入口一致。
* [ERC-4626](https://github.com/ethereum/ERCs/blob/cf8bff877b00d56cec0c60007a25bae0937d0d03/ERCS/erc-4626.md#security-considerations)
  强制两种 `convertTo*` 向下取整。下表按标准的安全建议为四类执行报价选择
  对金库有利的方向。无费用、无滑点且价格固定时，成功调用与对应预览相等。
* 这里选用外置份额、每种资产一个独立入口、固定参与者集合、初始零储备和零份额。
  假设资产转账预授权，退出只能由所有人发起。标准也允许入口自身作为份额代币，
  并讨论了代币转换通道。这里没有实现这些变体、委托退出或完整的 `max*` 接口。
* 价格是额外假设。每种资产和份额按最小单位设置固定正整数价格，使用同一种
  记账单位，需提前折算小数位。排除手续费、收益、捐赠、变基、外部转账和重估。

[Market.lean](../Vault/Multi/Market.lean)把入口关联 `Linked` 与正价格
`Priced` 分开。`discover` 和 `common_share` 证明本地双向查找、不同资产入口关联
同一份额。令资产价格为 p，份额价格为 u，指定数量为 n。

| 操作 | 返回量 | 本次留存严格小于 |
| --- | --- | ---: |
| deposit | ⌊n p / u⌋ 份额 | u |
| mint | ⌈n u / p⌉ 资产 | p |
| withdraw | ⌈n p / u⌉ 份额 | u |
| redeem | ⌊n u / p⌋ 资产 | p |

`rounding` 证明留存非负及严格上界，`quote_fits` 证明输入位宽限制下的报价
可用 uint256 表示。`cross_entry` 证明用价格 p 存入后，通过价格 r 的入口全部
赎回，报价 k 满足 k r ≤ n p < k r + u + r。可用储备仍需要另行检查。

[Ledger.lean](../Vault/Multi/Ledger.lean)证明接收者入账、所有人扣账、资产结算、
其他资产隔离和失败回滚。[Accounting.lean](../Vault/Multi/Accounting.lean)
证明以下结论适用于任意历史及其所有前缀。

* `trace_units` 只要求账户标签互异。每个资产的用户余额之和加储备恒定。
  所有份额余额之和等于外置代币总供应量，且小于 2²⁵⁶。
* `trace_backed` 使用资产互异和统一固定价格。储备按价格加权求和，等于
  份额总供应量乘 u 加累计舍入留存。`every_frame` 把这些等式应用到每条输出记录。
* `outside_bound` 证明在历史中再增加任意多步后，所有用户的钱包和份额总价值
  的下降恰好等于新增的舍入留存。该结论针对用户整体。

[反例](../tests/Examples.lean)显示提取时若错误地向下取整，会发生用价值 10 的
份额换出价值 12 的资产。即使两个入口的关联都合法，存入后改变价格仍能破坏
储备价值等式。[错误份额示例](../examples/multi-invalid.json)在预检时以状态 2 退出。

## 输入与输出

`multi` 使用 uint32 正整数作为地址标签，份额、用户、资产和金库之间标签互异。
金额和价格是无前导零的十进制字符串，数值小于 2¹²⁸。每种资产的初始总量也
小于 2¹²⁸。至少需要两个入口和一名用户。未知或缺失字段会导致输入错误。

* 入口记录包含 `vault`、`asset`、`share`、`price`、入口接口探测值
  `supports` 和反查值 `lookup`。未观察到可选的 `lookup` 或
  `shareSupports` 时需填 null。
* 初始余额 `funds` 每项填写 `user`、`asset`、`amount`。未列出的余额
  默认为零。相同账户与资产的重复记录会被拒绝。
* 调用填写 `op`、`vault`、`amount`、`caller`、`receiver`。只有退出时填写
  `owner`。允许零数量和正数存入后份额为零。预检发现格式错误会终止运行。
  执行拒绝时返回 `result: null` 和原因，账本不变，继续处理后续调用。
* `reserves` 按入口顺序，`holders` 按用户顺序，`wallets` 先按入口再按用户
  排列。成功调用会列出 `assets`、`shares` 和返回值 `result`。留存
  `dust`、储备价值 `backing`、用户总价值 `outside*` 用任意精度整数记账。

## 复现 EVM 测试

需要 Node 24 和 Git。首次安装依赖和获取固定版本的上游源码需要网络。全程在
本地 EVM 进行，无需私钥或链上节点。

```sh
npm ci --ignore-scripts
npm run test:multi
out="$(mktemp -d)"
node scripts/compare.mjs examples/multi.json --certificate "$out/Replay.lean" > "$out/trace.json"
lake exe vault "$out/trace.json"
lake env lean -DwarningAsError=true "$out/Replay.lean"
```

[本地 Solidity 测试合约](../tests/multi/Multi.sol)使用
[OpenZeppelin ERC-20 和 Math](https://github.com/OpenZeppelin/openzeppelin-contracts/tree/cab19933c33c2ad1d4c7a84864a3601dddfd16f3/contracts)。
[对照脚本](../tests/multi/compare.mjs)使用 Solidity 0.8.35 和 Prague EVM。
它检查接口探测、入口反查、更新事件、双向转换、预览、事件日志及每个账户和
入口的调用后余额。测试合约始终提供反查，即使输入省略了可选的观察值。

[Abi.lean](../Vault/Multi/Abi.lean)对[已保存的执行记录](../examples/multi.evm.json)
或新生成的 `multi-trace` 报告重建调用数据、返回或回滚字节、转账和金库事件，
并重算所有规范化观察值。不一致时退出码为 2。校验信任输入价格、地址映射和
接口探测记录，忽略报告中的 `match` 等元数据。日志顺序和错误选择器仅适用于
此测试合约。

[内核证书](../examples/proofs/multi.lean)验证规范化事件和状态。
[Python 测试](../tests/test_multi.py)用精确有理数独立核对 4,165 条历史、
20,504 次调用，拒绝 48 份非法请求和 20 份篡改记录。
[EVM 测试](../tests/multi/run.mjs)覆盖 113 次调用，含 24 次回滚和供应量溢出，
重新生成证书并拒绝被修改的持仓。证明范围不包括 JSON 解析器、ABI 常量、
Solidity、编译器、EVM 或对照脚本，也没有认证真实合约、预言机准确性、
活性、经济安全或偿付能力。
