# Lean ERC Vaults · ERC 金库

对照合约调用和代币转账记录，核对金库份额、费用、赎回与取消退款。

[English](README.md) · [金库命令行](#运行金库检查) · [复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-erc-vaults) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

> **金库返回的退款额是 20，收款人却收到 40。两种代币的总量仍然守恒。**

部分成交后又撤销存款，对账时要逐笔核对实际转出与金库批准的退款额。在这个本地 EVM 实验中，[替代托管合约](tests/custody/Escrow.sol)把同一笔退款转了两次。

## 部分成交与撤销交错时，如何发现重复退款

安装 [Lean 4.35.0](lean-toolchain)、Lake 和 Python 3.10+ 后，在仓库根目录离线复验两份记录。只需 Python 标准库，无需启动 EVM。

```sh
lake build
python3 -S scripts/verify_custody.py examples/custody.evm.json \
  --verify examples/proofs/custody.lean

# 反例，预期退出码 1
python3 -S scripts/verify_custody.py examples/custody-double-refund.evm.json \
  --verify examples/proofs/custody-double-refund.lean
```

[原始记录](examples/custody.evm.json)通过，退出 0。`prefixes` 为 22，包括初始状态和 21 次调用后的状态。[反例](examples/custody-double-refund.evm.json)退出 1，报 `refund transfer mismatch`。查看 `steps[7].call.logs`（下标从零起算），预期 2 条日志，实有 3 条。多出的一条 ERC-20 `Transfer` 让 `receiverAssets` 从预期的 20 变成了 40。

确认退款前，先检查托管合约。控制人先后投入 70 和 30 单位资产。金库成交 30 后，控制人申请撤销，用已成交的 12 单位领取 24 份额。下一笔结算又成交 10，只批准退款 20。即使多领了一次，24 份额加 40 单位资产也只折合 104 份额，仍低于最初投入的 100 单位资产所对应的 200 份额。

[拒绝证书](examples/proofs/custody-double-refund.lean)中的 `overpaid` 证明前 8 次调用的累计退款超过获批撤销额。`violation` 据此反驳了「每个前缀都满足 `Balanced`」这一命题。下表比较三份完整记录的期末数值。

| 记录 | 撤销锁定期间新增成交与批准退款 | 最终收到份额 | 最终收到退款资产 |
| --- | --- | ---: | ---: |
| [原始执行](examples/custody.evm.json) | 10 和 20 | 102 | 64 |
| [撤销完成前成交更多](examples/custody-late-fill.evm.json) | 18 和 12 | 118 | 56 |
| [重复转账](examples/custody-double-refund.evm.json) | 10 和 20 | 102 | 84 |

两条通过的记录各有 21 次调用，其中 4 次回滚。两者都累计投入 115 单位资产，
在上一笔 40 退款领取前又接受了 15 的新存款。[检查器](scripts/verify_custody.py)
比对 ABI 调用、成功标志、返回或回滚字节、有序日志，以及初始和每次调用后的 12 项读数。

### 签发与复验托管证书

```sh
out="$(mktemp -d)"
python3 scripts/verify_custody.py examples/custody.evm.json --write "$out/Proof.lean"
python3 scripts/verify_custody.py examples/custody.evm.json --verify "$out/Proof.lean"
python3 scripts/verify_custody.py examples/custody-late-fill.evm.json
status=0
python3 scripts/verify_custody.py examples/custody-double-refund.evm.json --verify examples/proofs/custody-double-refund.lean || status=$?
test "$status" -eq 1
```

一致时退出 0，首次不匹配时退出 1。索引 7 的正额退款重复转账可用 `--write`
生成[拒绝证书](examples/proofs/custody-double-refund.lean)，该证书复验成功也退出 1。
其他不一致只给诊断。输入错误、证书过期或工具失败退出 2。两条证书命令都从
类型化记录重建源码，在 Lean 外用 SHA-256 绑定原始 JSON 字节，再以 `--trust=0`
检查自行生成的新文件。复验先逐字节比较传入的证书。写入路径须为新文件。

[正例证书](examples/proofs/custody.lean)调用 [`every_prefix`](Vault/Custody/History.lean)，
对每个前缀分别累加 ERC-20 转账与金库结算事件。退款不超过获批撤销额，已付份额
不超过成交资产的两倍。证明还核对两种余额、可领债务、托管储备与撤销锁。
`no_repeat` 说明可领余额清零后，须有对应的新结算才能再次支付。
`observed_rollback` 说明回滚后读数不变且没有保留日志。

输入是至多 1 MiB 的 UTF-8 `custody-evm` 对象，包含初始读数和 1 至 64 步，
字段须与示例一致。操作数量为无前导零的 uint64 十进制字符串。
[ABI 模型](Vault/Custody/Abi.lean)固定本地部署地址，并从 81 字节回调中跨字边界
还原三个金额。假设回调经过授权且不超过待处理额，使用请求 ID 零、单一存款所有人、
独立收款人，每单位资产兑换两份额。初始所有人持有 1,000 单位资产，托管预备
2,000 份额。这些是测试模型选择，[ERC 生命周期](docs/cancellation.md)另有说明。
宿主负责 JSON 和 ABI 解码、记录完整性、部署身份与读数来源。证明只覆盖记录，
不保证字节码等价、真实链上行为、赎回或浮动价格下的性质。

### 在本地 EVM 复采

用 Node 24 和 Git 复采三份记录。本地 Cancun EVM 执行未修改的 Centrifuge v3.3.0
AsyncVault、AsyncRequestManager 和 OpenZeppelin v5.7.0 ERC20Mock 代币。
故障注入位于[本地替代托管合约](tests/custody/Escrow.sol)，注册表、网关与 spoke
也由本地测试环境替代。[差分测试](tests/custody/run.mjs)核对 461 次调用及其中的
113 次回滚，另跑一条 21 步的故障记录。[离线测试](tests/test_custody.py)
拒绝 571 个篡改样本和 20 个格式错误或超出范围的输入。

```sh
npm ci --ignore-scripts
npm run test:custody
out="$(mktemp -d)"
node tests/custody/capture.mjs "$out/custody.evm.json" "$out/custody-late-fill.evm.json" "$out/custody-double-refund.evm.json"
```

## 运行金库检查

用 Lean 4 建模金库存款、赎回、异步领取和撤销，并用合约调用与回执核对份额账目。利息、费用和高水位采用单独声明的模型策略，超出 ERC 接口本身的要求。

```sh
lake build
lake exe vault examples/multi.json
lake exe vault examples/multi.evm.json
lake exe vault examples/quotes.json
lake exe vault examples/batch.json
lake exe vault examples/cancellation.json
scripts/check.sh
```

可用 Elan 安装 Lean，无外部 Lean 依赖。`.lake/build/bin/vault` 不传文件时逐行读取 JSON。
`async` 模式遇到非法转换时退出 0，返回 `valid:false`、从零起算的失败位置和上一个合法状态。参数或语法错误退出 2。

## 计息、管理费与高水位

初始存入 10,000 单位资产，得到 10,000 份额。第一年收益 1,000，管理费 200，
剩余收益 800 对应业绩费 160，高水位为 10,800。亏损后资产从 9,492 回升到
10,252，仍低于原高水位。若对回升的 760 再收 20%，就会多扣 152。

```sh
.lake/build/bin/vault examples/accrual.json
.lake/build/bin/vault examples/accrual.evm.json
.lake/build/bin/vault examples/accrual-invalid.json  # 索引 3 不匹配，退出码 1
python3 scripts/verify_accrual.py examples/accrual.json examples/accrual.evm.json examples/proofs/accrual.lean
```

[输入](examples/accrual.json)使用无前导零的无符号十进制字符串。时间为 uint64 秒，
亏损额和正初始本金为 uint128，费率和利率取 0 至 10,000 个基点。每次结算以期初资产
乘年率基点数及经过秒数，再除以 315,360,000,000 向下取整，分别计算收益与管理费。
先计息再扣亏损，管理费最多扣完剩余资产。只对超过旧高水位的部分计提业绩费，向下取整。
即使业绩费舍入为零，高水位也更新为旧值与扣业绩费前资产额的较大者。
结算频率会影响复利和舍入。时间未递增、亏损超过可用资产、扣亏损前资产或累计收益
超出 uint128 时，整步回滚，后续继续。

[会计证明](Vault/Accrual/Ledger.lean)覆盖任意历史。业绩费率不超过 10,000 基点时，
每步都有资产加累计亏损和两项累计费用等于本金加累计收益（`every_frame`）。
即使改变亏损额，也不能重复结算已接受的时间（`no_repeat_time`）。累计业绩计费基数恰等于高水位增量
（`unique_basis`），累计业绩费不超过对该增量一次计费向下取整的结果（`aggregate_cap`）。
`every_reading` 把费用上限和守恒落实到每一帧，同时核对固定份额与费用收款方的余额。

[`accrual-evm` 记录](examples/accrual.evm.json)包含初始存款、每次结算的调用数据、
返回或回滚字节、有序日志和十个观测字段。更改重复结算的亏损额时，余额可以完全相同，
但调用数据会不同。[Abi.lean](Vault/Accrual/Abi.lean)按固定的本地部署重建交易，
并证明指定代币向收款方的费用转账之和等于最终读取的收款余额（`treasury_balance`）。
保留的 `accrual-trace` 模式只比较归一化观测，无法用于此类证书。

`lake build` 后，[离线核验器](scripts/verify_accrual.py)只依赖 Python 标准库和 Lean。
它拒绝重复键，将原始请求与记录内嵌请求比较，重放完整记录，再用实际读数和解码后的
ABI 字段重建[证书](examples/proofs/accrual.lean)，逐字节比对，最后只对自己生成的副本运行 Lean。
原始请求和记录文件的 SHA-256 摘要由核验器在 Lean 之外检查。即使只追加了一个换行，
也需要生成新证书。

```sh
out="$(mktemp -d)"
python3 scripts/verify_accrual.py --write examples/accrual.json examples/accrual.evm.json "$out/Report.lean"
python3 scripts/verify_accrual.py examples/accrual.json examples/accrual.evm.json "$out/Report.lean"
```

使用 Node 24 和 Git 重新执行 EVM 并导出证书。证书路径须为新文件。

```sh
npm ci --ignore-scripts
npm run test:accrual
out="$(mktemp -d)"
node scripts/compare.mjs examples/accrual.json --certificate "$out/Report.lean" > "$out/trace.json"
python3 scripts/verify_accrual.py examples/accrual.json "$out/trace.json" "$out/Report.lean"
```

记录一致时退出 0，包括符合预期的回滚。状态、调用、长度或证书不符退出 1，输入或工具错误退出 2。
[离线回归](tests/test_accrual_evidence.py)覆盖 221 个篡改案例和证书替换。
[差分测试](tests/accrual/run.mjs)核对 125 次结算，其中 21 次回滚，包含累计收入单独溢出、
业绩费舍入为零和 uint64 时间上限。[测试合约](tests/oz/Accrual.sol)
在本地 EVM 使用 OpenZeppelin v5.7.0 ERC-4626 的存款和余额查询，模拟代币增发与销毁，
并实际转账支付费用。ERC-4626 提供接口，计费政策由测试合约自定。假设存入后份额固定、
时间和亏损输入可信且无外部转账。内核核对参数范围、逐帧读数、解码后的交易和收款对账。
JSON 与 ABI 提取、测试部署身份和 getter 读取仍需信任。记录内部自洽不代表其来源真实。
未验证字节码、访问控制、份额变化及链上数据。

## ERC-7575 多资产入口与共享份额

[九步示例](examples/multi.json)里，甲存入 7 个 A，为乙获得 8 个份额。按报价可换
10 个 B，但 B 入口储备为零，赎回失败。B 入口补足储备后，乙可以花掉原来
从 A 入口得到的份额。上面的第二条示例命令离线核对[本地 EVM 调用字节与日志](examples/multi.evm.json)，也可直接阅读[内核证明](examples/proofs/multi.lean)。

[规范与证明索引](docs/multi.zh-CN.md)区分 ERC-7575 接口、接收者和所有人规则与
额外价格假设。[会计证明](Vault/Multi/Accounting.lean)无需价格假设即可证明逐资产
守恒和共享份额总供应量恒等式。再假设正价格固定，用户钱包和份额总价值的
变化便可完全归于舍入留存，本例为 12 个价值单位。[重估反例](tests/Examples.lean)
说明了这一假设的作用。

用 Node 24 和 Git 执行 `npm ci --ignore-scripts && npm run test:multi` 可重跑
本地 EVM。[测试合约](tests/multi/Multi.sol)采用外置份额和直接所有人退出，
未覆盖委托退出、完整的限额接口、费用、收益和预言机验证。

## ERC-4626 同步报价与 ERC-7540 异步账本

同步报价采用一单位虚拟资产和一单位虚拟份额。a 表示资产，s 表示份额。
四个操作分别使用同一个快照，假设调用成功，实际费率不超过预览费率。
证明包括两种舍入的上下界、费用分解、四种预览不等式和固定汇率往返上界。
另用 Python 有理数计算独立核对 768 个案例。

基础 `async` 轨迹仅处理一个方向和一个 ID。存款用资产计输入，赎回用份额计输入。
非零 ID 首次履约后封闭批次，fill 的 controller 填 null，按剩余待处理量的
num/den 同时履约，任一行不能整除就拒绝整批。零 ID 按控制人聚合，履约时指定控制人。
输出按累计已领取量乘以固定净汇率 rateNum/rateDen 向下取整，再取差额。
示例里 10 和 20 各履约一半，第一位控制人领取 5 单位输入对应的 7 单位输出。

证明覆盖每行输入守恒、领取限制、零 ID 聚合、按比例履约和累计定价。
批次封闭与精确整除是本模型选择。跨账本 ID 模式、调用权限和真实资产转移由外部保证。
未验证 Solidity 实现、整数溢出、收益变化或经济安全性。

## ERC-7887 异步撤销与 Centrifuge 对照

[示例](examples/cancellation.json)中，控制人申请存入 100 单位资产。已履约 30 后，
操作员申请撤销剩余 70。撤销处理中又履约 10，随后分两次退回 20 和 40。
按固定 1∶1 汇率共可领取 40 份额并收回 60 资产。最后一笔退款尚未领取时，
新申请的 5 单位资产已进入待处理状态。

[`cancel` 模式](docs/cancellation.md)扩展了 ERC-7540 的零 ID 请求，分别记录
每名控制人的存款和赎回。控制人可授权或撤销操作员。提交撤销时不能指定部分金额，
也不会自动转账。只有受信任的结算回调才能增加可退余额，领取需单独调用。
每次拒绝在 `steps` 返回 `result: null` 和原因，账本不变，后续请求继续执行。

[任意历史证明](Vault/Cancel/History.lean)从实际接受的事件重算累计输入和两类领取量。
就任一控制人和方向而言，普通领取加退款不会超过累计申请量。只要最后一次撤销时
的累计申请量仍大于累计履约量与累计撤销量之和，该方向就继续禁止新申请。
[独立 Python 检验](tests/test_cancel.py)覆盖 4,195 条历史及 22 份无效输入。

安装 npm 依赖后，运行 `npm run test:centrifuge` 可在本地 EVM 对照 Centrifuge
v3.3.0 的 AsyncVault 与 AsyncRequestManager。130 次调用中包含 42 次回退。
运行 `node scripts/compare.mjs examples/cancellation.json` 可查看逐步对照结果，
也可直接检查[内核重放证明](examples/proofs/cancellation.lean)。外部登记、代币、
托管与跨链通信由测试环境模拟。结算量超出待处理量时，Lean 拒绝该步，对照工具
不会向合约提交这种回调。形式化结果不涵盖链上部署、真实偿付能力或结算时限。

## OpenZeppelin 对照

[复现说明与源码索引](docs/openzeppelin.md)。使用 Node 24 和 Git 执行
`npm ci --ignore-scripts && npm test`，本地编译固定版本的 OpenZeppelin 源码并执行 EVM
字节码。首次运行会下载指定提交，之后可离线重放，无需钱包或 RPC。

`oz-quotes` 支持独立的出入费率、小数偏移和 uint256 边界。
`oz-execute` 逐步返回实际转账和份额变化。数额和费率用十进制字符串表示，
执行回退时 result 为 null，账本保持原状并继续下一步。
Lean 证明覆盖手写语义，EVM 差分测试为源码对应提供有限的实测证据。

`lake exe vault examples/oz-admin.json` 会重放双控制人的 ERC-7540 Admin 策略。
它锁定 OpenZeppelin 开发版提交，并选择请求时销毁、领取时铸造的托管方式。
同一控制人的多次履约合并定价，最终领取会用尽余量。示例第 8 步试图动用
另一位控制人待处理的 25 单位资产，合约回退，后续按原状态继续。
该模式独立于上面的固定汇率批次模型。Admin 测试外壳仅供本地实验。

`lake exe vault examples/oz-epoch.json` 重放非零 ID 的 Epoch 策略。每位控制人
按先后顺序领取，较新的已履约批次可能被旧批次阻挡。示例还演示同批次多人领取时
舍入余量如何影响剩余价格、最后的 mint 与 withdraw 如何释放余额。
[证明和测试索引](docs/openzeppelin.md#erc-7540-epoch)涵盖每个方向 32 个队列位置的上限、
偿付与现金守恒。开发版策略固定使用手动推进的批次和两名控制人。
差分测试检查 18 条历史、649 次调用，包含 105 次回滚。
[逐批次证明](Vault/OZ/EpochLifecycle.lean)覆盖任意后续交易序列。关闭后的同一 ID
每个方向至多有一次正额履约。待处理权益只有经过该次履约才能改变。
任一控制人的输入耗尽后，即使在新批次重新发起请求，旧 ID 也无法再次领取。
EVM 测试还按 ID 和方向对 165,234 个连续区间逐一核对了这些性质。

ERC-4626 的两种合约各提取 7 个表达式。执行 `npm run extract` 可从固定版本的
solc 语法树重新生成 [Lean 表达式](Vault/OZ/Generated.lean)，CI 会逐字比对。
[对应证明](Vault/OZ/Correspondence.lean)同时检查输出和算术边界。
[多步定价证明](Vault/OZ/Rate.lean)涵盖捐赠和失败调用。固定费率、无外部资金流入、
单一用户操作且费用接收方独立时，若用户结束时份额不少于初始值，钱包资产不会增加。
编译器、提取器、余额读取与底层乘除法实现属于信任边界。

## 自定义合约对照与具体证明

构建并安装 npm 依赖后，可以修改任意一个 `examples/oz-*.json`，再执行以下命令。

```sh
proofdir="$(mktemp -d)"
node scripts/compare.mjs examples/oz-epoch.json --certificate "$proofdir/Epoch.lean"
lake env lean -DwarningAsError=true "$proofdir/Epoch.lean"
```

[对照工具](docs/openzeppelin.md#compare-your-own-input-and-export-a-proof)会编译固定版本合约、
执行本地 EVM，输出实际观测值和每次回退的错误选择器。全部相符返回 0，
字段差异返回 1 并标出第一个不同的位置，输入或工具失败返回 2。
省略 `--certificate` 可只看 JSON 报告。证明文件只新建，不覆盖已有文件。
可以直接阅读 [Epoch 证明](examples/proofs/epoch.lean)，也可以运行 `scripts/check.sh`
离线复核[已保存的全部证明](examples/proofs)。`npm run test:oz` 会在本地 EVM 重跑示例，
逐字节核对重新生成的证明与仓库中的文件。

`agrees` 对六种报价或每步返回值和账本状态逐项重算。状态轨迹还会证明最终状态
对应、每步现金守恒，以及同步账本的余额上界或异步账本的偿付能力。导出的文件
包含明文输入和观测值。请用合成数据或私有目录。内核复核的是文件中的字面量，
额外查询、日志、回退原因和字节码来源另由差分测试核对。

## 证明检查

`scripts/check.sh` 使用 `leanchecker` 重放库和命令行模块。
[依赖审计](tests/Audit.lean)遍历项目导入的全部定理，包括私有辅助证明和自动生成的引理。
发现新增公理或依赖 `propext`、`Classical.choice`、`Quot.sound` 之外的公理时，检查失败。
