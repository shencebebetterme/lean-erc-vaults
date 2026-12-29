// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.35;

import {ERC20} from "contracts/token/ERC20/ERC20.sol";
import {ERC20Mock} from "contracts/mocks/token/ERC20Mock.sol";
import {ERC4626} from "contracts/token/ERC20/extensions/ERC4626.sol";

// Local differential fixture only. The harness opens with one real deposit,
// then calls checkpoint exclusively. The supplied clock and loss are trusted.
contract AccrualVault is ERC4626 {
    ERC20Mock immutable token;
    address public immutable recipient;
    uint256 public immutable interestBps;
    uint256 public immutable managementBps;
    uint256 public immutable performanceBps;
    uint64 public last;
    uint256 public mark;
    uint256 public income;
    uint256 public losses;
    uint256 public management;
    uint256 public performance;
    error InvalidCheckpoint();

    constructor(ERC20Mock asset_, address recipient_, uint64 time, uint128 capital,
        uint16 interest_, uint16 management_, uint16 performance_)
        ERC4626(asset_) ERC20("Accrual", "AC") {
        token = asset_;
        recipient = recipient_;
        last = time;
        mark = capital;
        interestBps = interest_;
        managementBps = management_;
        performanceBps = performance_;
    }

    function checkpoint(uint64 time, uint128 loss) external {
        if (time <= last) revert InvalidCheckpoint();
        uint256 elapsed = time - last;
        uint256 opening = totalAssets();
        uint256 gain = opening * elapsed * interestBps / (365 days * 10000);
        income += gain;
        if (income > type(uint128).max || opening + gain > type(uint128).max ||
            loss > opening + gain) revert InvalidCheckpoint();
        token.mint(address(this), gain);
        token.burn(address(this), loss);
        losses += loss;
        uint256 fee = opening * elapsed * managementBps / (365 days * 10000);
        if (fee > totalAssets()) fee = totalAssets();
        management += fee;
        token.transfer(recipient, fee);
        uint256 value = totalAssets();
        if (value > mark) {
            uint256 bonus = (value - mark) * performanceBps / 10000;
            mark = value;
            performance += bonus;
            token.transfer(recipient, bonus);
        }
        last = time;
    }
}
