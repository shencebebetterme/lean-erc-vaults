// SPDX-License-Identifier: MIT
pragma solidity 0.8.35;

import {IERC20} from "contracts/token/ERC20/IERC20.sol";
import {ERC20} from "contracts/token/ERC20/ERC20.sol";
import {ERC20Mock} from "contracts/mocks/token/ERC20Mock.sol";
import {ERC7540} from "contracts/token/ERC20/extensions/ERC7540.sol";
import {ERC7540EpochMock, ERC7540ManualEpochMock} from "contracts/mocks/token/ERC7540EpochMock.sol";

// Test visibility only. The mock provides the manual clock and both upstream strategies.
contract EpochVault is ERC7540ManualEpochMock {
    constructor(IERC20 token)
        ERC20("Epoch", "E") ERC7540(token) ERC7540EpochMock(address(0)) {}

    function fulfillDeposit(uint256 epochId, uint256 shares) external {
        _fulfillDeposit(epochId, shares);
    }

    function fulfillRedeem(uint256 epochId, uint256 assets) external {
        _fulfillRedeem(epochId, assets);
    }

    function outstanding() external view returns (uint256) {
        return _totalOutstandingShares();
    }

    // Bundle public reads to check every ID after each call, including reverted calls.
    function rows(uint256 i, address a, address b) external view returns (uint256[12] memory) {
        return [
            totalDepositAssets(i), totalDepositShares(i),
            pendingDepositRequest(i,a), pendingDepositRequest(i,b),
            claimableDepositRequest(i,a), claimableDepositRequest(i,b),
            totalRedeemShares(i), totalRedeemAssets(i),
            pendingRedeemRequest(i,a), pendingRedeemRequest(i,b),
            claimableRedeemRequest(i,a), claimableRedeemRequest(i,b)
        ];
    }
}
