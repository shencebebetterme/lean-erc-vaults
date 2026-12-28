// SPDX-License-Identifier: MIT
pragma solidity 0.8.35;

import {IERC20} from "contracts/token/ERC20/IERC20.sol";
import {ERC20} from "contracts/token/ERC20/ERC20.sol";
import {ERC20Mock} from "contracts/mocks/token/ERC20Mock.sol";
import {ERC7540} from "contracts/token/ERC20/extensions/ERC7540.sol";
import {ERC7540AdminMock} from "contracts/mocks/token/ERC7540AdminMock.sol";

// Local test fixture. The test driver supplies fulfillment parameters.
contract AdminVault is ERC7540AdminMock {
    constructor(IERC20 token)
        ERC20("Admin", "A") ERC7540(token) ERC7540AdminMock(address(0)) {}

    function fulfillDeposit(uint256 assets, uint256 shares, address controller) external {
        _fulfillDeposit(assets, shares, controller);
    }

    function fulfillRedeem(uint256 shares, uint256 assets, address controller) external {
        _fulfillRedeem(shares, assets, controller);
    }

    function outstanding() external view returns (uint256) {
        return _totalOutstandingShares();
    }
}
