// SPDX-License-Identifier: MIT
pragma solidity 0.8.35;

import {IERC20} from "contracts/token/ERC20/IERC20.sol";
import {ERC20} from "contracts/token/ERC20/ERC20.sol";
import {ERC20Mock} from "contracts/mocks/token/ERC20Mock.sol";
import {ERC4626} from "contracts/token/ERC20/extensions/ERC4626.sol";
import {ERC4626Fees} from "contracts/mocks/docs/ERC4626Fees.sol";

// Fixtures only. All quote, movement and accounting methods come from upstream.
contract PlainVault is ERC4626 {
    uint8 private immutable offset;
    constructor(IERC20 token, uint8 o) ERC4626(token) ERC20("Plain", "P") { offset = o; }
    function _decimalsOffset() internal view override returns (uint8) { return offset; }
    function seed(address holder, uint256 shares) external { _mint(holder, shares); }
}

contract FeeVault is ERC4626Fees {
    uint8 private immutable offset;
    uint256 private immutable entry;
    uint256 private immutable exitFee;
    address private immutable treasury;

    constructor(IERC20 token, uint8 o, uint256 e, uint256 f, address t)
        ERC4626(token) ERC20("Fees", "F") {
        offset = o;
        entry = e;
        exitFee = f;
        treasury = t;
    }

    function _decimalsOffset() internal view override returns (uint8) { return offset; }
    function _entryFeeBasisPoints() internal view override returns (uint256) { return entry; }
    function _exitFeeBasisPoints() internal view override returns (uint256) { return exitFee; }
    function _entryFeeRecipient() internal view override returns (address) { return treasury; }
    function _exitFeeRecipient() internal view override returns (address) { return treasury; }
    function seed(address holder, uint256 shares) external { _mint(holder, shares); }
}
