// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.35;

import {IERC20} from "contracts/token/ERC20/IERC20.sol";
import {ERC20} from "contracts/token/ERC20/ERC20.sol";
import {ERC20Mock} from "contracts/mocks/token/ERC20Mock.sol";
import {Math} from "contracts/utils/math/Math.sol";

// Test fixture for this repository's closed, direct-owner profile only.
// No max* methods, governance, delegated exits, yield or production price source.
contract CommonShare is ERC20 {
    address private immutable registrar = msg.sender;
    mapping(address asset => address entry) public vault;
    mapping(address entry => bool) private registered;
    event VaultUpdate(address indexed asset, address vault);

    constructor() ERC20("Fixture share", "FS") {}

    function link(address asset, address entry) external {
        require(msg.sender == registrar && vault[asset] == address(0) && !registered[entry]);
        registered[entry] = true;
        vault[asset] = entry;
        emit VaultUpdate(asset, entry);
    }

    function issue(address receiver, uint256 shares) external {
        require(registered[msg.sender]);
        _mint(receiver, shares);
    }

    function destroy(address owner, uint256 shares) external {
        require(registered[msg.sender]);
        _burn(owner, shares);
    }

    function supportsInterface(bytes4 id) external pure returns (bool) {
        return id == 0x01ffc9a7 || id == 0xf815c03d;
    }
}

contract Entry {
    IERC20 public immutable asset;
    CommonShare public immutable share;
    uint256 private immutable p;
    uint256 private immutable u;

    error Funds();
    error Overflow();
    error Unauthorized();
    error Shares();
    error Liquidity();
    event Deposit(address indexed sender, address indexed owner, uint256 assets, uint256 shares);
    event Withdraw(address indexed sender, address indexed receiver, address indexed owner,
        uint256 assets, uint256 shares);

    constructor(IERC20 a, CommonShare s, uint256 price, uint256 unit) {
        require(price > 0 && unit > 0);
        asset = a;
        share = s;
        p = price;
        u = unit;
    }

    function supportsInterface(bytes4 id) external pure returns (bool) {
        return id == 0x01ffc9a7 || id == 0x2f0a18c5;
    }

    function totalAssets() public view returns (uint256) { return asset.balanceOf(address(this)); }

    function convertToShares(uint256 a) public view returns (uint256) { return Math.mulDiv(a, p, u); }
    function convertToAssets(uint256 s) public view returns (uint256) { return Math.mulDiv(s, u, p); }
    function previewDeposit(uint256 a) public view returns (uint256) { return convertToShares(a); }
    function previewRedeem(uint256 s) public view returns (uint256) { return convertToAssets(s); }
    function previewMint(uint256 s) public view returns (uint256) {
        return Math.mulDiv(s, u, p, Math.Rounding.Ceil);
    }
    function previewWithdraw(uint256 a) public view returns (uint256) {
        return Math.mulDiv(a, p, u, Math.Rounding.Ceil);
    }

    function deposit(uint256 assets, address receiver) external returns (uint256 shares) {
        shares = previewDeposit(assets);
        enter(assets, shares, receiver);
    }
    function mint(uint256 shares, address receiver) external returns (uint256 assets) {
        assets = previewMint(shares);
        enter(assets, shares, receiver);
    }
    function withdraw(uint256 assets, address receiver, address owner) external returns (uint256 shares) {
        shares = previewWithdraw(assets);
        exit(assets, shares, receiver, owner);
    }
    function redeem(uint256 shares, address receiver, address owner) external returns (uint256 assets) {
        assets = previewRedeem(shares);
        exit(assets, shares, receiver, owner);
    }

    function enter(uint256 a, uint256 s, address receiver) private {
        if (asset.balanceOf(msg.sender) < a) revert Funds();
        if (type(uint256).max - share.totalSupply() < s) revert Overflow();
        require(asset.transferFrom(msg.sender, address(this), a));
        share.issue(receiver, s);
        emit Deposit(msg.sender, receiver, a, s);
    }

    function exit(uint256 a, uint256 s, address receiver, address owner) private {
        if (msg.sender != owner) revert Unauthorized();
        if (share.balanceOf(owner) < s) revert Shares();
        if (totalAssets() < a) revert Liquidity();
        share.destroy(owner, s);
        require(asset.transfer(receiver, a));
        emit Withdraw(msg.sender, receiver, owner, a, s);
    }
}
