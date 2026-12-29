// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.28;

import {VaultDetails} from "src/core/spoke/interfaces/ISpokeRegistry.sol";
import {PoolId} from "src/core/types/PoolId.sol";
import {ShareClassId} from "src/core/types/ShareClassId.sol";
import {AssetId} from "src/core/types/AssetId.sol";

interface Payment {
    function transfer(address to, uint256 amount) external returns (bool);
}

// Local substitutes for the registry, gateway, spoke and pool escrow.
// The vault and request manager run the pinned upstream Solidity.
contract Escrow {
    address private immutable asset;
    address private immutable share;
    address private linked;
    address private manager;
    bool private duplicateNextRefund;

    constructor(address asset_, address share_, bool fault) {
        asset = asset_;
        share = share_;
        duplicateNextRefund = fault;
    }

    function link(address vault_, address manager_) external {
        require(linked == address(0));
        linked = vault_;
        manager = manager_;
    }
    function isLinked(address addr) external view returns (bool) { return linked == addr; }
    function vaultDetails(address addr) external view returns (VaultDetails memory) {
        return VaultDetails(PoolId.wrap(1), ShareClassId.wrap(bytes16(uint128(1))),
            AssetId.wrap(1), asset, 0, addr == linked);
    }
    function shareToken(uint64, bytes16) external view returns (address) { return share; }
    function idToAsset(uint128, bool) external view returns (address, uint256) { return (asset, 0); }
    function pricePoolPerAsset(uint64, bytes16, uint128, bool) external pure returns (uint128) { return 1e18; }
    function pricePoolPerShare(uint64, bytes16, bool) external pure returns (uint128) { return 5e17; }
    function gateway() external view returns (address) { return address(this); }
    function isBatching() external pure returns (bool) { return true; }
    function request(uint64, bytes16, uint128, bytes calldata, uint128, bool, address) external payable {}
    function escrow(uint64) external view returns (address) { return address(this); }
    function noteDeposit(uint64, bytes16, address, uint256, uint128) external payable {}
    function reserve(uint64, bytes16, address, uint256, uint128, address, bytes32) external payable {}

    function withdrawShares(uint64, bytes16, address receiver, uint128 amount) external payable {
        require(msg.sender == manager);
        require(Payment(share).transfer(receiver, amount));
    }
    function withdrawReserved(uint64, bytes16, address token, uint256, address receiver, uint128 amount, address, bytes32)
        external payable
    {
        require(msg.sender == manager && token == asset);
        require(Payment(asset).transfer(receiver, amount));
        // Fault injection in the local fixture only. The manager and vault
        // still report a single refund, and the ERC-20 supply still balances.
        if (duplicateNextRefund) {
            duplicateNextRefund = false;
            require(Payment(asset).transfer(receiver, amount));
        }
    }
}
