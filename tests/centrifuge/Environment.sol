// Local EVM fixture. The vault and request manager are the unmodified upstream contracts.
// This single test double supplies the surrounding registry, tokens, gateway and spoke.
pragma solidity 0.8.28;

import {VaultDetails} from "src/core/spoke/interfaces/ISpokeRegistry.sol";
import {PoolId} from "src/core/types/PoolId.sol";
import {ShareClassId} from "src/core/types/ShareClassId.sol";
import {AssetId} from "src/core/types/AssetId.sol";

contract Environment {
    error NoShareAllowance();
    address private linked;
    address public lastReceiver;
    uint256 public assetsPaid;
    uint256 public sharesPaid;

    function link(address addr) external { linked = addr; }
    function vault(address) external view returns (address) { return linked; }
    function isLinked(address addr) external view returns (bool) { return linked == addr; }
    function vaultDetails(address addr) external view returns (VaultDetails memory) {
        return VaultDetails(PoolId.wrap(1), ShareClassId.wrap(bytes16(uint128(1))),
            AssetId.wrap(1), address(this), 0, addr == linked);
    }
    function shareToken(uint64, bytes16) external view returns (address) { return address(this); }
    function idToAsset(uint128, bool) external view returns (address, uint256) { return (address(this), 0); }
    function pricePoolPerAsset(uint64, bytes16, uint128, bool) external pure returns (uint128) { return 1e18; }
    function pricePoolPerShare(uint64, bytes16, bool) external pure returns (uint128) { return 1e18; }

    function decimals() external pure returns (uint8) { return 18; }
    function balanceOf(address) external pure returns (uint256) { return type(uint256).max; }
    function transferFrom(address, address, uint256) external pure returns (bool) { return true; }
    function checkTransferRestriction(address, address, uint256) external pure returns (bool) { return true; }
    function transferSharesFrom(uint64, bytes16, address sender, address owner, address, uint256) external pure {
        require(sender == owner, NoShareAllowance());
    }

    function gateway() external view returns (address) { return address(this); }
    function isBatching() external pure returns (bool) { return true; }
    function request(uint64, bytes16, uint128, bytes calldata, uint128, bool, address) external payable {}
    function escrow(uint64) external view returns (address) { return address(this); }
    function noteDeposit(uint64, bytes16, address, uint256, uint128) external payable {}
    function reserve(uint64, bytes16, address, uint256, uint128, address, bytes32) external payable {}

    // Record withdrawal calls for both positive- and negative-case comparisons.
    function withdrawReserved(uint64, bytes16, address, uint256, address receiver, uint128 amount, address, bytes32)
        external payable
    {
        lastReceiver = receiver;
        assetsPaid += amount;
    }
    function withdrawShares(uint64, bytes16, address receiver, uint128 amount) external payable {
        lastReceiver = receiver;
        sharesPaid += amount;
    }
}
