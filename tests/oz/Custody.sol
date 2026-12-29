// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.20;

import {ERC20Mock} from "contracts/mocks/token/ERC20Mock.sol";

// Local EVM only. Share lookup and permission checks used by AsyncRequestManager.
// Both tokens use actual OZ ERC20 storage, allowances and Transfer events.
contract CustodyShare is ERC20Mock {
    address private linked;

    function link(address addr) external { linked = addr; }
    function vault(address) external view returns (address) { return linked; }
    function checkTransferRestriction(address, address, uint256) external pure returns (bool) { return true; }
}
