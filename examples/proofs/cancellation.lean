import Vault

-- Local Centrifuge EVM observations, normalized as described in docs/cancellation.md.
-- Each optional row lists pending, claimable, claimableCancel and pendingCancel.
open Vault.Cancel
namespace ConcreteVault.Cancellation
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def events : List Event := [
  .act ⟨1, .deposit⟩ (.request 1 100),
  .act ⟨1, .deposit⟩ (.settle 30 0),
  .setOperator 1 3 true,
  .act ⟨1, .deposit⟩ (.cancel 3),
  .act ⟨1, .deposit⟩ (.request 1 5),
  .act ⟨1, .redeem⟩ (.request 1 9),
  .act ⟨2, .deposit⟩ (.request 2 12),
  .act ⟨1, .deposit⟩ (.settle 10 20),
  .act ⟨1, .deposit⟩ (.claim 3 2 40),
  .setOperator 1 3 false,
  .act ⟨1, .deposit⟩ (.claimCancel 3 2),
  .act ⟨1, .deposit⟩ (.claimCancel 1 2),
  .act ⟨1, .deposit⟩ (.settle 0 40),
  .act ⟨1, .deposit⟩ (.request 1 5),
  .act ⟨1, .deposit⟩ (.claimCancel 1 1),
  .act ⟨1, .deposit⟩ (.claimCancel 1 1),
  .act ⟨1, .redeem⟩ (.cancel 1),
  .act ⟨1, .redeem⟩ (.settle 5 4),
  .act ⟨1, .redeem⟩ (.claimCancel 1 1),
  .act ⟨1, .redeem⟩ (.claim 1 2 5)]

def observed : List Frame := [
  ⟨.act ⟨1, .deposit⟩ (.request 1 100), .ok 0, some ⟨100, 0, 0, false⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.settle 30 0), .ok 0, some ⟨70, 30, 0, false⟩⟩,
  ⟨.setOperator 1 3 true, .ok 0, none⟩,
  ⟨.act ⟨1, .deposit⟩ (.cancel 3), .ok 0, some ⟨70, 30, 0, true⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.request 1 5), .reject .pendingCancellation, some ⟨70, 30, 0, true⟩⟩,
  ⟨.act ⟨1, .redeem⟩ (.request 1 9), .ok 0, some ⟨9, 0, 0, false⟩⟩,
  ⟨.act ⟨2, .deposit⟩ (.request 2 12), .ok 0, some ⟨12, 0, 0, false⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.settle 10 20), .ok 0, some ⟨40, 40, 20, true⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.claim 3 2 40), .ok 40, some ⟨40, 0, 20, true⟩⟩,
  ⟨.setOperator 1 3 false, .ok 0, none⟩,
  ⟨.act ⟨1, .deposit⟩ (.claimCancel 3 2), .reject .unauthorized, some ⟨40, 0, 20, true⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.claimCancel 1 2), .ok 20, some ⟨40, 0, 0, true⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.settle 0 40), .ok 0, some ⟨0, 0, 40, false⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.request 1 5), .ok 0, some ⟨5, 0, 40, false⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.claimCancel 1 1), .ok 40, some ⟨5, 0, 0, false⟩⟩,
  ⟨.act ⟨1, .deposit⟩ (.claimCancel 1 1), .ok 0, some ⟨5, 0, 0, false⟩⟩,
  ⟨.act ⟨1, .redeem⟩ (.cancel 1), .ok 0, some ⟨9, 0, 0, true⟩⟩,
  ⟨.act ⟨1, .redeem⟩ (.settle 5 4), .ok 0, some ⟨0, 5, 4, false⟩⟩,
  ⟨.act ⟨1, .redeem⟩ (.claimCancel 1 1), .ok 4, some ⟨0, 5, 0, false⟩⟩,
  ⟨.act ⟨1, .redeem⟩ (.claim 1 2 5), .ok 5, some ⟨0, 0, 0, false⟩⟩]

theorem agrees : (replay events).newest.reverse = observed := by decide +kernel

theorem every_key (k : Key) :
    Safe ((replay events).book.get k) (observed.reverse.foldr (record k) {}) := by
  rw [← agrees, List.reverse_reverse]
  exact trace_safe k events

#print axioms agrees
#print axioms every_key
end ConcreteVault.Cancellation
