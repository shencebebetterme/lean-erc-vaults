import Vault
import Main
import Lean

#print axioms Vault.ceil_le
#print axioms Vault.floor_bounds
#print axioms Vault.ceil_bounds
#print axioms Vault.fee_accounting
#print axioms Vault.net_mono
#print axioms Vault.gross_mono
#print axioms Vault.preview_bounds
#print axioms Vault.roundtrip
#print axioms Vault.Async.read_after_write
#print axioms Vault.Async.owner
#print axioms Vault.Async.get_balanced
#print axioms Vault.Async.put_balanced
#print axioms Vault.Async.release_balanced
#print axioms Vault.Async.step_balanced
#print axioms Vault.Async.trace_balanced
#print axioms Vault.Async.aggregate_zero
#print axioms Vault.Async.claim_consumes
#print axioms Vault.Async.no_skip
#print axioms Vault.Async.no_double_claim
#print axioms Vault.Async.pro_rata
#print axioms Vault.Async.payout
#print axioms Vault.Async.common_rate
#print axioms Vault.OZ.up_eq
#print axioms Vault.OZ.total_eq
#print axioms Vault.OZ.raw_eq
#print axioms Vault.OZ.adjusted_shares
#print axioms Vault.OZ.source_eq_spec
#print axioms Vault.OZ.checked_iff
#print axioms Vault.OZ.gross_le_iff
#print axioms Vault.OZ.mint_le_iff
#print axioms Vault.OZ.withdraw_le_iff
#print axioms Vault.OZ.maxWithdraw_iff
#print axioms Vault.OZ.gross_net_le
#print axioms Vault.OZ.net_gross
#print axioms Vault.OZ.enter_conserves
#print axioms Vault.OZ.leave_conserves
#print axioms Vault.OZ.returns_preview
#print axioms Vault.OZ.step_conserves
#print axioms Vault.OZ.trace_conserves
#print axioms Vault.OZ.Admin.fill_iff
#print axioms Vault.OZ.Admin.price_bounded
#print axioms Vault.OZ.Admin.consume_exact
#print axioms Vault.OZ.Admin.full_drains
#print axioms Vault.OZ.Admin.partial_input
#print axioms Vault.OZ.Admin.partial_output
#print axioms Vault.OZ.Admin.blended
#print axioms Vault.OZ.Admin.solvent_iff
#print axioms Vault.OZ.Admin.effective_assets
#print axioms Vault.OZ.Admin.effective_shares
#print axioms Vault.OZ.Admin.act_cash
#print axioms Vault.OZ.Admin.act_debt
#print axioms Vault.OZ.Admin.step_iff
#print axioms Vault.OZ.Admin.step_cash
#print axioms Vault.OZ.Admin.isolation
#print axioms Vault.OZ.Admin.trace_safe
#print axioms Vault.OZ.Admin.solvent_preserved
#print axioms Vault.OZ.Admin.act_rate
#print axioms Vault.OZ.Admin.rate_stable
#print axioms Vault.OZ.Epoch.get_le
#print axioms Vault.OZ.Epoch.add_total
#print axioms Vault.OZ.Epoch.sub_total
#print axioms Vault.OZ.Epoch.fill_all
#print axioms Vault.OZ.Epoch.fill_zero
#print axioms Vault.OZ.Epoch.common_rate
#print axioms Vault.OZ.Epoch.pro_rata
#print axioms Vault.OZ.Epoch.slice_specified
#print axioms Vault.OZ.Epoch.slice_bounds
#print axioms Vault.OZ.Epoch.slice_conservation
#print axioms Vault.OZ.Epoch.remaining_rate
#print axioms Vault.OZ.Epoch.closed_only
#print axioms Vault.OZ.Epoch.post_aggregates
#print axioms Vault.OZ.Epoch.post_limit
#print axioms Vault.OZ.Epoch.pending_blocks
#print axioms Vault.OZ.Epoch.zero_unchanged
#print axioms Vault.OZ.Epoch.specified_add
#print axioms Vault.OZ.Epoch.drain_accounted
#print axioms Vault.OZ.Epoch.claim_accounted
#print axioms Vault.OZ.Epoch.other_unchanged
#print axioms Vault.OZ.Epoch.priced_after
#print axioms Vault.OZ.Epoch.drain_unpriced
#print axioms Vault.OZ.Epoch.post_totals
#print axioms Vault.OZ.Epoch.fulfill_unpriced
#print axioms Vault.OZ.Epoch.claim_totals
#print axioms Vault.OZ.Epoch.act_cash
#print axioms Vault.OZ.Epoch.act_safe
#print axioms Vault.OZ.Epoch.trace_safe
#print axioms Vault.OZ.Epoch.mint_residue
#print axioms Vault.OZ.Epoch.withdrawal_residue
#print axioms Vault.OZ.Epoch.membership_count
#print axioms Vault.OZ.Epoch.post_bounded
#print axioms Vault.OZ.Epoch.fulfill_bounded
#print axioms Vault.OZ.Epoch.drain_slots
#print axioms Vault.OZ.Epoch.claim_bounded
#print axioms Vault.OZ.Epoch.bump_bounded
#print axioms Vault.OZ.Epoch.act_bounded
#print axioms Vault.OZ.Epoch.trace_limits
#print axioms Vault.OZ.Ast.fees_value
#print axioms Vault.OZ.Ast.plain_value
#print axioms Vault.OZ.Ast.fee_le
#print axioms Vault.OZ.Ast.fees_defined
#print axioms Vault.OZ.Ast.plain_defined
#print axioms Vault.OZ.Ast.checked_fees_iff
#print axioms Vault.OZ.Ast.checked_plain_iff
#print axioms Vault.OZ.Ast.max_withdraw_dispatch
#print axioms Vault.OZ.Ast.max_withdraw_iff
#print axioms Vault.OZ.units_pos
#print axioms Vault.OZ.rate_trans
#print axioms Vault.OZ.enter_rate
#print axioms Vault.OZ.leave_rate
#print axioms Vault.OZ.step_rate
#print axioms Vault.OZ.treasury_mono
#print axioms Vault.OZ.trace_rate
#print axioms Vault.OZ.closed_wallet
#print axioms Vault.OZ.Epoch.Progress.idle
#print axioms Vault.OZ.Epoch.Progress.total
#print axioms Vault.OZ.Epoch.Progress.still_pending
#print axioms Vault.OZ.Epoch.Progress.trans
#print axioms Vault.OZ.Epoch.slice_progress
#print axioms Vault.OZ.Epoch.drain_progress
#print axioms Vault.OZ.Epoch.tracks_idle
#print axioms Vault.OZ.Epoch.tracks_post
#print axioms Vault.OZ.Epoch.tracks_claim
#print axioms Vault.OZ.Epoch.tracks_fulfill
#print axioms Vault.OZ.Epoch.act_tracks
#print axioms Vault.OZ.Epoch.trace_tracks
#print axioms Vault.OZ.Epoch.spent_stays_spent
#print axioms Vault.OZ.Epoch.positive_fill_required
#print axioms Vault.OZ.Replay.length
#print axioms Vault.OZ.Replay.final_eq
#print axioms Vault.OZ.Replay.preserve
#print axioms Vault.OZ.Replay.step_fits
#print axioms Vault.OZ.Replay.sync_report
#print axioms Vault.OZ.Replay.admin_report
#print axioms Vault.OZ.Replay.epoch_report

#print axioms Vault.Cancel.get_put
#print axioms Vault.Cancel.get_other
#print axioms Vault.Cancel.set_effect
#print axioms Vault.Cancel.set_other
#print axioms Vault.Cancel.rejected
#print axioms Vault.Cancel.authorized
#print axioms Vault.Cancel.isolation
#print axioms Vault.Cancel.move_reject
#print axioms Vault.Cancel.act_row
#print axioms Vault.Cancel.pending_blocks
#print axioms Vault.Cancel.begin_cancel
#print axioms Vault.Cancel.settle_result
#print axioms Vault.Cancel.claim_cancel
#print axioms Vault.Cancel.drained
#print axioms Vault.Cancel.move_safe
#print axioms Vault.Cancel.step_safe
#print axioms Vault.Cancel.continue_safe
#print axioms Vault.Cancel.trace_safe
#print axioms Vault.Cancel.accounted
#print axioms Vault.Cancel.disjoint_bounds
#print axioms Vault.Cancel.cancellation_window
#print axioms Vault.Cancel.refund_requires_cancel

#print axioms Vault.Multi.users_distinct
#print axioms Vault.Multi.discover
#print axioms Vault.Multi.common_share
#print axioms Vault.Multi.rounding
#print axioms Vault.Multi.quote_fits
#print axioms Vault.Multi.cross_entry
#print axioms Vault.Multi.checked
#print axioms Vault.Multi.rejected
#print axioms Vault.Multi.accepted
#print axioms Vault.Multi.credit_receiver
#print axioms Vault.Multi.debit_owner
#print axioms Vault.Multi.settle_asset
#print axioms Vault.Multi.isolate_asset
#print axioms Vault.Multi.frame_count
#print axioms Vault.Multi.execute_units
#print axioms Vault.Multi.execute_backed
#print axioms Vault.Multi.dust_mono
#print axioms Vault.Multi.trace_units
#print axioms Vault.Multi.trace_backed
#print axioms Vault.Multi.outside_accounted
#print axioms Vault.Multi.outside_bound
#print axioms Vault.Multi.every_frame

#print axioms Vault.Accrual.annual_floor
#print axioms Vault.Accrual.incentive_floor
#print axioms Vault.Accrual.recovery_free
#print axioms Vault.Accrual.monotone
#print axioms Vault.Accrual.every_frame
#print axioms Vault.Accrual.no_repeat
#print axioms Vault.Accrual.no_repeat_time
#print axioms Vault.Accrual.unique_basis
#print axioms Vault.Accrual.aggregate_cap
#print axioms Vault.Accrual.frame_prefix
#print axioms Vault.Accrual.every_reading
#print axioms Vault.Accrual.Abi.checkpoint_receipts
#print axioms Vault.Accrual.Abi.all_receipts
#print axioms Vault.Accrual.Abi.treasury_balance

-- Select declarations by their defining modules. This also checks private
-- helpers and generated lemmas absent from the human-readable list above.
open Lean in
run_cmd do
  let header := (← getEnv).header
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if mod.getRoot == `Vault || mod == `Main then
      for info in data.constants do
        if info.isAxiom then throwError "unproved declaration {info.name}"
        if info.isTheorem then
          count := count + 1
          for dep in ← collectAxioms info.name do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
              throwError "unexpected axiom {dep} in {info.name}"
  if count == 0 then throwError "no theorems imported"
  logInfo m!"Checked dependencies of {count} theorems including generated declarations"

#print axioms Vault.Custody.transition_safe
#print axioms Vault.Custody.rollback
#print axioms Vault.Custody.callback_units
#print axioms Vault.Custody.known_revert
#print axioms Vault.Custody.collect_call
#print axioms Vault.Custody.project_step
#print axioms Vault.Custody.project_balanced
#print axioms Vault.Custody.every_prefix
#print axioms Vault.Custody.no_repeat
#print axioms Vault.Custody.observed_rollback
