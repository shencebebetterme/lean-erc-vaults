import Vault.Custody.Abi

/-!
Independent accounting on the submitted logs and balance reads. The
reference book does not occur in the definition of Balanced. In particular,
one vault event cannot hide two ERC-20 transfers of the same refund.
-/
namespace Vault.Custody
open Vault.Accrual.Abi (Log transferTopic)
open Vault.Cancel (Receipt Totals update)

/-- Sum the first data words of *all* matching logs, including duplicates. -/
def total (contract : Nat) (topics : List Nat) (events : List Log) : Nat :=
  (events.map fun e =>
    if e.emitter = contract ∧ e.topics = topics then e.words.headD 0 else 0).sum

structure Flow where
  posted : Nat := 0
  filled : Nat := 0
  cancelled : Nat := 0
  refunds : Nat := 0
  shares : Nat := 0
  /-- Deposits as of the latest successful cancellation request. -/
  watermark : Nat := 0
  deriving DecidableEq

def collect (j : Flow) (events : List Log) : Flow :=
  ⟨j.posted + total asset [transferTopic, owner, escrow] events,
   j.filled + total vault [filledTopic, owner, 0] events,
   j.cancelled + total vault [cancelledTopic, owner, 0] events,
   j.refunds + total asset [transferTopic, escrow, receiver] events,
   j.shares + total share [transferTopic, escrow, receiver] events,
   if total vault [cancelTopic, owner, 0] events = owner then j.posted else j.watermark⟩

def flows (t : Totals) : Flow :=
  ⟨t.posted, t.filled, t.cancelled, t.returned, 2 * t.claimed, t.watermark⟩

theorem collect_call (t : Totals) (a : Action) (r : Option Receipt) :
    collect (flows t) (transaction a r).logs =
      flows (match r with | none => t | some out => update t (command a) out) := by
  cases r with
  | none => cases a <;> rfl
  | some ret =>
    cases ret with
    | reject _ => cases a <;> rfl
    | ok n =>
      cases a <;> simp only [transaction, invoke, logs, command, update]
      all_goals
        repeat' split
        all_goals
          simp [collect, flows, total, Accrual.Abi.transfer, asset, share, vault, owner, escrow,
            filledTopic, cancelledTopic, requestTopic, cancelTopic, Accrual.Abi.depositTopic,
            refundTopic, Nat.mul_add, *]

structure Journal where
  flow : Flow
  last : Reading

def readFrame (j : Journal) (f : Frame) : Journal :=
  ⟨collect j.flow f.call.logs, f.after⟩

def project (s : State) : Journal := ⟨flows s.totals, snapshot s⟩

theorem project_step (s : State) (a : Action) :
    readFrame (project s) (expected s a) = project (transition s a).2 := by
  unfold expected readFrame project transition
  split
  · cases Cancel.move s.row (command a)
    simp only [collect_call]
  · simp only [collect_call]

/-- The public specification uses only actual log totals and observed
    post-call getters. Fills, refunds and posted amounts are asset units.
    Claim transfers are share units, so an asset refund consumes two units
    of the common payment bound. -/
def Balanced (j : Journal) : Prop :=
  let t := j.flow
  let b := j.last
  t.refunds ≤ t.cancelled ∧
  t.shares ≤ 2 * t.filled ∧
  t.shares + 2 * t.refunds ≤ 2 * t.posted ∧
  t.posted = b.row.pending + t.filled + t.cancelled ∧
  t.shares + 2 * b.row.ready = 2 * t.filled ∧
  t.refunds + b.row.refund = t.cancelled ∧
  b.maxMint = 2 * b.row.ready ∧
  b.receiverAssets = t.refunds ∧ b.receiverShares = t.shares ∧
  b.ownerAssets + t.posted = capital ∧
  b.escrowAssets = b.row.pending + b.row.refund + t.filled ∧
  b.escrowShares ≥ b.maxMint ∧
  b.ownerAssets + b.escrowAssets + b.receiverAssets = b.assetSupply ∧
  b.escrowShares + b.receiverShares = b.shareSupply ∧
  b.assetSupply = capital ∧ b.shareSupply = reserve ∧
  (b.row.locked = true ↔ t.filled + t.cancelled < t.watermark) ∧
  (b.row.locked = true → t.watermark = t.posted ∧ b.row.pending > 0)

theorem project_balanced {s : State} (hs : Safe s) : Balanced (project s) := by
  simp only [Safe, Cancel.Safe] at hs
  simp only [Balanced, project, flows, snapshot, reserve]
  repeat' apply And.intro
  all_goals first | omega | grind

def journal (r : Record) (n : Nat) : Journal :=
  (r.steps.take n).foldl readFrame ⟨{}, r.initial⟩

private theorem balanced_take {s : State} {fs : List Frame}
    (hs : Safe s) (ok : replay s fs = true) (n : Nat) :
    Balanced ((fs.take n).foldl readFrame (project s)) := by
  induction fs generalizing s n with
  | nil => simpa using project_balanced hs
  | cons f fs ih =>
    cases n with
    | zero => exact project_balanced hs
    | succ n =>
      simp only [replay, Bool.and_eq_true, decide_eq_true_eq] at ok
      rw [List.take_succ_cons, List.foldl_cons, ← ok.1.2, project_step]
      exact ih (transition_safe hs f.action) ok.2 n

/-- Includes the initial state and all intermediate prefixes, even at
    outstanding cancellations, zero refunds and reverted requests. -/
theorem every_prefix {r : Record} (h : check r = true) :
    ∀ n, Balanced (journal r n) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  intro n
  rw [journal, h.1.1]
  exact balanced_take start_safe h.2 n

private theorem increasing (j : Journal) (fs : List Frame) :
    j.flow.refunds ≤ (fs.foldl readFrame j).flow.refunds ∧
    j.flow.shares ≤ (fs.foldl readFrame j).flow.shares := by
  induction fs generalizing j with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons f fs ih =>
    have h := ih (readFrame j f)
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) h.1, Nat.le_trans (Nat.le_add_right _ _) h.2⟩

def NoRepeat (a b : Journal) : Prop :=
    (a.last.row.refund = 0 → b.flow.cancelled = a.flow.cancelled →
      b.flow.refunds = a.flow.refunds ∧ b.last.row.refund = 0) ∧
    (a.last.row.ready = 0 → b.flow.filled = a.flow.filled →
      b.flow.shares = a.flow.shares ∧ b.last.row.ready = 0)

/-- Once an entitlement is drained, an arbitrary later prefix needs a new
    matching settlement before any further payout of that type. A fresh
    request or a settlement of the other type cannot authorize it. -/
theorem no_repeat {r : Record} (h : check r = true) (i d : Nat) :
    NoRepeat (journal r i) (journal r (i + d)) := by
  have hi := every_prefix h i
  have hj := every_prefix h (i + d)
  have mono :
      (journal r i).flow.refunds ≤ (journal r (i+d)).flow.refunds ∧
      (journal r i).flow.shares ≤ (journal r (i+d)).flow.shares := by
    unfold journal
    rw [List.take_add, List.foldl_append]
    exact increasing _ _
  simp only [Balanced] at hi hj
  unfold NoRepeat
  constructor <;> omega

private theorem failed_call {s : State} {a : Action} (hs : Safe s)
    (ha : supported s a = true) (h : (expected s a).success = false) :
    (expected s a).after = snapshot s ∧ (expected s a).call.logs = [] ∧
    ∃ selector, selector ≠ 0 ∧ (expected s a).call.output = .revert selector := by
  simp only [expected] at *
  rw [rollback h]
  cases hr : (transition s a).1 with
  | none => cases a <;> exact ⟨rfl, rfl, 0xf4d678b8, by decide, rfl⟩
  | some ret =>
    rw [hr] at h
    cases ret with
    | ok _ => contradiction
    | reject e =>
      have hn := known_revert hs ha hr
      cases a <;> exact ⟨rfl, rfl, revertCode e, hn, rfl⟩

private theorem rollback_at {s : State} {xs ys : List Frame} {f : Frame}
    (hs : Safe s) (h : replay s (xs ++ f :: ys) = true) (bad : f.success = false) :
    f.after = (xs.foldl readFrame (project s)).last ∧ f.call.logs = [] ∧
    ∃ selector, selector ≠ 0 ∧ f.call.output = .revert selector := by
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append, replay, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← h.1.2] at bad ⊢
    exact failed_call hs h.1.1 bad
  | cons g gs ih =>
    simp only [List.cons_append, replay, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.foldl_cons, ← h.1.2, project_step]
    exact ih (transition_safe hs g.action) h.2

/-- The actual return has a nonzero revert selector, there are no surviving logs, and all
    twelve getter values agree with the previous observed snapshot. -/
theorem observed_rollback {r : Record} (h : check r = true) {xs ys : List Frame} {f : Frame}
    (decomp : r.steps = xs ++ f :: ys) (bad : f.success = false) :
    f.after = (xs.foldl readFrame ⟨{}, r.initial⟩).last ∧ f.call.logs = [] ∧
    ∃ selector, selector ≠ 0 ∧ f.call.output = .revert selector := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, decomp] at h
  rw [h.1.1]
  exact rollback_at start_safe h.2 bad

end Vault.Custody
