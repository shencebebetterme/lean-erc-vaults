import Vault.Cancel.Transitions

/-!
Read totals from accepted journal entries, independently of the vault's
positions. For each key, quantities use the original request unit, so the
proof never adds unrelated assets and shares.
-/
namespace Vault.Cancel

structure Totals where
  posted : Nat := 0
  filled : Nat := 0
  cancelled : Nat := 0
  claimed : Nat := 0
  returned : Nat := 0
  starts : Nat := 0
  /-- Cumulative input posted as of the last accepted cancellation, zero initially. -/
  watermark : Nat := 0
  deriving Repr, DecidableEq

/-- Requests and callbacks contribute their accepted input quantities.
    Withdrawals contribute the amount the checker actually returned. -/
def update (a : Totals) (cmd : Command) (result : Receipt) : Totals :=
  match result with
  | .reject _ => a
  | .ok n =>
    match cmd with
    | .request _ x => {a with posted := a.posted + x}
    | .cancel _ => {a with starts := a.starts + 1, watermark := a.posted}
    | .settle f c => {a with filled := a.filled + f, cancelled := a.cancelled + c}
    | .claim .. => {a with claimed := a.claimed + n}
    | .claimCancel .. => {a with returned := a.returned + n}

def record (k : Key) (entry : Frame) (a : Totals) : Totals :=
  match entry.event with
  | .setOperator .. => a
  | .act target cmd => if k = target then update a cmd entry.receipt else a

def totals (k : Key) (t : Trace) := t.newest.foldr (record k) {}

/-- Partitioned input, two separate debts, and a cancellation prerequisite.
    Caps apply only to live balances. Historical sums can exceed uint128. -/
def Safe (r : Row) (a : Totals) : Prop :=
  a.posted = r.pending + a.filled + a.cancelled ∧
  a.filled = r.ready + a.claimed ∧
  a.cancelled = r.refund + a.returned ∧
  a.cancelled ≤ a.watermark ∧ a.watermark ≤ a.posted ∧
  (r.locked = true ↔ a.filled + a.cancelled < a.watermark) ∧
  (r.locked = true → a.watermark = a.posted ∧ r.pending > 0) ∧
  (a.starts = 0 → r.locked = false ∧ a.cancelled = 0) ∧
  r.pending < limit ∧ r.ready < limit ∧ r.refund < limit

theorem move_safe {r : Row} {a : Totals} (h : Safe r a) (cmd : Command) :
    Safe (move r cmd).2 (update a cmd (move r cmd).1) := by
  cases cmd <;> simp only [move]
  all_goals
    repeat' split
    all_goals simp only [update, Safe, Bool.and_eq_true, decide_eq_true_eq] at *
    all_goals grind

theorem step_safe {k : Key} {t : Trace}
    (h : Safe (t.book.get k) (totals k t)) (e : Event) :
    Safe ((step t e).book.get k) (totals k (step t e)) := by
  simp only [totals, step, List.foldr_cons, record]
  cases e with
  | setOperator c o en =>
    simp only [execute]
    split <;> exact h
  | act target cmd =>
    simp only
    by_cases same : k = target
    · subst target
      simp only [ite_true]
      by_cases ok : t.book.allowed k cmd = true
      · have eq := act_row ok
        simpa only [← eq, totals] using move_safe h cmd
      · simp only [execute, ite_eq_right ok, update]
        exact h
    · rw [ite_eq_right same, isolation _ _ _ _ same]
      exact h

theorem continue_safe (k : Key) (t : Trace) (es : List Event)
    (h : Safe (t.book.get k) (totals k t)) :
    Safe ((es.foldl step t).book.get k) (totals k (es.foldl step t)) := by
  induction es generalizing t with
  | nil => exact h
  | cons e es ih => exact ih _ (step_safe h e)

theorem trace_safe (k : Key) (es : List Event) :
    Safe ((replay es).book.get k) (totals k (replay es)) :=
  continue_safe k {} es (by simp [Book.get, totals, Safe, limit])

theorem accounted (k : Key) (es : List Event) :
    let a := totals k (replay es)
    let r := (replay es).book.get k
    a.posted = r.pending + r.ready + r.refund + a.claimed + a.returned := by
  have h := trace_safe k es
  simp only [Safe] at h
  dsimp only
  omega

theorem disjoint_bounds (k : Key) (es : List Event) :
    let a := totals k (replay es)
    a.claimed ≤ a.filled ∧ a.returned ≤ a.cancelled ∧
      a.claimed + a.returned ≤ a.posted := by
  have h := trace_safe k es
  simp only [Safe] at h
  dsimp only
  omega

/-- The lock tracks the unprocessed part of the last accepted cancellation.
    Interleaved claims and other accounts cannot prematurely release it. -/
theorem cancellation_window (k : Key) (es : List Event) :
    let a := totals k (replay es)
    let r := (replay es).book.get k
    (r.locked = true ↔ a.filled + a.cancelled < a.watermark) ∧
      (r.locked = true → a.posted = a.watermark ∧
        r.pending = a.watermark - (a.filled + a.cancelled)) ∧
      a.returned ≤ a.watermark := by
  have h := trace_safe k es
  simp only [Safe] at h
  dsimp only
  grind

theorem refund_requires_cancel (k : Key) (es : List Event) :
    let a := totals k (replay es)
    0 < a.returned → 0 < a.starts ∧ 0 < a.cancelled := by
  have h := trace_safe k es
  simp only [Safe] at h
  dsimp only
  omega

end Vault.Cancel
