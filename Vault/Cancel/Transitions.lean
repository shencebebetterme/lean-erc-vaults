import Vault.Cancel.Ledger

namespace Vault.Cancel

@[simp] theorem get_put (s : Book) (k : Key) (r : Row) : (s.put k r).get k = r := by
  simp [Book.get, Book.put]

private theorem filter_lookup (xs : List (Key × Row)) (k t : Key) (h : t ≠ k) :
    (xs.filter fun p => p.1 != k).lookup t = xs.lookup t := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    by_cases e : a = k
    · subst a
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, ih]
    · simp [List.lookup_cons, e, ih]

theorem get_other (s : Book) (k t : Key) (r : Row) (h : t ≠ k) :
    (s.put k r).get t = s.get t := by
  simp [Book.put, Book.get, List.lookup_cons, beq_eq_false_iff_ne.mpr h, filter_lookup s.rows k t h]

/-- Approval/revocation is effective immediately, in both directions. -/
theorem set_effect (s : Book) (c o : Nat) (en : Bool) (h : c ≠ o) :
    (execute s (.setOperator c o en)).2.authorized c o = en := by
  cases en <;> simp [execute, h, Book.authorized]

theorem set_other (s : Book) (c o a b : Nat) (en : Bool) (h : (a,b) ≠ (c,o)) :
    (execute s (.setOperator c o en)).2.authorized a b = s.authorized a b := by
  by_cases self : c = o
  · simp [execute, self]
  · cases en <;> simp [execute, self, Book.authorized] <;> grind

theorem rejected {e : Event} {s : Book} {err : Fault}
    (h : (execute s e).1 = .reject err) : (execute s e).2 = s := by
  cases e <;> simp only [execute] at * <;> split at h <;> simp_all
  split at h <;> simp_all

theorem authorized {k : Key} {s : Book} {cmd : Command} {caller n : Nat}
    (who : cmd.caller = some caller) (h : (execute s (.act k cmd)).1 = .ok n) :
    k.controller = caller ∨ (k.controller, caller) ∈ s.approvals := by
  simp only [execute] at h
  split at h
  · rename_i grant
    simpa [Book.allowed, who, Book.authorized, List.contains_iff_mem] using grant
  · contradiction

/-- Other controllers, and the opposite flow for this controller, are independent. -/
theorem isolation (s : Book) (cmd : Command) (k t : Key) (h : t ≠ k) :
    (execute s (.act k cmd)).2.get t = s.get t := by
  simp only [execute]
  split
  · split
    · exact get_other _ _ _ _ h
    · rfl
  · rfl

theorem move_reject {r : Row} {cmd : Command} {err : Fault} {r' : Row}
    (h : move r cmd = (.reject err, r')) : r' = r := by
  cases cmd <;> simp only [move] at h <;> grind

theorem act_row {s : Book} {k : Key} {cmd : Command} (ok : s.allowed k cmd = true) :
    ((execute s (.act k cmd)).1, (execute s (.act k cmd)).2.get k) =
      move (s.get k) cmd := by
  simp only [execute, ok, ite_true]
  cases he : move (s.get k) cmd with
  | mk ret r =>
    cases ret with
    | ok n => simp
    | reject err => rw [move_reject he]

theorem pending_blocks (r : Row) (sender n : Nat) (h : r.locked = true) :
    (move r (.request sender n)).1 ≠ .ok 0 ∧
    (move r (.request sender n)).2 = r := by
  simp [move, h]
  split <;> simp

theorem begin_cancel (r : Row) (sender : Nat) :
    move r (.cancel sender) = (.ok 0, {r with locked := true}) ↔
      r.pending > 0 ∧ r.locked = false := by
  simp only [move]
  grind

/-- Full settlement unlocks a pending cancellation even when all input filled normally. -/
theorem settle_result {r u : Row} {f c n : Nat}
    (ok : move r (.settle f c) = (.ok n, u)) :
    n = 0 ∧ f + c ≤ r.pending ∧ (0 < c → r.locked = true) ∧
    u.pending + f + c = r.pending ∧ u.ready = r.ready + f ∧
    u.refund = r.refund + c ∧ (u.locked = true ↔ r.locked = true ∧ f + c < r.pending) := by
  simp only [move] at ok
  repeat' split at ok
  all_goals grind

theorem claim_cancel (r : Row) (caller receiver : Nat) :
    move r (.claimCancel caller receiver) = (.ok r.refund, {r with refund := 0}) := rfl

theorem drained (r : Row) (a b u v : Nat) :
    (move (move r (.claimCancel a b)).2 (.claimCancel u v)).1 = .ok 0 := rfl

end Vault.Cancel
