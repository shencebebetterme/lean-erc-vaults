import Vault.Sync

/-! Policy for a fixed-supply interval. All amounts are raw underlying units.
The high-water mark is measured after management and before performance fees. -/
namespace Vault.Accrual

structure Rates where
  interest : Nat
  management : Nat
  performance : Nat
  deriving DecidableEq, Repr

structure Tick where
  time : Nat
  loss : Nat
  deriving DecidableEq, Repr

structure Book where
  time : Nat
  assets : Nat
  mark : Nat
  income : Nat
  losses : Nat
  management : Nat
  performance : Nat
  deriving DecidableEq, Repr

def start (time assets : Nat) : Book := ⟨time, assets, assets, 0, 0, 0, 0⟩

def annual (assets bps elapsed : Nat) := assets * bps * elapsed / 315360000000

theorem annual_floor (assets bps elapsed : Nat) :
    annual assets bps elapsed * 315360000000 ≤ assets * bps * elapsed ∧
    assets * bps * elapsed < (annual assets bps elapsed + 1) * 315360000000 :=
  floor_bounds _ _ (by decide)

def gain (r : Rates) (b : Book) (t : Tick) :=
  annual b.assets r.interest (t.time - b.time)

def available (r : Rates) (b : Book) (t : Tick) :=
  b.assets + gain r b t - t.loss

def charge (r : Rates) (b : Book) (t : Tick) :=
  min (available r b t) (annual b.assets r.management (t.time - b.time))

def value (r : Rates) (b : Book) (t : Tick) :=
  available r b t - charge r b t

def excess (r : Rates) (b : Book) (t : Tick) :=
  value r b t - b.mark

def incentive (r : Rates) (b : Book) (t : Tick) :=
  excess r b t * r.performance / 10000

theorem incentive_floor (r : Rates) (b : Book) (t : Tick) :
    incentive r b t * 10000 ≤ excess r b t * r.performance ∧
    excess r b t * r.performance < (incentive r b t + 1) * 10000 :=
  floor_bounds _ _ (by decide)

theorem incentive_le {r : Rates} (hr : r.performance ≤ 10000) (b : Book) (t : Tick) :
    incentive r b t ≤ excess r b t := by
  have h := Nat.mul_le_mul_left (excess r b t) hr
  have := incentive_floor r b t
  omega

theorem recovery_free (r : Rates) (b : Book) (t : Tick) (h : value r b t ≤ b.mark) :
    incentive r b t = 0 := by
  simp [incentive, excess, Nat.sub_eq_zero_of_le h]

def settle (r : Rates) (b : Book) (t : Tick) : Book :=
  ⟨t.time, value r b t - incentive r b t, max b.mark (value r b t),
   b.income + gain r b t, b.losses + t.loss,
   b.management + charge r b t, b.performance + incentive r b t⟩

/-- Reject stale checkpoints, uncovered losses and out-of-profile balances. -/
def valid (r : Rates) (b : Book) (t : Tick) : Bool :=
  decide (b.time < t.time ∧ t.loss ≤ b.assets + gain r b t ∧
    b.assets + gain r b t < 2^128 ∧ b.income + gain r b t < 2^128)

abbrev Frame := Bool × Book

def step (r : Rates) (b : Book) (t : Tick) : Frame :=
  if valid r b t then (true, settle r b t) else (false, b)

theorem stale (r : Rates) (b : Book) (t : Tick) (h : t.time ≤ b.time) :
    step r b t = (false, b) := by
  simp [step, valid, Nat.not_lt.mpr h]

theorem monotone (r : Rates) (b : Book) (t : Tick) :
    b.time ≤ (step r b t).2.time ∧ b.mark ≤ (step r b t).2.mark ∧
    b.management ≤ (step r b t).2.management ∧
    b.performance ≤ (step r b t).2.performance := by
  unfold step
  split
  · rename_i h
    simp [valid] at h
    simp [settle, Nat.le_of_lt h.1, Nat.le_max_left]
  · simp

def Balanced (a : Nat) (b : Book) : Prop :=
  b.assets + b.losses + b.management + b.performance = a + b.income ∧ b.assets ≤ b.mark

theorem conserved {r : Rates} (hr : r.performance ≤ 10000)
    {a : Nat} {b : Book} (h : Balanced a b) (t : Tick) :
    Balanced a (step r b t).2 := by
  unfold step
  split
  · rename_i hv
    simp [valid] at hv
    have hc : charge r b t ≤ available r b t := Nat.min_le_left _ _
    have hi := incentive_le hr b t
    unfold excess at hi
    have hv' : value r b t + charge r b t = available r b t := Nat.sub_add_cancel hc
    have ha : available r b t + t.loss = b.assets + gain r b t := Nat.sub_add_cancel hv.2.1
    simp only [Balanced, settle] at h ⊢
    omega
  · exact h

def replay (r : Rates) (b : Book) : List Tick → List Frame
  | [] => []
  | t :: ts => step r b t :: replay r (step r b t).2 ts

theorem every_frame {r : Rates} (hr : r.performance ≤ 10000)
    {a : Nat} {b : Book} (h : Balanced a b) (ts : List Tick) :
    ∀ f ∈ replay r b ts, Balanced a f.2 := by
  induction ts generalizing b with
  | nil => simp [replay]
  | cons t ts ih =>
    have hs := conserved hr h t
    simpa only [replay, List.forall_mem_cons] using And.intro hs (ih hs)

def finish (r : Rates) (b : Book) (ts : List Tick) :=
  ts.foldl (fun s t => (step r s t).2) b

theorem clock (r : Rates) (b : Book) (ts : List Tick) :
    b.time ≤ (finish r b ts).time := by
  induction ts generalizing b with
  | nil => exact Nat.le_refl _
  | cons t ts ih => exact Nat.le_trans (monotone r b t).1 (ih _)

/-- Changing the loss or inserting other calls cannot reopen an accepted interval. -/
theorem no_repeat_time (r : Rates) (b : Book) (t retry : Tick) (ts : List Tick)
    (h : (step r b t).1 = true) (ht : retry.time ≤ t.time) :
    let last := finish r (step r b t).2 ts
    step r last retry = (false, last) := by
  apply stale
  have he : (step r b t).2.time = t.time := by
    unfold step at h ⊢
    split <;> simp_all [settle]
  exact Nat.le_trans ht (he ▸ clock r (step r b t).2 ts)

theorem no_repeat (r : Rates) (b : Book) (t : Tick) (ts : List Tick)
    (h : (step r b t).1 = true) :
    let last := finish r (step r b t).2 ts
    step r last t = (false, last) :=
  no_repeat_time r b t t ts h (Nat.le_refl _)

/-- Sum the bases actually subject to performance fees, excluding reverted calls. -/
def assessed (r : Rates) (b : Book) : List Tick → Nat
  | [] => 0
  | t :: ts => (if (step r b t).1 then excess r b t else 0) +
      assessed r (step r b t).2 ts

theorem unique_basis (r : Rates) (b : Book) (ts : List Tick) :
    b.mark + assessed r b ts = (finish r b ts).mark := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih =>
    change b.mark + assessed r b (t :: ts) = (finish r (step r b t).2 ts).mark
    rw [assessed, ← ih]
    unfold step
    split <;> simp [settle, excess] <;> omega

/-- Per-checkpoint flooring never makes the aggregate fee larger than
charging once on the whole increase in the high-water mark. -/
theorem aggregate_cap (r : Rates) (b : Book) (ts : List Tick) :
    (finish r b ts).performance - b.performance ≤
      ((finish r b ts).mark - b.mark) * r.performance / 10000 := by
  have aux (s : Book) (xs : List Tick) :
      (finish r s xs).performance * 10000 ≤ s.performance * 10000 +
        assessed r s xs * r.performance := by
    induction xs generalizing s with
    | nil => simp [finish, assessed]
    | cons t ts ih =>
      have one : (step r s t).2.performance * 10000 ≤ s.performance * 10000 +
          (if (step r s t).1 then excess r s t else 0) * r.performance := by
        unfold step
        split
        · simpa [settle, Nat.add_mul] using
            Nat.add_le_add_left (incentive_floor r s t).1 (s.performance * 10000)
        · simp
      rw [assessed, Nat.add_mul _ _ r.performance]
      exact Nat.le_trans (ih (step r s t).2)
        (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right one _)
  have h := aux b ts
  rw [← unique_basis, Nat.add_sub_cancel_left, Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add, Nat.add_comm]
  exact h

/-- Every emitted ledger is the result of replaying a prefix, including reverts. -/
theorem frame_prefix (r : Rates) (b : Book) (ts : List Tick) (f : Frame)
    (hf : f ∈ replay r b ts) :
    ∃ xs ys, ts = xs ++ ys ∧ f.2 = finish r b xs := by
  induction ts generalizing b with
  | nil => simp [replay] at hf
  | cons t ts ih =>
    rw [replay, List.mem_cons] at hf
    rcases hf with rfl | h
    · exact ⟨[t], ts, rfl, rfl⟩
    obtain ⟨xs, ys, hts, hfinish⟩ := ih _ h
    exact ⟨t :: xs, ys, by rw [hts, List.cons_append], hfinish⟩

/-- A getter snapshot from the fixed-supply fixture. -/
abbrev Reading := Frame × Nat × Nat

def readings (r : Rates) (time capital : Nat) (ts : List Tick) : List Reading :=
  (replay r (start time capital) ts).map fun f =>
    (f, capital, f.2.management + f.2.performance)

def Accounted (r : Rates) (capital : Nat) (row : Reading) : Prop :=
  let b := row.1.2
  Balanced capital b ∧ row.2.1 = capital ∧ row.2.2 = b.management + b.performance ∧
  b.assets + b.losses + row.2.2 = capital + b.income ∧
  b.performance ≤ (b.mark - capital) * r.performance / 10000

/-- The fee bound and conservation apply to every snapshot, not just the last one. -/
theorem every_reading {r : Rates} (hr : r.performance ≤ 10000)
    (time capital : Nat) (ts : List Tick) :
    ∀ row ∈ readings r time capital ts, Accounted r capital row := by
  intro row h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
  have hb := every_frame hr (a := capital) (b := start time capital)
    (by simp [Balanced, start]) ts f hf
  refine ⟨hb, rfl, rfl, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using hb.1
  · obtain ⟨xs, _, _, hf'⟩ := frame_prefix r (start time capital) ts f hf
    change f.2.performance ≤ (f.2.mark - capital) * r.performance / 10000
    rw [hf']
    exact aggregate_cap r (start time capital) xs

end Vault.Accrual
