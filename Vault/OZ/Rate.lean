import Vault.OZ.Execution

namespace Vault.OZ

/-- Include the same virtual assets and shares as the two conversion functions. -/
def principal (s : Ledger) := s.reserve + 1
def units (c : Config) (s : Ledger) := s.pool.shares + 10^c.offset

theorem units_pos (c : Config) (s : Ledger) : 0 < units c s := by
  have : 0 < 10^c.offset := Nat.pow_pos (by decide)
  unfold units
  omega

def RateLE (c : Config) (s t : Ledger) :=
  principal s * units c t ≤ principal t * units c s

theorem rate_trans {c : Config} {s t u : Ledger}
    (a : RateLE c s t) (b : RateLE c t u) : RateLE c s u := by
  unfold RateLE at *
  apply Nat.le_of_mul_le_mul_right _ (units_pos c t)
  calc
    _ = principal s * units c t * units c u := by ac_rfl
    _ ≤ principal t * units c s * units c u := Nat.mul_le_mul_right _ a
    _ = principal t * units c u * units c s := by ac_rfl
    _ ≤ principal u * units c t * units c s := Nat.mul_le_mul_right _ b
    _ = _ := by ac_rfl

theorem enter_rate {c : Config} {s t : Ledger} {a q : Nat}
    (he : enter c s a q = some t)
    (price : q * principal s ≤ net a c.entryBps * units c s) : RateLE c s t := by
  obtain ⟨_, ho, hq, hr⟩ := enter_conserves he
  have hs : units c t = units c s + q := by simp [units, Ledger.pool, hq, ho]; omega
  have ha : principal t = principal s + net a c.entryBps := by simp [principal, hr]; omega
  unfold RateLE
  rw [hs, ha, Nat.mul_add, Nat.add_mul, Nat.mul_comm (principal s) q]
  omega

theorem leave_rate {c : Config} {s t : Ledger} {a q : Nat}
    (he : leave c s a q = some t)
    (price : gross a c.exitBps * units c s ≤ q * principal s) : RateLE c s t := by
  obtain ⟨_, ho, hq, hr⟩ := leave_conserves he
  have hs : units c t + q = units c s := by simp [units, Ledger.pool, ho]; omega
  have ha : principal t + gross a c.exitBps = principal s := by unfold principal; omega
  have lhs := congrArg (principal s * ·) hs
  have rhs := congrArg (· * units c s) ha
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm (principal s) q] at lhs rhs
  unfold RateLE
  omega

/-- The realized exit fee can be smaller than the preview's deduction.
    gross_net_le suffices for monotonicity even in that case. -/
theorem step_rate {c : Config} {s t : Ledger} {op : Action} {x y : Nat}
    (h : step c s op x = some (y,t)) : RateLE c s t := by
  have hv := returns_preview h
  cases op
  · simp [step, Option.bind_eq_some_iff] at h
    apply enter_rate (a := x) (q := y) (by grind)
    simp only [spec, deposit, Pool.toShares, adjusted_shares] at hv
    rw [hv]
    exact Nat.div_mul_le_self ..
  · simp [step, Option.bind_eq_some_iff] at h
    apply enter_rate (a := y) (q := x) (by grind)
    simp only [spec, mint, adjusted_shares] at hv
    rw [hv, net_gross]
    exact (ceil_bounds _ _ (units_pos c s)).1
  · simp [step, guard, Option.bind_eq_some_iff] at h
    apply leave_rate (a := x) (q := y) (by grind)
    simp only [spec, withdraw, adjusted_shares] at hv
    rw [hv]
    exact (ceil_bounds _ _ (Nat.succ_pos s.reserve)).1
  · simp [step, guard, Option.bind_eq_some_iff] at h
    apply leave_rate (a := y) (q := x) (by grind)
    simp only [spec, redeem, Pool.toAssets, adjusted_shares] at hv
    rw [hv]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (gross_net_le _ _)) (Nat.div_mul_le_self ..)
  · simp [step, guard, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    apply Nat.mul_le_mul_right
    simp [principal]

theorem treasury_mono {c : Config} {s t : Ledger} {op : Action} {x y : Nat}
    (h : step c s op x = some (y,t)) : s.treasury ≤ t.treasury := by
  cases op <;> simp [step, guard, Option.bind_eq_some_iff, enter, leave] at h <;> grind

def finalState (c : Config) (s : Ledger) (es : List (Action × Nat)) :=
  es.foldl (fun t (op,x) => (execute c t op x).2) s

theorem trace_rate (c : Config) (s : Ledger) (es : List (Action × Nat)) :
    let t := finalState c s es
    RateLE c s t ∧ s.treasury ≤ t.treasury ∧ t.others = s.others := by
  unfold finalState
  induction es generalizing s with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
  | cons e es ih =>
    obtain ⟨op,x⟩ := e
    simp only [List.foldl_cons]
    unfold execute
    split
    · exact ih s
    next v t h =>
      obtain ⟨ha,hb,hc⟩ := ih t
      exact ⟨rate_trans (step_rate h) ha, Nat.le_trans (treasury_mono h) hb,
        hc.trans (step_conserves h).2⟩

/-- A closed history with no external flows and fixed fees cannot increase
    the caller's wallet if the caller kept at least their initial shares. -/
theorem closed_wallet (c : Config) (s : Ledger) (es : List (Action × Nat)) :
    let t := finalState c s es
    s.owned ≤ t.owned → t.wallet ≤ s.wallet := by
  intro t h
  obtain ⟨hr,hf,ho⟩ := trace_rate c s es
  change RateLE c s t at hr
  change s.treasury ≤ t.treasury at hf
  change t.others = s.others at ho
  change s.owned ≤ t.owned at h
  have hc : t.assets = s.assets := trace_conserves c s es
  have hu : units c s ≤ units c t := by
    simp [units, Ledger.pool, ho, h]
  have ha : principal s ≤ principal t := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left (principal s) hu) hr) (units_pos c s)
  change t.wallet ≤ s.wallet
  unfold principal at ha
  unfold Ledger.assets at hc
  omega

end Vault.OZ
