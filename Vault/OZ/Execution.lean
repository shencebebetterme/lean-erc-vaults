import Vault.OZ.Quotes

namespace Vault.OZ

theorem gross_net_le (x b : Nat) : gross (net x b) b ≤ x :=
  (gross_le_iff x b _).mpr (Nat.le_refl _)

theorem net_gross (x b : Nat) : net (gross x b) b = x := by
  have lb := (gross_le_iff (gross x b) b x).mp (Nat.le_refl _)
  have ub := gross_net_le (gross x b) b
  have h : ceilDiv (x*b) 10000 ≤ ceilDiv (net (gross x b) b*b) 10000 :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ lb) _)
  change net (gross x b) b + _ ≤ x + _ at ub
  omega

/-- Single caller = receiver = owner. The fee recipient is a distinct external account.
    Other owners' aggregate shares stay fixed throughout these calls. -/
structure Ledger where
  wallet : Nat
  reserve : Nat
  treasury : Nat
  owned : Nat
  others : Nat
  deriving Repr, DecidableEq

def Ledger.pool (s : Ledger) : Pool := ⟨s.reserve, s.owned + s.others⟩
def Ledger.assets (s : Ledger) := s.wallet + s.reserve + s.treasury

inductive Action where
  | deposit | mint | withdraw | redeem | donate
  deriving Repr, DecidableEq

/-- Both deposit and mint collect feeOnTotal on the actual transfer. -/
def enter (c : Config) (s : Ledger) (a shares : Nat) : Option Ledger :=
  let fee := feeOnTotal a c.entryBps
  if a ≤ s.wallet ∧ s.pool.shares + shares < limit ∧ 10000+c.entryBps < limit then
    some { s with wallet := s.wallet-a, reserve := s.reserve+(a-fee),
                  treasury := s.treasury+fee, owned := s.owned+shares }
  else none

/-- Both exit paths transfer feeOnRaw on the assets actually sent to the receiver. -/
def leave (c : Config) (s : Ledger) (a shares : Nat) : Option Ledger :=
  let fee := feeOnRaw a c.exitBps
  if shares ≤ s.owned ∧ a+fee ≤ s.reserve then
    some { s with wallet := s.wallet+a, reserve := s.reserve-(a+fee),
                  treasury := s.treasury+fee, owned := s.owned-shares }
  else none

def step (c : Config) (s : Ledger) (op : Action) (x : Nat) : Option (Nat × Ledger) := do
  match op with
  | .deposit =>
    let shares ← checked c s.pool .previewDeposit x
    return (shares, ← enter c s x shares)
  | .mint =>
    let a ← checked c s.pool .previewMint x
    return (a, ← enter c s a x)
  | .withdraw =>
    let maxAssets ← checked c s.pool .previewRedeem s.owned
    guard (x ≤ maxAssets)
    let shares ← checked c s.pool .previewWithdraw x
    return (shares, ← leave c s x shares)
  | .redeem =>
    guard (x ≤ s.owned)
    let a ← checked c s.pool .previewRedeem x
    return (a, ← leave c s a x)
  | .donate =>
    guard (x ≤ s.wallet)
    return (x, { s with wallet := s.wallet-x, reserve := s.reserve+x })

theorem enter_conserves {c : Config} {s t : Ledger} {a shares : Nat}
    (h : enter c s a shares = some t) :
    t.assets = s.assets ∧ t.others = s.others ∧ t.owned = s.owned + shares ∧
      t.reserve = s.reserve + net a c.entryBps := by
  have he := fee_accounting a c.entryBps
  have ht := total_eq a c.entryBps
  simp [enter] at h
  obtain ⟨⟨_, _, _⟩, rfl⟩ := h
  simp [Ledger.assets]
  unfold feeOnTotal at *
  rw [up_eq _ _ _ (by omega)] at *
  omega

theorem leave_conserves {c : Config} {s t : Ledger} {a shares : Nat}
    (h : leave c s a shares = some t) :
    t.assets = s.assets ∧ t.others = s.others ∧ t.owned + shares = s.owned ∧
      t.reserve + gross a c.exitBps = s.reserve := by
  simp [leave] at h
  obtain ⟨⟨_, _⟩, rfl⟩ := h
  rw [← raw_eq]
  simp [Ledger.assets]
  omega

/-- For the four standard methods, a successful return equals the pre-call preview. -/
theorem returns_preview {c : Config} {s t : Ledger} {op : Action} {x y : Nat}
    (h : step c s op x = some (y,t)) :
    y = match op with
        | .deposit => spec c s.pool .previewDeposit x
        | .mint => spec c s.pool .previewMint x
        | .withdraw => spec c s.pool .previewWithdraw x
        | .redeem => spec c s.pool .previewRedeem x
        | .donate => x := by
  cases op <;> simp [step, Option.bind_eq_some_iff, guard, checked_iff] at h <;> grind

theorem step_conserves {c : Config} {s t : Ledger} {op : Action} {x y : Nat}
    (h : step c s op x = some (y,t)) : t.assets = s.assets ∧ t.others = s.others := by
  cases op <;> simp [step, Option.bind_eq_some_iff, guard] at h
  all_goals grind [→ enter_conserves, → leave_conserves, Ledger.assets]

/-- Reverting calls emit a null return value and preserve the pre-state. -/
def execute (c : Config) (s : Ledger) (op : Action) (x : Nat) : Option Nat × Ledger :=
  match step c s op x with
  | none => (none, s)
  | some (v,t) => (some v,t)

theorem trace_conserves (c : Config) (s : Ledger) (es : List (Action × Nat)) :
    (es.foldl (fun t (op,x) => (execute c t op x).2) s).assets = s.assets := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons, ih]
    unfold execute
    split
    · rfl
    next h => exact (step_conserves h).1

end Vault.OZ
