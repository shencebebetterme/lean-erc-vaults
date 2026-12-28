import Vault.OZ.EpochState
import Vault.OZ.Execution

/-!
Typed replay for concrete EVM observations. A report records a native
return value (none for a revert) and the complete modeled post-state for
each call, including a reverted one.
-/
namespace Vault.OZ
namespace Replay
variable {σ ε : Type}

abbrev Step (σ ε : Type) := σ → ε → Option Nat × σ

def records (step : Step σ ε) (s : σ) : List ε → List (Option Nat × σ)
  | [] => []
  | e :: es =>
    let r := step s e
    r :: records step r.2 es

theorem length (step : Step σ ε) (s : σ) (es : List ε) :
    (records step s es).length = es.length := by
  induction es generalizing s <;> simp [records, *]

/-- Replaying the last state from a checked report gives the same state
    as executing the original commands, including when the trace is empty. -/
theorem final_eq {step : Step σ ε} {s : σ} {es : List ε}
    {rs : List (Option Nat × σ)} (h : records step s es = rs) :
    rs.foldl (fun _ r => r.2) s = es.foldl (fun q e => (step q e).2) s := by
  subst rs
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [records, List.foldl_cons]
    exact ih

def sync (c : Config) : Step Ledger (Action × Nat) :=
  fun s e => execute c s e.1 e.2

def views (c : Config) (p : Pool) (a s : Nat) : List (Option Nat) :=
  [checked c p .convertToShares a, checked c p .convertToAssets s,
   checked c p .previewDeposit a, checked c p .previewMint s,
   checked c p .previewWithdraw a, checked c p .previewRedeem s]

theorem preserve {step : Step σ ε} {s : σ} {es : List ε}
    {rs : List (Option Nat × σ)} (h : records step s es = rs)
    (P : σ → Prop) (init : P s)
    (keep : ∀ a e, P a → P (step a e).2) :
    ∀ r ∈ rs, P r.2 := by
  subst rs
  induction es generalizing s with
  | nil => simp [records]
  | cons e es ih =>
    rw [records]
    intro r hr
    rcases List.mem_cons.mp hr with h|h
    · subst r
      exact keep s e init
    · exact ih (keep s e init) r h

/-- These two aggregates bound every balance in the synchronous ledger. -/
def Fits (s : Ledger) : Prop := s.assets < limit ∧ s.pool.shares < limit

theorem step_fits {c : Config} {s t : Ledger} {op : Action} {x y : Nat}
    (hs : Fits s) (h : step c s op x = some (y,t)) : Fits t := by
  refine ⟨by rw [(step_conserves h).1]; exact hs.1, ?_⟩
  have hl := hs.2
  cases op <;> simp [step, enter, leave, guard, Option.bind_eq_some_iff] at h <;>
    grind [Ledger.pool]

theorem sync_report {c : Config} {s : Ledger} {es : List (Action × Nat)}
    {rs : List (Option Nat × Ledger)} (h : records (sync c) s es = rs) (hs : Fits s) :
    ∀ r ∈ rs, Fits r.2 ∧ r.2.assets = s.assets := by
  refine preserve h (fun q => Fits q ∧ q.assets = s.assets) ⟨hs,rfl⟩ ?_
  intro a e ha
  unfold sync execute
  split
  · exact ha
  next he => exact ⟨step_fits ha.1 he, (step_conserves he).1.trans ha.2⟩

theorem admin_report {s : Admin.State} {es : List Admin.Event}
    {rs : List (Option Nat × Admin.State)} (h : records Admin.execute s es = rs) (hs : s.Solvent) :
    ∀ r ∈ rs, r.2.Solvent ∧ r.2.cash = s.cash := by
  refine preserve h (fun q => q.Solvent ∧ q.cash = s.cash) ⟨hs,rfl⟩ ?_
  intro a e ha
  have ht := Admin.trace_safe a [e] ha.1
  exact ⟨ht.1,ht.2.trans ha.2⟩

theorem epoch_report {s : Epoch.State} {es : List Epoch.Event}
    {rs : List (Option Nat × Epoch.State)} (h : records Epoch.execute s es = rs) (hs : s.Safe) :
    ∀ r ∈ rs, r.2.Safe ∧ r.2.cash = s.cash := by
  refine preserve h (fun q => q.Safe ∧ q.cash = s.cash) ⟨hs,rfl⟩ ?_
  intro a e ha
  have ht := Epoch.trace_safe a [e] ha.1
  exact ⟨ht.1,ht.2.trans ha.2⟩

end Replay
end Vault.OZ
