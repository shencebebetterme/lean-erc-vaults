import Vault.Accrual.Abi
import Vault.Multi.Abi
import Vault.Cancel.History
import Vault.OZ.Replay
import Vault.OZ.EpochLifecycle
import Vault.OZ.Rate
import Vault.OZ.Correspondence
import Vault.OZ.EpochLimits
import Vault.OZ.AdminState
import Vault.OZ.Execution
import Vault.Async
import Vault.Custody.History

namespace Vault.Async

theorem aggregate_zero (b : Book) (c x : Nat) (hx : 0 < x) :
    ∃ b', step 0 b (.request c x) = some b' ∧
      (b'.get c).pending = (b.get c).pending + x ∧ (b'.get c).ready = (b.get c).ready := by
  refine ⟨b.put ((b.get c).add x), by simp [step, hx], ?_⟩
  have h := read_after_write b ((b.get c).add x)
  simp only [Row.add, owner] at h ⊢
  rw [h]
  exact ⟨rfl, rfl⟩

theorem claim_consumes {b b' : Book} {id c x : Nat}
    (h : step id b (.claim c x) = some b') :
    0 < x ∧ x ≤ (b.get c).ready ∧ (b'.get c).ready + x = (b.get c).ready ∧
    (b'.get c).claimed = (b.get c).claimed + x := by
  simp [step] at h
  obtain ⟨⟨hx, hr⟩, rfl⟩ := h
  have hh := read_after_write b ((b.get c).take x)
  simp only [Row.take, owner] at hh ⊢
  rw [hh]
  exact ⟨hx, hr, Nat.sub_add_cancel hr, rfl⟩

theorem no_skip (b : Book) (id c x : Nat) (h : (b.get c).ready = 0) :
    step id b (.claim c x) = none := by
  simp [step, h]; omega

theorem no_double_claim {b b' : Book} {id c : Nat}
    (h : step id b (.claim c (b.get c).ready) = some b') (x : Nat) :
    step id b' (.claim c x) = none :=
  no_skip _ _ _ _ (by have := claim_consumes h; omega)

/-- The same atomic fill and exact fraction apply to *every* existing row. -/
theorem pro_rata {id n d : Nat} (hi : id ≠ 0) {b b' : Book} {target : Option Nat}
    (h : step id b (.fill target n d) = some b') :
    target = none ∧ 0 < n ∧ n ≤ d ∧ b'.rows = b.rows.map (·.release n d) ∧
    ∀ r ∈ b.rows, ((r.release n d).ready - r.ready)*d = r.pending*n := by
  cases target with
  | some c => simp [step, hi] at h
  | none =>
    simp [step, hi, selected] at h
    obtain ⟨⟨hn, hd, _, exactDiv⟩, rfl⟩ := h
    refine ⟨rfl, hn, hd, rfl, ?_⟩
    intro r hr
    have hm := Nat.div_add_mod (r.pending*n) d
    rw [exactDiv r hr, Nat.add_zero, Nat.mul_comm d] at hm
    simpa [Row.release] using hm

/-- Cumulative floor pricing prevents rounding again on each small claim. -/
def paid (rate : Pool) (r : Row) := rate.toShares r.claimed

theorem payout {b b' : Book} {id c x : Nat} (rate : Pool)
    (h : step id b (.claim c x) = some b') :
    paid rate (b.get c) + (paid rate (b'.get c) - paid rate (b.get c)) =
      rate.toShares ((b.get c).claimed + x) := by
  unfold paid
  rw [(claim_consumes h).2.2.2]
  exact Nat.add_sub_of_le (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega)))

theorem common_rate (rate : Pool) (r : Row) :
    paid rate r * (rate.assets+1) ≤ r.claimed * (rate.shares+1) ∧
    r.claimed * (rate.shares+1) < (paid rate r + 1) * (rate.assets+1) :=
  floor_bounds _ _ (Nat.succ_pos _)

end Vault.Async
