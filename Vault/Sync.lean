import Std

namespace Vault

def ceilDiv (n d : Nat) := (n + (d - 1)) / d

theorem ceil_le {n d k : Nat} (hd : 0 < d) : ceilDiv n d ≤ k ↔ n ≤ k*d := by
  rw [ceilDiv, Nat.div_le_iff_le_mul hd]
  omega

theorem floor_bounds (n d : Nat) (hd : 0 < d) :
    n/d*d ≤ n ∧ n < (n/d+1)*d :=
  ⟨Nat.div_mul_le_self n d, (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)⟩

theorem ceil_bounds (n d : Nat) (hd : 0 < d) :
    n ≤ ceilDiv n d*d ∧ ceilDiv n d*d < n+d := by
  refine ⟨(ceil_le hd).mp (Nat.le_refl _), ?_⟩
  unfold ceilDiv
  have := Nat.div_mul_le_self (n + (d-1)) d
  omega

/-- Virtual asset and share at offset zero. -/
structure Pool where
  assets : Nat
  shares : Nat

def Pool.toShares (p : Pool) (a : Nat) := a * (p.shares+1) / (p.assets+1)
def Pool.toAssets (p : Pool) (s : Nat) := s * (p.assets+1) / (p.shares+1)

/-- Fee is measured in basis points of the net amount. -/
def net (gross bps : Nat) := gross * 10000 / (10000+bps)
def gross (base bps : Nat) := base + ceilDiv (base * bps) 10000

theorem fee_accounting (a b : Nat) :
    net a b + ceilDiv (a*b) (10000+b) = a := by
  have h := floor_bounds (a*10000) (10000+b) (by omega)
  have g := ceil_bounds (a*b) (10000+b) (by omega)
  unfold net
  rw [Nat.add_mul, Nat.one_mul] at h
  have aux (x y : Nat) (h : x*(10000+b) < (y+1)*(10000+b)) : x ≤ y := by
    apply Nat.le_of_not_gt
    intro he
    exact Nat.not_le_of_gt h (Nat.mul_le_mul_right _ he)
  apply Nat.le_antisymm <;> apply aux <;>
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add a] <;> omega

theorem net_mono (a : Nat) {b c : Nat} (h : b ≤ c) : net a c ≤ net a b :=
  Nat.div_le_div_left (Nat.add_le_add_left h _) (by omega)

theorem gross_mono (a : Nat) {b c : Nat} (h : b ≤ c) : gross a b ≤ gross a c :=
  Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left a h) _)) _

def deposit (p : Pool) (a bps : Nat) := p.toShares (net a bps)
def mint (p : Pool) (s bps : Nat) := gross (ceilDiv (s*(p.assets+1)) (p.shares+1)) bps
def withdraw (p : Pool) (a bps : Nat) := ceilDiv (gross a bps * (p.shares+1)) (p.assets+1)
def redeem (p : Pool) (s bps : Nat) := net (p.toAssets s) bps

/-- Same state, successful calls, executed fees bounded by preview fees. -/
theorem preview_bounds (p : Pool) (a s : Nat) {actual preview : Nat} (h : actual ≤ preview) :
    deposit p a preview ≤ deposit p a actual ∧ mint p s actual ≤ mint p s preview ∧
    withdraw p a actual ≤ withdraw p a preview ∧ redeem p s preview ≤ redeem p s actual := by
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right _ (net_mono a h)), gross_mono _ h,
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (gross_mono a h)) _),
    net_mono _ h⟩

theorem roundtrip (p : Pool) (a entry exitFee : Nat) :
    redeem p (deposit p a entry) exitFee ≤ a := by
  have hn (x b : Nat) : net x b ≤ x := by
    have := fee_accounting x b
    omega
  apply Nat.le_trans (hn _ _)
  apply Nat.le_trans _ (hn a entry)
  unfold Pool.toAssets deposit Pool.toShares
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.shares)
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

end Vault
