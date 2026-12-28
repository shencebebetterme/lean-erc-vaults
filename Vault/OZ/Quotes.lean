import Vault.Sync

/-!
A source-level model of ERC4626 and the ERC4626Fees example from OZ Contracts
v5.7.0. The two mulDiv modes assume the specification of full-precision integer
division. Solidity input and intermediate widths are checked separately.
-/

namespace Vault.OZ

structure Config where
  offset : Nat
  entryBps : Nat
  exitBps : Nat
  deriving Repr, DecidableEq

inductive Method where
  | convertToShares | convertToAssets | previewDeposit | previewMint | previewWithdraw | previewRedeem
  deriving Repr, DecidableEq

/-- Math.mulDiv(x,y,d,Ceil) adds a unit iff the full product has a remainder. -/
def up (x y d : Nat) := x*y/d + (if x*y%d = 0 then 0 else 1)

theorem up_eq (x y d : Nat) (hd : 0 < d) : up x y d = ceilDiv (x*y) d := by
  have ht := Nat.div_add_mod (x*y) d
  rw [Nat.mul_comm d] at ht
  have hr := Nat.mod_lt (x*y) hd
  unfold up ceilDiv
  symm
  split <;> apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul, Nat.one_mul, Nat.zero_mul] <;> omega

def feeOnTotal (x b : Nat) := up x b (10000+b)
def feeOnRaw (x b : Nat) := up x b 10000

theorem total_eq (x b : Nat) : x - feeOnTotal x b = net x b := by
  unfold feeOnTotal
  rw [up_eq _ _ _ (by omega)]
  have := fee_accounting x b
  omega

theorem raw_eq (x b : Nat) : x + feeOnRaw x b = gross x b := by
  unfold feeOnRaw gross
  rw [up_eq _ _ _ (by decide)]

/-- Direct transcription of the two conversions and four preview overrides. -/
def source (c : Config) (p : Pool) (m : Method) (x : Nat) : Nat :=
  let a := p.assets + 1
  let s := p.shares + 10^c.offset
  match m with
  | .convertToShares => x*s/a
  | .convertToAssets => x*a/s
  | .previewDeposit => (x - feeOnTotal x c.entryBps)*s/a
  | .previewMint =>
    let base := up x a s
    base + feeOnRaw base c.entryBps
  | .previewWithdraw => up (x + feeOnRaw x c.exitBps) s a
  | .previewRedeem =>
    let base := x*a/s
    base - feeOnTotal base c.exitBps

/-- Reuse the offset-zero model by accounting for the extra virtual shares. -/
def adjusted (c : Config) (p : Pool) : Pool :=
  ⟨p.assets, p.shares + 10^c.offset - 1⟩

theorem adjusted_shares (c : Config) (p : Pool) :
    (adjusted c p).shares + 1 = p.shares + 10^c.offset := by
  have : 0 < 10^c.offset := Nat.pow_pos (by decide)
  unfold adjusted
  simp only
  omega

def spec (c : Config) (p : Pool) (m : Method) (x : Nat) : Nat :=
  let v := adjusted c p
  match m with
  | .convertToShares => v.toShares x
  | .convertToAssets => v.toAssets x
  | .previewDeposit => deposit v x c.entryBps
  | .previewMint => mint v x c.entryBps
  | .previewWithdraw => withdraw v x c.exitBps
  | .previewRedeem => redeem v x c.exitBps

theorem source_eq_spec (c : Config) (p : Pool) (m : Method) (x : Nat) :
    source c p m x = spec c p m x := by
  have hs : 0 < p.shares + 10^c.offset := by
    have : 0 < 10^c.offset := Nat.pow_pos (by decide)
    omega
  have ha : (adjusted c p).assets = p.assets := rfl
  cases m <;> simp [source, spec, deposit, mint, withdraw, redeem,
    Pool.toShares, Pool.toAssets, ha, adjusted_shares, total_eq, raw_eq, up_eq _ _ _ hs, up_eq]

def limit : Nat := 2^256

/-- Client-side preconditions for the scalar ABI inputs and the snapshot. -/
def inputsFit (c : Config) (p : Pool) (x : Nat) : Bool :=
  c.offset < 256 && c.entryBps < limit && c.exitBps < limit &&
  p.assets < limit && p.shares < limit && x < limit

/-- Intermediate values that can overflow even if the final result would fit.
    A full mulDiv product itself may be wider than a word. -/
def intermediatesFit (c : Config) (p : Pool) (m : Method) (x : Nat) : Bool :=
  p.assets + 1 < limit && p.shares + 10^c.offset < limit &&
    match m with
    | .previewDeposit => decide (10000 + c.entryBps < limit)
    | .previewWithdraw => decide (x + feeOnRaw x c.exitBps < limit)
    | .previewRedeem => 10000 + c.exitBps < limit &&
        source c p .convertToAssets x < limit
    | _ => true

def checked (c : Config) (p : Pool) (m : Method) (x : Nat) : Option Nat :=
  if inputsFit c p x && intermediatesFit c p m x && source c p m x < limit then
    some (source c p m x)
  else none

theorem checked_iff (c : Config) (p : Pool) (m : Method) (x y : Nat) :
    checked c p m x = some y ↔
      inputsFit c p x ∧ intermediatesFit c p m x ∧ spec c p m x < limit ∧ spec c p m x = y := by
  simp [checked, source_eq_spec, and_assoc]

/-- Gross is the least input reaching a desired net amount. -/
theorem gross_le_iff (a b x : Nat) : gross x b ≤ a ↔ x ≤ net a b := by
  unfold gross net
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_add]
  constructor
  · intro h
    have hc := (ceil_bounds (x*b) 10000 (by decide)).1
    have hh := Nat.mul_le_mul_right 10000 h
    rw [Nat.add_mul] at hh
    omega
  · intro h
    have hxa : x ≤ a := by omega
    have hc : ceilDiv (x*b) 10000 ≤ a - x := by
      rw [ceil_le (by decide), Nat.sub_mul]
      omega
    omega

theorem mint_le_iff (p : Pool) (a s b : Nat) : mint p s b ≤ a ↔ s ≤ deposit p a b := by
  unfold mint deposit Pool.toShares
  rw [gross_le_iff, ceil_le (by omega), Nat.le_div_iff_mul_le (by omega)]

theorem withdraw_le_iff (p : Pool) (a s b : Nat) : withdraw p a b ≤ s ↔ a ≤ redeem p s b := by
  unfold withdraw redeem Pool.toAssets
  rw [ceil_le (by omega), ← gross_le_iff, Nat.le_div_iff_mul_le (by omega)]

/-- OZ's maxWithdraw is previewRedeem(ownerBalance), including exit fees. -/
theorem maxWithdraw_iff (c : Config) (p : Pool) (a owned : Nat) :
    source c p .previewWithdraw a ≤ owned ↔ a ≤ source c p .previewRedeem owned := by
  rw [source_eq_spec, source_eq_spec]
  exact withdraw_le_iff (adjusted c p) a owned c.exitBps

end Vault.OZ
