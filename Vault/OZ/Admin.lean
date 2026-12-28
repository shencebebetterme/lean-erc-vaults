import Vault.OZ.Quotes

/-!
ERC7540AdminDeposit and ERC7540AdminRedeem share the same two-sided claim
calculation. "Input" means assets for a deposit request, shares for a redeem.
Mint-on-claim and burn-on-request custody, with requestId zero throughout.
-/
namespace Vault.OZ.Admin

structure Bucket where
  pending : Nat := 0
  ready : Nat := 0
  owed : Nat := 0
  deriving Repr, DecidableEq

def Bucket.request (b : Bucket) (x : Nat) := { b with pending := b.pending+x }

def Bucket.fill (b : Bucket) (x y : Nat) : Option Bucket :=
  if x ≤ b.pending then some ⟨b.pending-x, b.ready+x, b.owed+y⟩ else none

theorem fill_iff (b b' : Bucket) (x y : Nat) :
    b.fill x y = some b' ↔ b'.pending + x = b.pending ∧
      b'.ready = b.ready + x ∧ b'.owed = b.owed + y := by
  cases b'
  simp [Bucket.fill]
  omega

inductive Side where
  | input | output
  deriving Repr, DecidableEq

structure Claim where
  used : Nat
  paid : Nat
  deriving Repr, DecidableEq

def Claim.result (d : Claim) : Side → Nat
  | .input => d.paid
  | .output => d.used

/-- Consume the entire opposite side at the limit, even when the limit is zero. -/
def Bucket.price (b : Bucket) (side : Side) (amount : Nat) : Option Claim :=
  match side with
  | .input =>
    if amount ≤ b.ready then
      some ⟨amount, if amount = b.ready then b.owed else amount*b.owed/b.ready⟩
    else none
  | .output =>
    if amount ≤ b.owed then
      some ⟨if amount = b.owed then b.ready else up amount b.ready b.owed, amount⟩
    else none

def Bucket.consume (b : Bucket) (d : Claim) : Bucket :=
  ⟨b.pending, b.ready-d.used, b.owed-d.paid⟩

theorem price_bounded {b : Bucket} {s : Side} {n : Nat} {d : Claim}
    (h : b.price s n = some d) : d.used ≤ b.ready ∧ d.paid ≤ b.owed := by
  cases s <;> simp [Bucket.price] at h
  · obtain ⟨hn, rfl⟩ := h
    simp only
    refine ⟨hn, ?_⟩
    split
    · exact Nat.le_refl _
    next hne =>
      have hr : 0 < b.ready := by omega
      rw [Nat.div_le_iff_le_mul hr, Nat.mul_comm b.owed]
      have := Nat.mul_le_mul_right b.owed hn
      omega
  · obtain ⟨hn, rfl⟩ := h
    simp only
    refine ⟨?_, hn⟩
    split
    · exact Nat.le_refl _
    next hne =>
      have ho : 0 < b.owed := by omega
      rw [up_eq _ _ _ ho, ceil_le ho, Nat.mul_comm b.ready]
      exact Nat.mul_le_mul_right _ hn

theorem consume_exact {b : Bucket} {s : Side} {n : Nat} {d : Claim}
    (h : b.price s n = some d) :
    (b.consume d).pending = b.pending ∧
    (b.consume d).ready + d.used = b.ready ∧ (b.consume d).owed + d.paid = b.owed :=
  ⟨rfl, Nat.sub_add_cancel (price_bounded h).1, Nat.sub_add_cancel (price_bounded h).2⟩

theorem full_drains (b : Bucket) :
    b.price .input b.ready = some ⟨b.ready, b.owed⟩ ∧
    b.price .output b.owed = some ⟨b.ready, b.owed⟩ ∧
    b.consume ⟨b.ready, b.owed⟩ = { pending := b.pending } := by
  simp [Bucket.price, Bucket.consume]

theorem partial_input (b : Bucket) (x : Nat) (hx : x < b.ready) :
    b.price .input x = some ⟨x, x*b.owed/b.ready⟩ := by
  simp [Bucket.price, Nat.le_of_lt hx, Nat.ne_of_lt hx]

theorem partial_output (b : Bucket) (y : Nat) (hy : y < b.owed) :
    b.price .output y = some ⟨ceilDiv (y*b.ready) b.owed, y⟩ := by
  simp [Bucket.price, Nat.le_of_lt hy, Nat.ne_of_lt hy, up_eq y _ _ (by omega : 0 < b.owed)]

/-- Administrator-supplied fills of different prices share one remaining balance. -/
theorem blended {b u v : Bucket} {x y x' y' : Nat}
    (f : b.fill x y = some u) (g : u.fill x' y' = some v) :
    b.fill (x+x') (y+y') = some v := by
  rw [fill_iff] at *
  omega

end Vault.OZ.Admin
