import Vault.OZ.AdminState

/-!
ERC7540EpochDeposit and ERC7540EpochRedeem use the same residual-rate
algorithm. The requested input is assets for deposits and shares for
redemptions. A common output pool is priced once at fulfillment.
-/
namespace Vault.OZ.Epoch
open Admin

structure Balances where
  alice : Nat := 0
  bob : Nat := 0
  deriving DecidableEq, Repr

def Balances.total (v : Balances) := v.alice + v.bob

def Balances.get (v : Balances) : Controller → Nat
  | .alice => v.alice
  | .bob => v.bob

def Balances.set (v : Balances) (c : Controller) (x : Nat) : Balances :=
  match c with
  | .alice => {v with alice := x}
  | .bob => {v with bob := x}

def Balances.add (v : Balances) (c : Controller) (x : Nat) := v.set c (v.get c + x)
def Balances.sub (v : Balances) (c : Controller) (x : Nat) := v.set c (v.get c - x)

theorem get_le (v : Balances) (c : Controller) : v.get c ≤ v.total := by
  cases c <;> simp [Balances.get, Balances.total]

theorem add_total (v : Balances) (c : Controller) (x : Nat) :
    (v.add c x).total = v.total+x := by
  cases c <;> simp [Balances.add, Balances.set, Balances.get, Balances.total] <;> omega

theorem sub_total (v : Balances) (c : Controller) (x : Nat) (h : x ≤ v.get c) :
    (v.sub c x).total + x = v.total := by
  cases c <;> simp [Balances.sub, Balances.set, Balances.get, Balances.total] at * <;> omega

structure Batch where
  requests : Balances := {}
  output : Nat := 0
  deriving DecidableEq, Repr

def Batch.total (b : Batch) := b.requests.total
def Batch.owned (b : Batch) (c : Controller) := b.requests.get c

def Batch.pending (b : Batch) (c : Controller) := if b.output = 0 then b.owned c else 0
def Batch.ready (b : Batch) (c : Controller) := if b.output = 0 then 0 else b.owned c

def Batch.fill (b : Batch) (y : Nat) : Option Batch :=
  if 0 < b.total ∧ b.output = 0 then some {b with output := y} else none

theorem fill_all {b t : Batch} {y : Nat} (h : b.fill y = some t) (hy : 0 < y) :
    t.output = y ∧ t.requests = b.requests ∧
    (∀ c, t.ready c = b.pending c ∧ t.pending c = 0) ∧ ∀ z, t.fill z = none := by
  simp [Batch.fill] at h
  obtain ⟨⟨_, hz⟩, rfl⟩ := h
  simp [Batch.fill, Batch.pending, Batch.ready, Batch.owned, hz, Nat.ne_of_gt hy]

theorem fill_zero (b : Batch) (ht : 0 < b.total) (ho : b.output = 0) :
    b.fill 0 = some b := by
  simp [Batch.fill, ht, ho]
  cases b
  simp_all

/-- Both controllers price against the same remaining input and output totals. -/
def Batch.quote (b : Batch) (x : Nat) := x*b.output/b.total

def Batch.quota (b : Batch) (c : Controller) : Side → Nat
  | .input => b.owned c
  | .output => b.quote (b.owned c)

theorem common_rate (b : Batch) (c : Controller) (ht : 0 < b.total) :
    let y := b.quota c .output
    y*b.total ≤ b.owned c*b.output ∧ b.owned c*b.output < (y+1)*b.total :=
  floor_bounds _ _ ht

theorem pro_rata (b : Batch) (ht : 0 < b.total) :
    let sum := b.quota .alice .output + b.quota .bob .output
    sum ≤ b.output ∧ b.output ≤ sum+1 := by
  have ha := common_rate b .alice ht
  have hb := common_rate b .bob ht
  have h : b.owned .alice*b.output + b.owned .bob*b.output = b.output*b.total := by
    rw [← Nat.add_mul, Nat.mul_comm]
    rfl
  let s := b.quota .alice .output + b.quota .bob .output
  change s ≤ b.output ∧ b.output ≤ s+1
  simp only [Nat.add_mul, Nat.one_mul] at ha hb
  have hs : s*b.total ≤ b.output*b.total := by unfold s; rw [Nat.add_mul]; omega
  have hu : b.output*b.total < (s+2)*b.total := by unfold s; simp only [Nat.add_mul]; omega
  exact ⟨Nat.le_of_mul_le_mul_right hs ht, by have := Nat.lt_of_mul_lt_mul_right hu; omega⟩

/-- One loop iteration for a positive claim against an owned, fulfilled batch.
    Taking the full rounded output quota consumes all of that controller's input. -/
def Batch.slice (b : Batch) (c : Controller) (s : Side) (n : Nat) : Claim :=
  let x := b.owned c
  match s with
  | .input =>
    let used := min x n
    ⟨used, b.quote used⟩
  | .output =>
    let limit := b.quote x
    if n < limit then ⟨up n b.total b.output, n⟩ else ⟨x, limit⟩

def specified (d : Claim) : Side → Nat
  | .input => d.used
  | .output => d.paid

theorem slice_specified (b : Batch) (c : Controller) (s : Side) (n : Nat) :
    specified (b.slice c s n) s = min (b.quota c s) n := by
  cases s with
  | input => rfl
  | output =>
    by_cases h : n < b.quote (b.owned c)
    · simp [specified, Batch.slice, Batch.quota, h, Nat.min_eq_right (Nat.le_of_lt h)]
    · simp [specified, Batch.slice, Batch.quota, h, Nat.min_eq_left (Nat.le_of_not_gt h)]

theorem slice_bounds (b : Batch) (c : Controller) (s : Side) (n : Nat)
    (ht : 0 < b.total) (ho : 0 < b.output) :
    let d := b.slice c s n
    d.used ≤ b.owned c ∧ d.paid*b.total ≤ d.used*b.output := by
  cases s
  · exact ⟨Nat.min_le_left .., Nat.div_mul_le_self ..⟩
  · by_cases h : n < b.owned c*b.output/b.total
    · simp only [Batch.slice, Batch.quote, h, ↓reduceIte, up_eq _ _ _ ho]
      exact ⟨(ceil_le ho).mpr ((Nat.le_div_iff_mul_le ht).mp (Nat.le_of_lt h)),
        (ceil_bounds _ _ ho).1⟩
    · simp only [Batch.slice, Batch.quote, h, ↓reduceIte]
      exact ⟨Nat.le_refl _, Nat.div_mul_le_self ..⟩

def Batch.after (b : Batch) (c : Controller) (d : Claim) : Batch :=
  ⟨b.requests.sub c d.used, if d.used = b.total then 0 else b.output-d.paid⟩

/-- A partial mint or withdrawal can round up to the last unit of input. -/
def Batch.released (b : Batch) (d : Claim) :=
  if d.used = b.total then b.output-d.paid else 0

theorem slice_conservation (b : Batch) (c : Controller) (s : Side) (n : Nat)
    (ht : 0 < b.total) (ho : 0 < b.output) :
    let d := b.slice c s n
    let t := b.after c d
    t.total + d.used = b.total ∧ t.output + d.paid + b.released d = b.output := by
  let d := b.slice c s n
  obtain ⟨hx, hq⟩ := slice_bounds b c s n ht ho
  have hu : d.used ≤ b.total := Nat.le_trans hx (get_le b.requests c)
  have hp : d.paid ≤ b.output := Nat.le_of_mul_le_mul_right
    (Nat.le_trans hq (by rw [Nat.mul_comm b.output]; exact Nat.mul_le_mul_right _ hu)) ht
  refine ⟨sub_total _ _ _ hx, ?_⟩
  change (b.after c d).output + d.paid + b.released d = b.output
  simp only [Batch.after, Batch.released]
  split <;> omega

/-- Rounding favors the remaining pool. Its rate cannot decrease.
    If the division was exact, the two rates are equal. -/
theorem remaining_rate (b : Batch) (c : Controller) (s : Side) (n : Nat)
    (ht : 0 < b.total) (ho : 0 < b.output) :
    let d := b.slice c s n
    let t := b.after c d
    b.output*t.total ≤ t.output*b.total ∧
      (d.paid*b.total = d.used*b.output → b.output*t.total = t.output*b.total) := by
  let d := b.slice c s n
  let t := b.after c d
  have h := (slice_bounds b c s n ht ho).2
  obtain ⟨h1,h2⟩ := slice_conservation b c s n ht ho
  change t.total + d.used = b.total at h1
  change t.output + d.paid + b.released d = b.output at h2
  change d.paid*b.total ≤ d.used*b.output at h
  change b.output*t.total ≤ t.output*b.total ∧
    (d.paid*b.total = d.used*b.output → b.output*t.total = t.output*b.total)
  by_cases hd : d.used = b.total
  · have hz : t.total = 0 := by omega
    have hz' : t.output = 0 := by simp [t, Batch.after, hd]
    simp [hz,hz']
  · simp [Batch.released, hd] at h2
    have ha := congrArg (· * b.output) h1
    have hb := congrArg (· * b.total) h2
    simp only [Nat.add_mul, Nat.mul_comm b.total b.output, Nat.mul_comm t.total b.output] at ha hb
    omega

end Vault.OZ.Epoch
