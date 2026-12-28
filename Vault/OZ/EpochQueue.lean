import Vault.OZ.Epoch

namespace Vault.OZ.Epoch
open Admin

/-- The list position plus one is the request ID. Empty rows are retained, so
    completing a claim never renumbers later epochs. The last row is open. -/
abbrev Book := List Batch

def memberships (c : Controller) (bs : Book) :=
  (bs.zipIdx 1).filterMap fun (b,i) => if b.owned c = 0 then none else some i

def post (c : Controller) (x : Nat) (bs : Book) : Option Book := do
  let b ← bs.getLast?
  guard (b.output = 0)
  guard (x = 0 ∨ 0 < b.owned c ∨ (memberships c bs).length < 32)
  return bs.dropLast ++ [{b with requests := b.requests.add c x}]

def fulfill (i y : Nat) (bs : Book) : Option Book := do
  guard (0 < i ∧ i < bs.length)
  let b ← bs[i-1]?
  let u ← b.fill y
  return bs.set (i-1) u

theorem closed_only {i y : Nat} {bs ts : Book} (h : fulfill i y bs = some ts) :
    0 < i ∧ i < bs.length ∧ ts.length = bs.length := by
  simp [fulfill, guard, Option.bind_eq_some_iff] at h
  grind [List.length_set]

theorem post_aggregates (bs : Book) (b : Batch) (c : Controller) (x : Nat)
    (ho : b.output = 0) (hx : 0 < b.owned c) :
    post c x (bs ++ [b]) = some (bs ++ [{b with requests := b.requests.add c x}]) := by
  simp [post, guard, ho, hx]

theorem post_limit (bs : Book) (b : Batch) (c : Controller) (x : Nat)
    (hx : 0 < x) (he : b.owned c = 0) (hf : 32 ≤ (memberships c (bs ++ [b])).length) :
    post c x (bs ++ [b]) = none := by
  simp [post, guard, he, Nat.ne_of_gt hx, Nat.not_lt.mpr hf]

/-- Quotas end at the first *owned* still-pending epoch, even when later
    entries are individually marked claimable. -/
def capacity (c : Controller) (s : Side) : Book → Nat
  | [] => 0
  | b::bs =>
    if b.owned c = 0 then capacity c s bs
    else if b.output = 0 then 0 else b.quota c s + capacity c s bs

structure Drain where
  next : Book
  claim : Claim := ⟨0,0⟩
  released : Nat := 0
  deriving Repr

def Drain.prepend (r : Drain) (b : Batch) (c : Controller) (d : Claim) : Drain :=
  ⟨b.after c d :: r.next, ⟨d.used + r.claim.used, d.paid + r.claim.paid⟩,
   b.released d + r.released⟩

/-- The recursion decreases the queue length even for a zero-output quota. -/
def drain (c : Controller) (s : Side) : Book → Nat → Drain
  | [], _ => ⟨[], ⟨0,0⟩, 0⟩
  | b::bs, n =>
    if n = 0 then {next := b::bs}
    else if b.owned c = 0 then
      let r := drain c s bs n
      {r with next := b::r.next}
    else if b.output = 0 then {next := b::bs}
    else
      let d := b.slice c s n
      (drain c s bs (n - specified d s)).prepend b c d

def claim (c : Controller) (s : Side) (bs : Book) (n : Nat) :=
  if n ≤ capacity c s bs then some (drain c s bs n) else none

theorem pending_blocks (b : Batch) (c : Controller) (s : Side) (bs : Book) (n : Nat)
    (hp : 0 < b.pending c) (hn : 0 < n) : claim c s (b::bs) n = none := by
  unfold Batch.pending at hp
  split at hp
  next h => simp [claim, capacity, h, Nat.ne_of_gt hp, Nat.ne_of_gt hn]
  · omega

theorem zero_unchanged (bs : Book) (c : Controller) (s : Side) :
    claim c s bs 0 = some {next := bs} := by
  cases bs <;> simp [claim, drain]

def inputs (bs : Book) := (bs.map Batch.total).sum
def outputs (bs : Book) := (bs.map Batch.output).sum
def owned (bs : Book) (c : Controller) := bs.map (fun b => b.owned c)

theorem specified_add (d e : Claim) (s : Side) :
    specified ⟨d.used+e.used, d.paid+e.paid⟩ s = specified d s + specified e s := by
  cases s <;> rfl

/-- One conservation statement for all four claims. It counts separately the
    amount delivered, remaining promises, and residue removed at exhaustion. -/
def Accounted (bs : Book) (s : Side) (n : Nat) (r : Drain) : Prop :=
  specified r.claim s = n ∧
  inputs r.next + r.claim.used = inputs bs ∧
  outputs r.next + r.claim.paid + r.released = outputs bs ∧
  r.next.length = bs.length

theorem drain_accounted (bs : Book) (c : Controller) (s : Side) (n : Nat)
    (hn : n ≤ capacity c s bs) : Accounted bs s n (drain c s bs n) := by
  induction bs generalizing n with
  | nil =>
    simp [capacity] at hn
    cases s <;> simp [drain, Accounted, specified, hn]
  | cons b bs ih =>
    rw [drain]
    split
    next h => cases s <;> simp [Accounted, specified, h]
    split
    next he =>
      have h := ih n (by simpa [capacity, he] using hn)
      simp only [Accounted, inputs, outputs, List.map_cons, List.sum_cons, List.length_cons] at *
      omega
    next hx =>
      simp only [capacity, hx, ↓reduceIte] at hn
      split
      next hz => simp [hz] at hn; contradiction
      next ho =>
        have ht : 0 < b.total := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hx) (get_le b.requests c)
        have totals := slice_conservation b c s n ht (Nat.pos_of_ne_zero ho)
        simp only [ho, ↓reduceIte] at hn
        have h := ih (n - specified (b.slice c s n) s) (by rw [slice_specified]; omega)
        simp only [Accounted, Drain.prepend, specified_add, inputs, outputs, List.map_cons,
          List.sum_cons, List.length_cons] at h ⊢
        have := slice_specified b c s n
        omega

theorem claim_accounted {bs : Book} {c : Controller} {s : Side} {n : Nat} {r : Drain}
    (h : claim c s bs n = some r) : Accounted bs s n r := by
  simp [claim] at h
  obtain ⟨hn, rfl⟩ := h
  exact drain_accounted _ _ _ _ hn

theorem other_unchanged (bs : Book) (c other : Controller) (s : Side) (n : Nat)
    (hne : other ≠ c) : owned (drain c s bs n).next other = owned bs other := by
  have aux (b : Batch) (d : Claim) : (b.after c d).owned other = b.owned other := by
    cases c <;> cases other <;> first | contradiction | rfl
  unfold owned
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    rw [drain]
    split
    · rfl
    split
    · simp only [List.map_cons, ih]
    split
    · rfl
    · simp only [Drain.prepend, List.map_cons, aux, ih]

end Vault.OZ.Epoch
