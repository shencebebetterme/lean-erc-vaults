import Vault.OZ.EpochState

/-!
One closed row, observed across arbitrary subsequent calls of the selected
profile. Indices are zero-based. Index i always refers to request ID i+1.
Record only successful *positive* fulfillments. A zero fill leaves the row pending.
-/
namespace Vault.OZ.Epoch
open Admin

structure Progress (b t : Batch) (fills : List Nat) : Prop where
  owned : ∀ c, t.owned c ≤ b.owned c
  pending : b.output = 0 → fills = [] → t = b
  unique : fills.length ≤ 1
  eligible : fills ≠ [] → b.output = 0 ∧ 0 < b.total ∧ 0 < fills.sum
  output : t.output ≤ b.output + fills.sum
  rate : (b.output + fills.sum)*t.total ≤ t.output*b.total

theorem Progress.idle (b : Batch) : Progress b b [] := by
  constructor <;> simp

theorem Progress.total {b t : Batch} {xs : List Nat} (h : Progress b t xs) :
    t.total ≤ b.total := Nat.add_le_add (h.owned .alice) (h.owned .bob)

/-- A nonempty pending row cannot previously have been filled, claimed or resized. -/
theorem Progress.still_pending {b t : Batch} {xs : List Nat} (h : Progress b t xs)
    (ho : t.output = 0) (ht : 0 < t.total) : xs = [] ∧ t = b := by
  have hr := h.rate
  rw [ho, Nat.zero_mul] at hr
  have hz := Nat.le_trans (Nat.le_mul_of_pos_right _ ht) hr
  have he : xs = [] := by
    by_cases hn : xs = []
    · exact hn
    have := (h.eligible hn).2.2
    omega
  exact ⟨he, h.pending (by omega) he⟩

theorem Progress.trans {b t u : Batch} {xs ys : List Nat}
    (h : Progress b t xs) (k : Progress t u ys) : Progress b u (xs ++ ys) := by
  by_cases hy : ys = []
  · subst ys
    rw [List.append_nil]
    refine ⟨fun c => Nat.le_trans (k.owned c) (h.owned c), ?_, h.unique, h.eligible, ?_, ?_⟩
    · intro hb he
      have ht := h.pending hb he
      subst t
      exact k.pending hb rfl
    · exact Nat.le_trans (by simpa using k.output) h.output
    · by_cases ht : t.total = 0
      · have hu := Nat.eq_zero_of_le_zero (Nat.le_trans k.total (Nat.le_of_eq ht))
        simp [hu]
      · have kr : t.output*u.total ≤ u.output*t.total := by simpa using k.rate
        apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero ht)
        calc
          _ = (b.output + xs.sum)*t.total*u.total := by ac_rfl
          _ ≤ t.output*b.total*u.total := Nat.mul_le_mul_right _ h.rate
          _ = t.output*u.total*b.total := by ac_rfl
          _ ≤ u.output*t.total*b.total := Nat.mul_le_mul_right _ kr
          _ = _ := by ac_rfl
  · obtain ⟨hz, ht, _⟩ := k.eligible hy
    obtain ⟨rfl, rfl⟩ := h.still_pending hz ht
    exact k

theorem slice_progress (b : Batch) (c : Controller) (s : Side) (n : Nat)
    (ht : 0 < b.total) (ho : 0 < b.output) :
    Progress b (b.after c (b.slice c s n)) [] := by
  refine ⟨?_, by omega, by decide, by simp, ?_, ?_⟩
  · intro a
    cases a <;> cases c <;>
      simp [Batch.after, Batch.owned, Balances.sub, Balances.set, Balances.get]
  · have := (slice_conservation b c s n ht ho).2
    simp only [List.sum_nil, Nat.add_zero]
    omega
  · simpa using (remaining_rate b c s n ht ho).1

def row (bs : Book) (i : Nat) := bs[i]?.getD ({} : Batch)

theorem drain_progress (bs : Book) (c : Controller) (s : Side) (n i : Nat) :
    Progress (row bs i) (row (drain c s bs n).next i) [] := by
  induction bs generalizing n i with
  | nil => exact Progress.idle _
  | cons b bs ih =>
    rw [drain]
    split
    · exact Progress.idle _
    split
    · cases i with
      | zero => exact Progress.idle _
      | succ i => exact ih n i
    next hx =>
      split
      · exact Progress.idle _
      next ho =>
        cases i with
        | zero =>
          have ht := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hx) (get_le b.requests c)
          exact slice_progress b c s n ht (Nat.pos_of_ne_zero ho)
        | succ i => exact ih _ i

def Tracks (bs ts : Book) (i : Nat) (ys : List Nat) :=
  i+1 < bs.length → i+1 < ts.length ∧ Progress (row bs i) (row ts i) ys

theorem tracks_idle (bs : Book) (i : Nat) : Tracks bs bs i [] :=
  fun h => ⟨h, Progress.idle _⟩

theorem tracks_post {bs ts : Book} {c : Controller} {x : Nat}
    (h : post c x bs = some ts) (i : Nat) : Tracks bs ts i [] := by
  cases hr : bs.reverse with
  | nil => simp at hr; simp [post, hr] at h
  | cons b ls =>
    have he : bs = ls.reverse ++ [b] := by simpa using congrArg List.reverse hr
    subst bs
    simp [post, guard, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    intro hi
    have hl : i < ls.reverse.length := by simpa using hi
    refine ⟨by simpa using hi, ?_⟩
    simp only [row, List.getElem?_append_left hl]
    exact Progress.idle _

theorem tracks_claim {bs : Book} {c : Controller} {s : Side} {n : Nat} {r : Drain}
    (h : claim c s bs n = some r) (i : Nat) : Tracks bs r.next i [] := by
  intro hi
  refine ⟨by rw [(claim_totals h).2.2]; exact hi, ?_⟩
  simp [claim] at h
  obtain ⟨_, rfl⟩ := h
  exact drain_progress ..

def logged (i j y : Nat) := if j = i+1 ∧ 0 < y then [y] else []

theorem tracks_fulfill {bs ts : Book} {j y : Nat} (h : fulfill j y bs = some ts)
    (i : Nat) : Tracks bs ts i (logged i j y) := by
  intro hi
  refine ⟨by rw [(closed_only h).2.2]; exact hi, ?_⟩
  simp [fulfill, guard, Option.bind_eq_some_iff] at h
  obtain ⟨hj, b, hb, u, hu, rfl⟩ := h
  by_cases he : j = i+1
  · subst j
    simp only [Nat.add_sub_cancel] at hb ⊢
    simp only [row, List.getElem?_set_self (by omega : i < bs.length), hb, Option.getD_some]
    by_cases hy : 0 < y
    · simp [Batch.fill] at hu
      obtain ⟨⟨ht,ho⟩, rfl⟩ := hu
      simp only [logged, hy, and_self, ↓reduceIte]
      unfold Batch.total at ht
      constructor <;> simp [Batch.owned, Batch.total, ho, ht, hy]
    · have : y = 0 := by omega
      subst y
      have hb' := hu
      simp [Batch.fill] at hb'
      rw [fill_zero _ hb'.1.1 hb'.1.2] at hu
      cases hu
      simp only [logged, Nat.lt_irrefl, and_false, ↓reduceIte]
      exact Progress.idle _
  · simp only [row, List.getElem?_set_ne (by omega : j-1 ≠ i), logged, he, false_and, ↓reduceIte]
    exact Progress.idle _

inductive Direction where
  | deposit
  | redeem
  deriving DecidableEq

def book (s : State) : Direction → Book
  | .deposit => s.dep
  | .redeem => s.red

def amounts (d : Direction) (i : Nat) : Action → List Nat
  | .fulfillDeposit j y => if d = .deposit then logged i j y else []
  | .fulfillRedeem j y => if d = .redeem then logged i j y else []
  | _ => []

theorem act_tracks {s t : State} {c : Controller} {op : Action} {v : Nat}
    (h : act s c op = some (v,t)) (d : Direction) (i : Nat) :
    Tracks (book s d) (book t d) i (amounts d i op) := by
  have bump (bs : Book) : Tracks bs (bs ++ [({} : Batch)]) i [] := by
    intro hi
    refine ⟨by simp; omega, ?_⟩
    simp only [row, List.getElem?_append_left (by omega : i < bs.length)]
    exact Progress.idle _
  have stepFill {bs ts : Book} {j y : Nat} (he : fulfill j y bs = some ts) := tracks_fulfill he i
  have stepPost {bs ts : Book} {a : Controller} {x : Nat} (he : post a x bs = some ts) := tracks_post he i
  have stepClaim {bs : Book} {a : Controller} {z : Side} {n : Nat} {r : Drain}
      (he : claim a z bs n = some r) := tracks_claim he i
  cases op <;> cases d <;> simp [act, guard, Option.bind_eq_some_iff] at h <;>
    simp only [amounts, book, ↓reduceIte, reduceCtorEq] <;>
    grind [tracks_idle]

/-- Observe the positive fills for one direction and one closed ID in execution
    order. Rolled-back calls and operations for other IDs are excluded. -/
def funding (d : Direction) (i : Nat) (s : State) : List Event → List Nat
  | [] => []
  | e :: es =>
    let (v,t) := execute s e
    (if v.isSome then amounts d i e.op else []) ++ funding d i t es

theorem trace_tracks (s : State) (es : List Event) (d : Direction) (i : Nat) :
    let t := es.foldl (fun q e => (execute q e).2) s
    Tracks (book s d) (book t d) i (funding d i s es) := by
  induction es generalizing s with
  | nil => exact tracks_idle _ _
  | cons e es ih =>
    by_cases ha : allowed s e
    · cases h : act s e.who e.op with
      | none => simpa [funding, execute, ha, h] using ih s
      | some p =>
        obtain ⟨v,t⟩ := p
        simp only [List.foldl_cons, funding, execute, ha, ↓reduceIte, h, Option.isSome_some]
        intro hi
        obtain ⟨ht, pre⟩ := act_tracks h d i hi
        obtain ⟨hu, post⟩ := ih t ht
        exact ⟨hu,pre.trans post⟩
    · simpa [funding, execute, ha] using ih s

/-- Once one controller has no input left in a closed epoch, no sequence
    of posts, fills, claims or operator changes can restore that entitlement. -/
theorem spent_stays_spent (s : State) (es : List Event) (d : Direction) (i : Nat)
    (c : Controller) (hi : i+1 < (book s d).length) (hz : (row (book s d) i).owned c = 0) :
    let t := es.foldl (fun q e => (execute q e).2) s
    let b := row (book t d) i
    b.pending c = 0 ∧ b.ready c = 0 := by
  have h := (trace_tracks s es d i hi).2.owned c
  rw [hz] at h
  simp [Batch.pending, Batch.ready, Nat.eq_zero_of_le_zero h]

/-- A positive pending amount cannot be reduced or become claimable without
    exactly one successful positive fulfillment of the right ID and direction. -/
theorem positive_fill_required (s : State) (es : List Event) (d : Direction) (i : Nat)
    (hi : i+1 < (book s d).length) (hz : (row (book s d) i).output = 0)
    (changed : row (book (es.foldl (fun q e => (execute q e).2) s) d) i ≠ row (book s d) i) :
    ∃ y, 0 < y ∧ funding d i s es = [y] := by
  have h := (trace_tracks s es d i hi).2
  have ne := fun he => changed (h.pending hz he)
  obtain ⟨_, _, hp⟩ := h.eligible ne
  have hu := h.unique
  cases he : funding d i s es with
  | nil => exact False.elim (ne he)
  | cons y ys =>
    simp [he] at hu
    simp [he, hu] at hp
    exact ⟨y,hp,by rw [hu]⟩

end Vault.OZ.Epoch
