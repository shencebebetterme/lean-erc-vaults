import Vault.OZ.EpochQueue

namespace Vault.OZ.Epoch
open Admin

def Batch.unpriced (b : Batch) := if b.output = 0 then b.total else 0
def unpriced (bs : Book) := (bs.map Batch.unpriced).sum

theorem priced_after (b : Batch) (c : Controller) (s : Side) (n : Nat)
    (ht : 0 < b.total) (ho : 0 < b.output) :
    (b.after c (b.slice c s n)).unpriced = 0 := by
  let t := b.after c (b.slice c s n)
  have h : b.output*t.total ≤ t.output*b.total := (remaining_rate b c s n ht ho).1
  change t.unpriced = 0
  unfold Batch.unpriced
  split
  next hz =>
    rw [hz, Nat.zero_mul] at h
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_mul_of_pos_left _ ho) h)
  · rfl

theorem drain_unpriced (bs : Book) (c : Controller) (s : Side) (n : Nat) :
    unpriced (drain c s bs n).next = unpriced bs := by
  unfold unpriced
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    rw [drain]
    split
    · rfl
    split
    · simp only [List.map_cons, List.sum_cons, ih]
    next hx =>
      split
      · rfl
      next ho =>
        have ht : 0 < b.total := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hx) (get_le b.requests c)
        have hb : b.unpriced = 0 := by simp [Batch.unpriced, ho]
        simp only [Drain.prepend, List.map_cons, List.sum_cons, ih, hb,
          priced_after b c s n ht (Nat.pos_of_ne_zero ho)]

theorem post_totals {bs ts : Book} {c : Controller} {n : Nat} (h : post c n bs = some ts) :
    unpriced ts = unpriced bs + n ∧ outputs ts = outputs bs ∧ ts.length = bs.length := by
  cases hr : bs.reverse with
  | nil => simp at hr; simp [post, hr] at h
  | cons b ls =>
    have he : bs = ls.reverse ++ [b] := by simpa using congrArg List.reverse hr
    subst bs
    simp [post, guard, Option.bind_eq_some_iff] at h
    obtain ⟨ho, _, rfl⟩ := h
    simp [unpriced, outputs, Batch.unpriced, Batch.total, add_total, ho, Nat.add_assoc]

theorem fulfill_unpriced {bs ts : Book} {i y : Nat} (h : fulfill i y bs = some ts) :
    unpriced ts ≤ unpriced bs := by
  have aux (ls : Book) (k : Nat) (b : Batch) (he : ls[k]? = some b) (hz : b.output = 0) :
      unpriced (ls.set k {b with output := y}) ≤ unpriced ls := by
    unfold unpriced
    induction ls generalizing k with
    | nil => simp at he
    | cons a ls ih =>
      cases k with
      | zero =>
        simp at he
        subst a
        simp [Batch.unpriced, Batch.total, hz]
        split <;> omega
      | succ k =>
        simp at he
        simpa using ih k he
  simp [fulfill, guard, Option.bind_eq_some_iff] at h
  obtain ⟨_, b, hb, u, hu, rfl⟩ := h
  simp [Batch.fill] at hu
  obtain ⟨⟨_, hz⟩, rfl⟩ := hu
  -- The previous output must be zero for this row to be pending.
  exact aux bs _ b hb hz

end Vault.OZ.Epoch
