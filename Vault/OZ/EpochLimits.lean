import Vault.OZ.EpochState

namespace Vault.OZ.Epoch
open Admin

def slots (c : Controller) (bs : Book) :=
  (bs.map (fun b => if b.owned c = 0 then 0 else 1)).sum

theorem membership_count (c : Controller) (bs : Book) : (memberships c bs).length = slots c bs := by
  unfold memberships
  generalize 1 = i
  unfold slots
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b.owned c = 0 <;>
      simp [List.zipIdx_cons, h, ih, Nat.add_comm]

def Bounded (bs : Book) := ∀ c, slots c bs ≤ 32

theorem post_bounded {bs ts : Book} {c : Controller} {x : Nat}
    (hb : Bounded bs) (h : post c x bs = some ts) : Bounded ts := by
  cases hr : bs.reverse with
  | nil => simp at hr; simp [post, hr] at h
  | cons b ls =>
    have he : bs = ls.reverse ++ [b] := by simpa using congrArg List.reverse hr
    subst bs
    simp [post, guard, Option.bind_eq_some_iff, membership_count] at h
    obtain ⟨_, hx, rfl⟩ := h
    intro a
    specialize hb a
    cases c <;> cases a <;>
      simp [slots, Batch.owned, Balances.add, Balances.set, Balances.get] at hx hb ⊢ <;> grind

theorem fulfill_bounded {bs ts : Book} {i y : Nat}
    (hb : Bounded bs) (h : fulfill i y bs = some ts) : Bounded ts := by
  intro c
  have aux (ls : Book) (k : Nat) (b : Batch) (he : ls[k]? = some b) :
      slots c (ls.set k {b with output := y}) = slots c ls := by
    unfold slots
    induction ls generalizing k with
    | nil => simp at he
    | cons a ls ih =>
      cases k with
      | zero => simp at he; subst a; rfl
      | succ k => simp at he; simpa using ih k he
  simp [fulfill, guard, Option.bind_eq_some_iff] at h
  obtain ⟨_, b, he, u, hu, rfl⟩ := h
  simp [Batch.fill] at hu
  obtain ⟨_, rfl⟩ := hu
  rw [aux bs _ _ he]
  exact hb c

theorem drain_slots (bs : Book) (c a : Controller) (s : Side) (n : Nat) :
    slots a (drain c s bs n).next ≤ slots a bs := by
  have aux (b : Batch) (d : Claim) :
      (if (b.after c d).owned a = 0 then 0 else 1) ≤ (if b.owned a = 0 then 0 else 1) := by
    cases c <;> cases a <;>
      simp [Batch.after, Batch.owned, Balances.sub, Balances.set, Balances.get] <;> grind
  unfold slots
  induction bs generalizing n with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [drain]
    split
    · exact Nat.le_refl _
    split
    · simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left (ih n) _
    split
    · exact Nat.le_refl _
    · simp only [Drain.prepend, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (aux _ _) (ih _)

theorem claim_bounded {bs : Book} {c : Controller} {s : Side} {n : Nat} {r : Drain}
    (hb : Bounded bs) (h : claim c s bs n = some r) : Bounded r.next := by
  simp [claim] at h
  obtain ⟨_, rfl⟩ := h
  exact fun a => Nat.le_trans (drain_slots _ _ a _ _) (hb a)

theorem bump_bounded {bs : Book} (hb : Bounded bs) : Bounded (bs ++ [({} : Batch)]) := by
  intro c
  specialize hb c
  cases c <;> simpa [slots, Batch.owned, Balances.get] using hb

theorem act_bounded {s t : State} {c : Controller} {op : Action} {v : Nat}
    (hd : Bounded s.dep) (hr : Bounded s.red) (h : act s c op = some (v,t)) :
    Bounded t.dep ∧ Bounded t.red := by
  cases op <;> simp [act, guard, Option.bind_eq_some_iff] at h <;>
    grind [→ post_bounded, → claim_bounded, → fulfill_bounded, ← bump_bounded]

theorem trace_limits (s : State) (es : List Event) (hd : Bounded s.dep) (hr : Bounded s.red) :
    let t := es.foldl (fun q e => (execute q e).2) s
    ∀ c, (memberships c t.dep).length ≤ 32 ∧ (memberships c t.red).length ≤ 32 := by
  induction es generalizing s with
  | nil => simp only [List.foldl_nil, membership_count]; exact fun c => ⟨hd c, hr c⟩
  | cons e es ih =>
    by_cases ha : allowed s e
    · cases h : act s e.who e.op with
      | none => simpa [execute, ha, h] using ih s hd hr
      | some p =>
        obtain ⟨v,t⟩ := p
        obtain ⟨hd',hr'⟩ := act_bounded hd hr h
        simpa [execute, ha, h] using ih t hd' hr'
    · simpa [execute, ha] using ih s hd hr

end Vault.OZ.Epoch
