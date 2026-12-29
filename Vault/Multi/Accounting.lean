import Vault.Multi.Ledger

namespace Vault.Multi

def tally {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

/-- One row of a finite table changes. An additive identity avoids any
    assumption about the sign of that change. -/
private theorem change_one {α : Type} {xs : List α} (key : α → Nat)
    (hu : (xs.map key).Nodup) {x : α} (hx : x ∈ xs) (f g : α → Nat)
    (away : ∀ y, key y ≠ key x → g y = f y) :
    tally xs g + f x = tally xs f + g x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.mp hx with rfl | hx
    · have same : xs.map g = xs.map f :=
        List.map_congr_left (fun y hy => away y fun h => hu.1 (List.mem_map.mpr ⟨y, hy, h⟩))
      simp only [tally, List.map_cons, List.sum_cons, same]
      omega
    · have same := away a (fun h => hu.1 (List.mem_map.mpr ⟨x, hx, h.symm⟩))
      have recStep := ih hu.2 hx
      simp only [tally, List.map_cons, List.sum_cons, same] at recStep ⊢
      omega

def wallets (m : Market) (b : Ledger) (asset : Nat) :=
  tally m.users (fun x => b.cash (asset, x))

def stock (m : Market) (b : Ledger) (asset : Nat) := b.reserve asset + wallets m b asset

def Units (m : Market) (initial b : Ledger) : Prop :=
  (∀ a, stock m b a = stock m initial a) ∧
  tally m.users b.shares = b.supply ∧ b.supply < 2^256

private theorem cash_conserved {m : Market} {b : Ledger} {c : Call} {e : Entry} {q : Flow}
    (hu : m.users.Nodup) (hc : check m b c e q = none) (a : Nat) :
    stock m (post b c e q m.unit) a = stock m b a := by
  by_cases ha : a = e.asset
  · subst a
    obtain ⟨hw, _, _, hf, _, _, hr, _⟩ := checked hc
    have h := change_one id (by simpa using hu) hw
      (fun x => b.cash (e.asset, x)) (fun x => (post b c e q m.unit).cash (e.asset, x))
      (by intro y hy; simp [post, setAt, show y ≠ c.wallet from hy])
    simp only [stock, wallets, post, setAt, ite_true] at h ⊢
    omega
  · simp [stock, wallets, post, setAt, ha]

/-- This proof is independent of the prices, the direction of rounding
    and the correctness of the registry. It also holds on reverts. -/
theorem execute_units {m : Market} (hu : m.users.Nodup) {initial b : Ledger}
    (h : Units m initial b) (c : Call) : Units m initial (execute m b c).2 := by
  cases hrc : (execute m b c).1 with
  | reject f => rw [rejected hrc]; exact h
  | ok q =>
    obtain ⟨e, _, _, hc, ht⟩ := accepted hrc
    obtain ⟨_, hh, _, _, hs, hb, _, hlim⟩ := checked hc
    rw [ht]
    refine ⟨fun a => (cash_conserved hu hc a).trans (h.1 a), ?_, ?_⟩
    · have hx := change_one id (by simpa using hu) hh b.shares (post b c e q m.unit).shares
        (by intro y hy; simp [post, setAt, show y ≠ c.holder from hy])
      rw [h.2.1] at hx
      simp only [post, setAt, ite_true] at hx ⊢
      omega
    · simp only [post]
      omega

def backing (m : Market) (b : Ledger) :=
  tally m.entries (fun e => b.reserve e.asset * e.price)

def Backed (m : Market) (b : Ledger) : Prop := backing m b = b.supply * m.unit + b.dust

/-- Valuation requires distinct assets and one common set of positive
    prices. No reserve is counted twice. -/
theorem execute_backed {m : Market} (hu : (m.entries.map Entry.asset).Nodup)
    (hp : m.Priced) {b : Ledger} (h : Backed m b) (c : Call) :
    Backed m (execute m b c).2 := by
  cases hrc : (execute m b c).1 with
  | reject f => rw [rejected hrc]; exact h
  | ok q =>
    obtain ⟨e, he, hq, hc, ht⟩ := accepted hrc
    have hm : e ∈ m.entries := List.mem_of_find?_eq_some he
    have hqv := (rounding (hp.2 e hm) hp.1 c.op c.amount).1
    rw [← hq] at hqv
    obtain ⟨_, _, _, _, _, hs, hr, _⟩ := checked hc
    let t := post b c e q m.unit
    have rs : t.reserve e.asset + q.assetsOut = b.reserve e.asset + q.assetsIn := by
      simp only [t, post, setAt, ite_true]; omega
    have ss : t.supply + q.burned = b.supply + q.issued := by
      simp only [t, post]; omega
    have rv := congrArg (· * e.price) rs
    have sv := congrArg (· * m.unit) ss
    simp only [Nat.add_mul] at rv sv
    have delta := change_one Entry.asset hu hm
      (fun x => b.reserve x.asset * x.price) (fun x => t.reserve x.asset * x.price)
      (by intro y hy; simp [t, post, setAt, hy])
    have hd : t.dust = b.dust + q.gap e.price m.unit := rfl
    rw [ht]
    change Backed m t
    unfold Backed backing at h ⊢
    omega

theorem dust_mono (m : Market) (b : Ledger) (c : Call) :
    b.dust ≤ (execute m b c).2.dust := by
  cases hrc : (execute m b c).1 with
  | reject f => rw [rejected hrc]; exact Nat.le_refl _
  | ok q =>
    obtain ⟨_, _, _, _, ht⟩ := accepted hrc
    rw [ht]
    exact Nat.le_add_right _ _

private theorem preserves {m : Market} {P : Ledger → Prop}
    (hs : ∀ b, P b → ∀ c, P (execute m b c).2) {t : Journal}
    (ht : P t.book) (cs : List Call) : P (cs.foldl (step m) t).book := by
  induction cs generalizing t with
  | nil => exact ht
  | cons c cs ih => exact ih (t := step m t c) (hs t.book ht c)

private theorem zero_total {α : Type} (xs : List α) :
    (xs.map (fun _ => (0 : Nat))).sum = 0 := by
  induction xs <;> simp_all

/-- Arbitrary histories, including any number of rejected calls. -/
theorem trace_units {m : Market} (hu : m.users.Nodup) (funds : Seed) (cs : List Call) :
    Units m (opening funds) (replay m funds cs).book := by
  apply preserves (P := Units m (opening funds)) (fun _ h c => execute_units hu h c)
  simp [Units, opening, tally, zero_total]

theorem trace_backed {m : Market} (hu : (m.entries.map Entry.asset).Nodup)
    (hp : m.Priced) (funds : Seed) (cs : List Call) : Backed m (replay m funds cs).book := by
  apply preserves (P := Backed m) (fun _ h c => execute_backed hu hp h c)
  simp [Backed, backing, opening, tally, zero_total]

/-- Wallet assets plus the face value of all actual external share balances. -/
def outside (m : Market) (b : Ledger) :=
  tally m.entries (fun e => wallets m b e.asset * e.price) + tally m.users b.shares * m.unit

private theorem tally_add {α : Type} (xs : List α) (f g : α → Nat) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    simp only [tally, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The retained rounding value accounts for the *entire* change in
    aggregate external value in this closed, fixed-price system. -/
theorem outside_accounted {m : Market} (hm : m.Valid) (funds : Seed) (cs : List Call) :
    let b := (replay m funds cs).book
    outside m b + b.dust = outside m (opening funds) := by
  let b := (replay m funds cs).book
  have h := trace_units (m := m) (users_distinct hm) funds cs
  have hb := trace_backed (m := m) hm.1.2.2.1 hm.2.1 funds cs
  have same : (fun e : Entry => wallets m (opening funds) e.asset * e.price) =
      (fun e => wallets m b e.asset * e.price + b.reserve e.asset * e.price) := by
    funext e
    have orig : wallets m (opening funds) e.asset = wallets m b e.asset + b.reserve e.asset := by
      have old := h.1 e.asset
      change b.reserve e.asset + wallets m b e.asset = 0 + wallets m (opening funds) e.asset at old
      omega
    rw [orig, Nat.add_mul]
  dsimp only [outside]
  rw [h.2.1, same, tally_add]
  have empty : tally m.users (opening funds).shares = 0 := by simp [opening, tally, zero_total]
  rw [empty, Nat.zero_mul, Nat.add_zero]
  unfold Backed backing at hb
  unfold b
  omega

theorem outside_bound {m : Market} (hm : m.Valid) (funds : Seed) (pre tail : List Call) :
    let a := (replay m funds pre).book
    let b := (replay m funds (pre ++ tail)).book
    outside m b + (b.dust - a.dust) = outside m a := by
  have before := outside_accounted hm funds pre
  have after := outside_accounted hm funds (pre ++ tail)
  have mono : (replay m funds pre).book.dust ≤ (replay m funds (pre ++ tail)).book.dust := by
    unfold replay
    rw [List.foldl_append]
    exact preserves (P := fun t => (replay m funds pre).book.dust ≤ t.dust)
      (fun t h c => Nat.le_trans h (dust_mono m t c)) (Nat.le_refl _) tail
  omega

/-- Checkable equalities on normalized observations, with no reference
    to the ledger's private functions or the success of the call. -/
def Frame.Balanced (m : Market) (funds : Seed) (f : Frame) : Prop :=
  f.holders.length = m.users.length ∧ f.holders.sum = f.supply ∧ f.supply < 2^256 ∧
  f.reserves.length = m.entries.length ∧ f.wallets.length = m.entries.length ∧
  (∀ row ∈ f.wallets, row.length = m.users.length) ∧
  (List.zipWith (fun e n => n * e.price) m.entries f.reserves).sum = f.supply * m.unit + f.dust ∧
  List.zipWith (fun n row => n + row.sum) f.reserves f.wallets =
    m.entries.map (fun e => stock m (opening funds) e.asset)

private theorem zip_map {α β γ δ : Type} (xs : List α) (f : α → β) (g : α → γ)
    (h : β → γ → δ) : List.zipWith h (xs.map f) (xs.map g) = xs.map (fun x => h (f x) (g x)) := by
  induction xs <;> simp_all

private theorem observed {m : Market} {funds : Seed} {b : Ledger} (r : Receipt)
    (hu : Units m (opening funds) b) (hb : Backed m b) :
    Frame.Balanced m funds (snapshot m b r) := by
  refine ⟨List.length_map _, hu.2.1, hu.2.2, List.length_map _, List.length_map _, ?_, ?_, ?_⟩
  · simp [snapshot]
  · have h := zip_map m.entries id (fun e => b.reserve e.asset) (fun e n => n * e.price)
    rw [List.map_id] at h
    simp only [snapshot, h]
    exact hb
  · simp only [snapshot, zip_map]
    exact List.map_congr_left (fun e _ => hu.1 e.asset)

private theorem more_frames {m : Market} (hm : m.Valid) {funds : Seed} {t : Journal}
    (hu : Units m (opening funds) t.book) (hb : Backed m t.book)
    (hf : ∀ f ∈ t.newest, Frame.Balanced m funds f) (cs : List Call) :
    ∀ f ∈ (cs.foldl (step m) t).newest, Frame.Balanced m funds f := by
  induction cs generalizing t with
  | nil => exact hf
  | cons c cs ih =>
    have hu' := execute_units (users_distinct hm) hu c
    have hb' := execute_backed hm.1.2.2.1 hm.2.1 hb c
    apply ih (t := step m t c) hu' hb'
    intro f h
    rcases List.mem_cons.mp h with rfl | old
    · exact observed _ hu' hb'
    · exact hf _ old

/-- Every exported frame, even immediately after a rejected exit, satisfies
    the aggregate share identity, per-asset conservation and valued backing. -/
theorem every_frame {m : Market} (hm : m.Valid) (funds : Seed) (cs : List Call) :
    ∀ f ∈ (replay m funds cs).newest.reverse, Frame.Balanced m funds f := by
  intro f hf
  exact more_frames (t := { book := opening funds }) hm
    (trace_units (m := m) (users_distinct hm) funds []) (trace_backed (m := m) hm.1.2.2.1 hm.2.1 funds [])
    (by simp) cs f (List.mem_reverse.mp hf)

end Vault.Multi
