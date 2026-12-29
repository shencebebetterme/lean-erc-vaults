import Vault.Sync

/-!
A synchronous ERC-7575 profile. Entries name an external share and expose
ERC-165 probe results. Reverse discovery is optional. The prices, in one
integer unit of account per atomic token unit, are *additional assumptions*.
-/
namespace Vault.Multi

structure Entry where
  vault : Nat
  asset : Nat
  share : Nat
  supports : Bool
  lookup : Option Nat
  price : Nat
  deriving Repr, DecidableEq

structure Market where
  share : Nat
  supports : Option Bool
  unit : Nat
  entries : List Entry
  users : List Nat
  deriving Repr, DecidableEq

/-- A supplied reverse lookup must point back to the entry. The share
    contract may omit the share-side probe. A negative answer is inconsistent. -/
def Market.Linked (m : Market) : Prop :=
  2 ≤ m.entries.length ∧ (m.entries.map Entry.vault).Nodup ∧
  (m.entries.map Entry.asset).Nodup ∧ m.supports ≠ some false ∧
  ∀ e ∈ m.entries, e.share = m.share ∧ e.vault ≠ m.share ∧ e.supports = true ∧
    (e.lookup = none ∨ e.lookup = some e.vault)

instance (m : Market) : Decidable m.Linked := by unfold Market.Linked; infer_instance

/-- Prices do not follow from ERC-7575 interface coherence. -/
def Market.Priced (m : Market) : Prop :=
  0 < m.unit ∧ ∀ e ∈ m.entries, 0 < e.price

instance (m : Market) : Decidable m.Priced := by unfold Market.Priced; infer_instance

def Market.addresses (m : Market) :=
  (m.share :: m.users) ++ (m.entries.map Entry.vault ++ m.entries.map Entry.asset)

def Market.Valid (m : Market) : Prop :=
  m.Linked ∧ m.Priced ∧ m.users ≠ [] ∧ m.addresses.Nodup
instance (m : Market) : Decidable m.Valid := by unfold Market.Valid; infer_instance

theorem users_distinct {m : Market} (hm : m.Valid) : m.users.Nodup :=
  (List.nodup_cons.mp (List.nodup_append.mp hm.2.2.2).1).2

def Market.entry (m : Market) (v : Nat) := m.entries.find? (·.vault == v)
def Market.forAsset (m : Market) (a : Nat) := m.entries.find? (·.asset == a)

private theorem find_key {xs : List Entry} (key : Entry → Nat) (h : (xs.map key).Nodup)
    {e : Entry} (he : e ∈ xs) : xs.find? (fun x => key x == key e) = some e := by
  induction xs with
  | nil => simp at he
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp he with rfl | ht
    · simp
    · have ne : key x ≠ key e := by
        intro eq
        exact h.1 (List.mem_map.mpr ⟨e, ht, eq.symm⟩)
      simpa [ne] using ih h.2 ht

/-- Resolution in either direction selects the same external-share entry,
    even when the share contract has no reverse method. -/
theorem discover {m : Market} (h : m.Linked) {e : Entry} (he : e ∈ m.entries) :
    m.entry e.vault = some e ∧ m.forAsset e.asset = some e ∧
    e.share = m.share ∧ e.vault ≠ m.share ∧ e.supports = true ∧
    (e.lookup = none ∨ e.lookup = some e.vault) :=
  ⟨find_key _ h.2.1 he, find_key _ h.2.2.1 he, h.2.2.2.2 e he⟩

theorem common_share {m : Market} (h : m.Linked) {v w : Nat} {e f : Entry}
    (he : m.entry v = some e) (hf : m.entry w = some f) :
    e.share = f.share ∧ (v ≠ w → e.asset ≠ f.asset) := by
  have a := discover h (List.mem_of_find?_eq_some he)
  have b := discover h (List.mem_of_find?_eq_some hf)
  refine ⟨a.2.2.1.trans b.2.2.1.symm, ?_⟩
  intro ne eq
  have same := a.2.1
  rw [eq, b.2.1] at same
  cases Option.some.inj same
  have hv := List.find?_some (p := fun x : Entry => x.vault == v) he
  have hw := List.find?_some (p := fun x : Entry => x.vault == w) hf
  exact ne ((beq_iff_eq.mp hv).symm.trans (beq_iff_eq.mp hw))

inductive Op
  | deposit | mint | withdraw | redeem
  deriving Repr, DecidableEq

def Op.isEntry : Op → Bool
  | .deposit | .mint => true
  | .withdraw | .redeem => false

/-- Each direction uses positive, unsigned journal columns. -/
structure Flow where
  assetsIn : Nat := 0
  assetsOut : Nat := 0
  issued : Nat := 0
  burned : Nat := 0
  deriving Repr, DecidableEq

def quote (p u : Nat) (op : Op) (n : Nat) : Flow :=
  match op with
  | .deposit => { assetsIn := n, issued := n*p/u }
  | .mint => { assetsIn := ceilDiv (n*u) p, issued := n }
  | .withdraw => { assetsOut := n, burned := ceilDiv (n*p) u }
  | .redeem => { assetsOut := n*u/p, burned := n }

def Flow.result (q : Flow) : Op → Nat
  | .deposit => q.issued
  | .mint => q.assetsIn
  | .withdraw => q.burned
  | .redeem => q.assetsOut

def Flow.gap (q : Flow) (p u : Nat) :=
  q.assetsIn * p + q.burned * u - (q.assetsOut * p + q.issued * u)

def quantum (p u : Nat) : Op → Nat
  | .deposit | .withdraw => u
  | .mint | .redeem => p

/-- Every mutable quote rounds towards the vault. Its retained value
    is strictly smaller than one unit of the token whose amount was solved for. -/
theorem rounding {p u : Nat} (hp : 0 < p) (hu : 0 < u) (op : Op) (n : Nat) :
    let q := quote p u op n
    q.assetsIn * p + q.burned * u = q.assetsOut * p + q.issued * u + q.gap p u ∧
    q.gap p u < quantum p u op := by
  have := floor_bounds (n*p) u hu
  have := floor_bounds (n*u) p hp
  have := ceil_bounds (n*p) u hu
  have := ceil_bounds (n*u) p hp
  cases op <;> simp [quote, quantum, Flow.gap, Nat.add_mul] at * <;> omega

private theorem product_fits {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) :
    a*b < 2^256 := by
  have h := Nat.mul_le_mul (show a ≤ 2^128-1 by omega) (show b ≤ 2^128-1 by omega)
  omega

/-- For the CLI input widths, each quoted amount fits in an ABI word.
    The shared supply still needs its own overflow check. -/
theorem quote_fits {n p u : Nat} (hn : n < 2^128) (hp : 0 < p) (hu : 0 < u)
    (hpl : p < 2^128) (hul : u < 2^128) (op : Op) :
    let q := quote p u op n
    q.assetsIn < 2^256 ∧ q.assetsOut < 2^256 ∧ q.issued < 2^256 ∧ q.burned < 2^256 := by
  have up {x d : Nat} (h : 0 < d) : ceilDiv x d ≤ x :=
    (ceil_le h).mpr (Nat.le_mul_of_pos_right x h)
  have := product_fits hn hpl
  have := product_fits hn hul
  have := Nat.div_le_self (n*p) u
  have := Nat.div_le_self (n*u) p
  have := up (x := n*u) hp
  have := up (x := n*p) hu
  cases op <;> simp only [quote] <;> omega

/-- Issue through one entry, redeem the entire lot through another.
    This bounds a pair of quotes, with no promise of exit liquidity. -/
theorem cross_entry {p u r : Nat} (hp : 0 < p) (hu : 0 < u) (hr : 0 < r) (n : Nat) :
    let i := quote p u .deposit n
    let o := quote r u .redeem i.issued
    n*p = o.assetsOut*r + i.gap p u + o.gap r u ∧
    o.assetsOut*r ≤ n*p ∧ n*p < o.assetsOut*r + u + r := by
  have hi := rounding hp hu .deposit n
  have ho := rounding hr hu .redeem (quote p u .deposit n).issued
  simp [quote, quantum] at hi ho ⊢
  omega

end Vault.Multi
