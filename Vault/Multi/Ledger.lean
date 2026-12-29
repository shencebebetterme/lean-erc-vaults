import Vault.Multi.Market

namespace Vault.Multi

structure Call where
  vault : Nat
  op : Op
  amount : Nat
  caller : Nat
  receiver : Nat
  owner : Nat
  deriving Repr, DecidableEq

/-- Only the caller pays assets on entry. Exit assets go to the receiver. -/
def Call.wallet (c : Call) := if c.op.isEntry then c.caller else c.receiver
def Call.holder (c : Call) := if c.op.isEntry then c.receiver else c.owner

inductive Fault
  | unknownVault | unknownUser | unauthorized | funds | shares | liquidity | overflow
  deriving Repr, DecidableEq

inductive Receipt
  | ok (flow : Flow)
  | reject (fault : Fault)
  deriving Repr, DecidableEq

/-- Keys of `cash` are (asset, account). Share balances have *no entry key*.
    Supply and accumulated rounding value are tracked independently of sums. -/
structure Ledger where
  cash : Nat × Nat → Nat
  reserve : Nat → Nat := fun _ => 0
  shares : Nat → Nat := fun _ => 0
  supply : Nat := 0
  dust : Nat := 0

abbrev Seed := List ((Nat × Nat) × Nat)
def opening (funds : Seed) : Ledger := { cash := fun k => (funds.lookup k).getD 0 }

def setAt {α : Type} [DecidableEq α] (f : α → Nat) (k : α) (n : Nat) :=
  fun x => if x = k then n else f x

/-- This profile has no delegated share approvals. Inputs are normalized
    from direct owner exits or deliberately unauthorized attempts. -/
def check (m : Market) (b : Ledger) (c : Call) (e : Entry) (q : Flow) : Option Fault :=
  if c.wallet ∉ m.users ∨ c.holder ∉ m.users then some .unknownUser
  else if c.op.isEntry = false ∧ c.caller ≠ c.owner then some .unauthorized
  else if b.cash (e.asset, c.wallet) < q.assetsIn then some .funds
  else if b.shares c.holder < q.burned ∨ b.supply < q.burned then some .shares
  else if b.reserve e.asset < q.assetsOut then some .liquidity
  else if 2^256 ≤ b.supply + q.issued then some .overflow
  else none

theorem checked {m : Market} {b : Ledger} {c : Call} {e : Entry} {q : Flow}
    (h : check m b c e q = none) :
    c.wallet ∈ m.users ∧ c.holder ∈ m.users ∧
    (c.op.isEntry = false → c.caller = c.owner) ∧ q.assetsIn ≤ b.cash (e.asset, c.wallet) ∧
    q.burned ≤ b.shares c.holder ∧ q.burned ≤ b.supply ∧ q.assetsOut ≤ b.reserve e.asset ∧
    b.supply + q.issued < 2^256 := by
  unfold check at h
  repeat' first | contradiction | split at h
  simp_all

def post (b : Ledger) (c : Call) (e : Entry) (q : Flow) (u : Nat) : Ledger :=
  let k := (e.asset, c.wallet)
  { cash := setAt b.cash k (b.cash k - q.assetsIn + q.assetsOut)
    reserve := setAt b.reserve e.asset (b.reserve e.asset - q.assetsOut + q.assetsIn)
    shares := setAt b.shares c.holder (b.shares c.holder - q.burned + q.issued)
    supply := b.supply - q.burned + q.issued
    dust := b.dust + q.gap e.price u }

def execute (m : Market) (b : Ledger) (c : Call) : Receipt × Ledger :=
  match m.entry c.vault with
  | none => (.reject .unknownVault, b)
  | some e =>
    let q := quote e.price m.unit c.op c.amount
    match check m b c e q with
    | some f => (.reject f, b)
    | none => (.ok q, post b c e q m.unit)

theorem rejected {m : Market} {b : Ledger} {c : Call} {f : Fault}
    (h : (execute m b c).1 = .reject f) : (execute m b c).2 = b := by
  unfold execute at *
  split
  · rfl
  · dsimp only at *
    split <;> simp_all

theorem accepted {m : Market} {b : Ledger} {c : Call} {q : Flow}
    (h : (execute m b c).1 = .ok q) :
    ∃ e, m.entry c.vault = some e ∧ q = quote e.price m.unit c.op c.amount ∧
      check m b c e q = none ∧ (execute m b c).2 = post b c e q m.unit := by
  unfold execute at h
  split at h
  · contradiction
  · rename_i e he
    dsimp only at h
    split at h
    · contradiction
    · rename_i hc
      cases h
      exact ⟨e, he, rfl, hc, by simp [execute, he, hc]⟩

/-- The receiver alone obtains the minted shares, even when someone else
    supplied the input. -/
theorem credit_receiver {m : Market} {b : Ledger} {c : Call} {q : Flow}
    (h : (execute m b c).1 = .ok q) (hin : c.op.isEntry = true) :
    let t := (execute m b c).2
    t.shares c.receiver = b.shares c.receiver + q.issued ∧ t.supply = b.supply + q.issued ∧
    ∀ a, a ≠ c.receiver → t.shares a = b.shares a := by
  obtain ⟨e, _, hq, _, ht⟩ := accepted h
  have hz : q.burned = 0 := by
    rw [hq]
    cases ho : c.op <;> simp [ho, Op.isEntry, quote] at *
  simp [ht, post, setAt, Call.holder, hin, hz]
  intro a ha
  simp [ha]

/-- With no delegated approvals, exits burn from the caller as owner,
    regardless of the destination of the withdrawn asset. -/
theorem debit_owner {m : Market} {b : Ledger} {c : Call} {q : Flow}
    (h : (execute m b c).1 = .ok q) (hout : c.op.isEntry = false) :
    let t := (execute m b c).2
    c.caller = c.owner ∧ t.shares c.owner + q.burned = b.shares c.owner ∧
    t.supply + q.burned = b.supply ∧ ∀ a, a ≠ c.owner → t.shares a = b.shares a := by
  obtain ⟨e, _, hq, hc, ht⟩ := accepted h
  obtain ⟨_, _, auth, _, hs, ht', _⟩ := checked hc
  have hz : q.issued = 0 := by
    rw [hq]
    cases ho : c.op <;> simp [ho, Op.isEntry, quote] at *
  simp [Call.holder, hout] at hs
  simp [ht, post, setAt, Call.holder, hout, hz, auth hout, Nat.sub_add_cancel hs,
    Nat.sub_add_cancel ht']
  intro a ha
  simp [ha]

/-- An accepted call settles the selected asset at the advertised entry
    and leaves every other wallet for that asset untouched. -/
theorem settle_asset {m : Market} {b : Ledger} {c : Call} {q : Flow}
    (h : (execute m b c).1 = .ok q) {e : Entry} (he : m.entry c.vault = some e) :
    let t := (execute m b c).2
    t.cash (e.asset, c.wallet) + q.assetsIn = b.cash (e.asset, c.wallet) + q.assetsOut ∧
    t.reserve e.asset + q.assetsOut = b.reserve e.asset + q.assetsIn ∧
    ∀ x, x ≠ c.wallet → t.cash (e.asset, x) = b.cash (e.asset, x) := by
  obtain ⟨x, hx, _, hc, ht⟩ := accepted h
  cases Option.some.inj (he.symm.trans hx)
  obtain ⟨_, _, _, hf, _, _, hr, _⟩ := checked hc
  simp only [ht, post, setAt, ite_true]
  refine ⟨by omega, by omega, ?_⟩
  intro x ne
  simp [ne]

/-- A different asset retains *both* its reserve and all wallet balances. -/
theorem isolate_asset {m : Market} {b : Ledger} {c : Call} {e : Entry}
    (he : m.entry c.vault = some e) {a : Nat} (ha : a ≠ e.asset) :
    let t := (execute m b c).2
    t.reserve a = b.reserve a ∧ ∀ x, t.cash (a, x) = b.cash (a, x) := by
  simp only [execute, he]
  split <;> simp [post, setAt, ha]

/-- All ERC-20 balances are observed in input order after each call. -/
structure Frame where
  receipt : Receipt
  supply : Nat
  dust : Nat
  reserves : List Nat
  holders : List Nat
  wallets : List (List Nat)
  deriving Repr, DecidableEq

def snapshot (m : Market) (b : Ledger) (r : Receipt) : Frame :=
  ⟨r, b.supply, b.dust, m.entries.map (fun e => b.reserve e.asset), m.users.map b.shares,
    m.entries.map (fun e => m.users.map (fun x => b.cash (e.asset, x)))⟩

structure Journal where
  book : Ledger
  newest : List Frame := []

def step (m : Market) (t : Journal) (c : Call) : Journal :=
  let (r, b) := execute m t.book c
  ⟨b, snapshot m b r :: t.newest⟩

def replay (m : Market) (funds : Seed) (cs : List Call) :=
  cs.foldl (step m) { book := opening funds }

theorem frame_count (m : Market) (funds : Seed) (cs : List Call) :
    (replay m funds cs).newest.reverse.length = cs.length := by
  have h (t : Journal) : (cs.foldl (step m) t).newest.length = t.newest.length + cs.length := by
    induction cs generalizing t with
    | nil => simp
    | cons c cs ih =>
      rw [List.foldl_cons, ih]
      simp [step, Nat.add_comm, Nat.add_left_comm]
  simp [replay, h]

end Vault.Multi
