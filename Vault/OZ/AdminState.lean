import Vault.OZ.Admin

namespace Vault.OZ.Admin

structure Account where
  wallet : Nat
  shares : Nat := 0
  dep : Bucket := {}
  red : Bucket := {}
  operator : Bool := false
  deriving Repr, DecidableEq

/-- Assets reserved for pending deposits and for redemptions already priced. -/
def Account.debt (a : Account) := a.dep.pending + a.red.owed

/-- Burned but unpriced redeems and unminted deposit shares still count. -/
def Account.outstanding (a : Account) := a.shares + a.red.pending + a.dep.owed

structure State where
  reserve : Nat
  alice : Account
  bob : Account
  deriving Repr, DecidableEq

def State.pendingDeposits (s : State) :=
  s.alice.dep.pending + s.alice.dep.ready + s.bob.dep.pending + s.bob.dep.ready

def State.pendingRedeems (s : State) :=
  s.alice.red.pending + s.alice.red.ready + s.bob.red.pending + s.bob.red.ready

def State.totalSupply (s : State) := s.alice.shares + s.bob.shares

def State.totalAssets (s : State) :=
  s.reserve + (s.alice.dep.ready + s.bob.dep.ready) -
  (s.alice.red.owed + s.bob.red.owed) - s.pendingDeposits

def State.outstanding (s : State) :=
  s.totalSupply + s.pendingRedeems + (s.alice.dep.owed + s.bob.dep.owed) -
  (s.alice.red.ready + s.bob.red.ready)

def State.Solvent (s : State) := s.alice.debt + s.bob.debt ≤ s.reserve

instance (s : State) : Decidable s.Solvent := by unfold State.Solvent; infer_instance

theorem solvent_iff (s : State) :
    s.Solvent ↔ s.pendingDeposits + (s.alice.red.owed + s.bob.red.owed) ≤
      s.reserve + (s.alice.dep.ready + s.bob.dep.ready) := by
  unfold State.Solvent Account.debt State.pendingDeposits
  omega

theorem effective_assets {s : State} (h : s.Solvent) :
    s.totalAssets + s.alice.debt + s.bob.debt = s.reserve := by
  unfold State.totalAssets State.pendingDeposits
  unfold State.Solvent at h
  unfold Account.debt at *
  omega

theorem effective_shares (s : State) :
    s.outstanding = s.alice.outstanding + s.bob.outstanding := by
  unfold State.outstanding State.totalSupply State.pendingRedeems Account.outstanding
  omega

inductive Call where
  | setOperator (enabled : Bool)
  | requestDeposit (assets : Nat)
  | requestRedeem (shares : Nat)
  | fulfillDeposit (assets shares : Nat)
  | fulfillRedeem (shares assets : Nat)
  | claimDeposit (side : Side) (amount : Nat)
  | claimRedeem (side : Side) (amount : Nat)
  deriving Repr

/-- Each controller owns and receives their own tokens. The other address can
    be authorized as their operator. There is no separate ERC20 share allowance. -/
def allowed (a : Account) (viaOperator : Bool) (op : Call) : Bool :=
  match op with
  | .setOperator _ | .fulfillDeposit .. | .fulfillRedeem .. => !viaOperator
  | .requestRedeem 0 => true
  | _ => !viaOperator || a.operator

def act (a : Account) (r : Nat) (op : Call) : Option (Nat × Nat × Account) := do
  match op with
  | .setOperator b => return (1, r, { a with operator := b })
  | .requestDeposit x =>
    guard (x ≤ a.wallet)
    return (0, r+x, { a with wallet := a.wallet-x, dep := a.dep.request x })
  | .requestRedeem x =>
    guard (x ≤ a.shares)
    return (0, r, { a with shares := a.shares-x, red := a.red.request x })
  | .fulfillDeposit x y =>
    let b ← a.dep.fill x y
    return (0, r, { a with dep := b })
  | .fulfillRedeem x y =>
    let b ← a.red.fill x y
    return (0, r, { a with red := b })
  | .claimDeposit side n =>
    let d ← a.dep.price side n
    return (d.result side, r, { a with dep := a.dep.consume d, shares := a.shares+d.paid })
  | .claimRedeem side n =>
    let d ← a.red.price side n
    guard (d.paid ≤ r)
    return (d.result side, r-d.paid, { a with red := a.red.consume d, wallet := a.wallet+d.paid })

inductive Controller where
  | alice | bob
  deriving Repr, DecidableEq

def State.account (s : State) : Controller → Account
  | .alice => s.alice
  | .bob => s.bob

def State.put (s : State) (who : Controller) (r : Nat) (a : Account) : State :=
  match who with
  | .alice => ⟨r, a, s.bob⟩
  | .bob => ⟨r, s.alice, a⟩

structure Event where
  who : Controller
  op : Call
  viaOperator : Bool := false
  deriving Repr

/-- The solvency guard matters on fulfillRedeem. From a solvent snapshot
    every other accepted call preserves that inequality by construction. -/
def step (s : State) (e : Event) : Option (Nat × State) := do
  let a := s.account e.who
  guard (allowed a e.viaOperator e.op)
  let (result, r, u) ← act a s.reserve e.op
  let t := s.put e.who r u
  guard t.Solvent
  return (result, t)

def execute (s : State) (e : Event) : Option Nat × State :=
  match step s e with
  | none => (none, s)
  | some (n,t) => (some n,t)

def State.cash (s : State) := s.reserve + s.alice.wallet + s.bob.wallet

theorem act_cash {a u : Account} {r n v : Nat} {op : Call}
    (h : act a r op = some (v,n,u)) : n + u.wallet = r + a.wallet := by
  cases op <;> simp [act, Option.bind_eq_some_iff, guard] at h <;> grind

theorem act_debt {a u : Account} {r n v : Nat} {op : Call}
    (h : act a r op = some (v,n,u)) (hno : ∀ x y, op ≠ .fulfillRedeem x y) :
    u.debt + r ≤ a.debt + n := by
  cases op <;> simp [act, Option.bind_eq_some_iff, guard, fill_iff] at h
  all_goals grind [Account.debt, Bucket.consume, Bucket.request, → price_bounded]

theorem step_iff (s t : State) (e : Event) (v : Nat) :
    step s e = some (v,t) ↔
      allowed (s.account e.who) e.viaOperator e.op ∧
      (∃ r a, act (s.account e.who) s.reserve e.op = some (v,r,a) ∧
        s.put e.who r a = t) ∧ t.Solvent := by
  simp [step, Option.bind_eq_some_iff, guard]
  grind

theorem step_cash {s t : State} {e : Event} {v : Nat}
    (h : step s e = some (v,t)) : t.cash = s.cash := by
  obtain ⟨_, ⟨r, a, hh, rfl⟩, _⟩ := (step_iff ..).mp h
  have := act_cash hh
  cases he : e.who <;> simp [he, State.put, State.cash, State.account] at * <;> omega

theorem isolation {s t : State} {e : Event} {v : Nat} (h : step s e = some (v,t))
    (other : Controller) (hd : other ≠ e.who) : t.account other = s.account other := by
  obtain ⟨_, ⟨_, _, _, rfl⟩, _⟩ := (step_iff ..).mp h
  cases other <;> cases he : e.who <;> simp_all [State.put, State.account]

theorem trace_safe (s : State) (es : List Event) (h : s.Solvent) :
    let t := es.foldl (fun q e => (execute q e).2) s
    t.Solvent ∧ t.cash = s.cash := by
  induction es generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons e es ih =>
    simp only [List.foldl_cons]
    unfold execute
    split
    · exact ih s h
    next v t hs =>
      have ht := ih t ((step_iff ..).mp hs).2.2
      exact ⟨ht.1, ht.2.trans (step_cash hs)⟩


theorem solvent_preserved {s : State} {who : Controller} {a : Account} {r v : Nat}
    {op : Call} (hs : s.Solvent) (h : act (s.account who) s.reserve op = some (v,r,a))
    (hno : ∀ x y, op ≠ .fulfillRedeem x y) : (s.put who r a).Solvent := by
  have hh := act_debt h hno
  cases who <;> simp [State.put, State.Solvent, State.account] at * <;> omega

/-- Only fulfillment changes the conversion rate in this custody model. -/
theorem act_rate {a u : Account} {r n v : Nat} {op : Call}
    (h : act a r op = some (v,n,u))
    (hno : ∀ x y, op ≠ .fulfillDeposit x y ∧ op ≠ .fulfillRedeem x y) :
    u.debt + r = a.debt + n ∧ u.outstanding = a.outstanding := by
  cases op <;> simp [act, Option.bind_eq_some_iff, guard] at h
  all_goals grind [Account.debt, Account.outstanding, Bucket.request, → consume_exact]

theorem rate_stable {s t : State} {e : Event} {v : Nat} (hs : s.Solvent)
    (h : step s e = some (v,t))
    (hno : ∀ x y, e.op ≠ .fulfillDeposit x y ∧ e.op ≠ .fulfillRedeem x y) :
    t.totalAssets = s.totalAssets ∧ t.outstanding = s.outstanding := by
  obtain ⟨_, ⟨r, a, hh, rfl⟩, ht⟩ := (step_iff ..).mp h
  have := act_rate hh hno
  have hi := effective_assets hs
  have hj := effective_assets ht
  rw [effective_shares, effective_shares]
  cases he : e.who <;> simp only [he, State.put, State.account] at * <;> omega

end Vault.OZ.Admin
