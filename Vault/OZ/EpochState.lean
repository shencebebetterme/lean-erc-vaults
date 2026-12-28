import Vault.OZ.EpochAccounting

namespace Vault.OZ.Epoch
open Admin

/-- ERC7540ManualEpochMock with zero temporary share custody. -/
structure State where
  reserve : Nat
  wallets : Balances
  shares : Balances := {}
  dep : Book := [{}]
  red : Book := [{}]
  operators : Bool × Bool := (false,false)
  deriving Repr, DecidableEq

def State.authorized (s : State) : Controller → Bool
  | .alice => s.operators.1
  | .bob => s.operators.2

def State.cash (s : State) := s.reserve + s.wallets.total
def State.debt (s : State) := unpriced s.dep + outputs s.red
def State.totalAssets (s : State) := s.reserve - s.debt
def State.outstanding (s : State) := s.shares.total + unpriced s.red + outputs s.dep

def State.Safe (s : State) :=
  s.debt ≤ s.reserve ∧ 0 < s.dep.length ∧ s.dep.length = s.red.length

inductive Action where
  | bumpEpoch
  | fulfillDeposit (epoch shares : Nat)
  | fulfillRedeem (epoch assets : Nat)
  | setOperator (enabled : Bool)
  | requestDeposit (assets : Nat)
  | requestRedeem (shares : Nat)
  | claimDeposit (s : Side) (amount : Nat)
  | claimRedeem (s : Side) (amount : Nat)
  deriving Repr

structure Event where
  op : Action
  who : Controller := .alice
  viaOperator : Bool := false
  deriving Repr

/-- Owner and receiver are the controller. The optional operator is the peer.
    Both request methods in this strategy check the controller even for zero. -/
def allowed (s : State) (e : Event) : Bool :=
  match e.op with
  | .bumpEpoch | .fulfillDeposit .. | .fulfillRedeem .. | .setOperator _ => !e.viaOperator
  | _ => !e.viaOperator || s.authorized e.who

def act (s : State) (c : Controller) (op : Action) : Option (Nat × State) := do
  match op with
  | .bumpEpoch =>
    return (0, {s with dep := s.dep ++ [{}], red := s.red ++ [{}]})
  | .fulfillDeposit i y =>
    let bs ← fulfill i y s.dep
    return (0, {s with dep := bs})
  | .fulfillRedeem i y =>
    let bs ← fulfill i y s.red
    let t := {s with red := bs}
    guard (t.debt ≤ t.reserve)
    return (0, t)
  | .setOperator v =>
    let ops := if c = .alice then (v,s.operators.2) else (s.operators.1,v)
    return (1, {s with operators := ops})
  | .requestDeposit x =>
    guard (x ≤ s.wallets.get c)
    let bs ← post c x s.dep
    return (s.dep.length, {s with reserve := s.reserve+x, wallets := s.wallets.sub c x, dep := bs})
  | .requestRedeem x =>
    guard (x ≤ s.shares.get c)
    let bs ← post c x s.red
    return (s.red.length, {s with shares := s.shares.sub c x, red := bs})
  | .claimDeposit side x =>
    let r ← claim c side s.dep x
    return (r.claim.result side, {s with shares := s.shares.add c r.claim.paid, dep := r.next})
  | .claimRedeem side x =>
    let r ← claim c side s.red x
    guard (r.claim.paid ≤ s.reserve)
    return (r.claim.result side,
      {s with wallets := s.wallets.add c r.claim.paid, reserve := s.reserve-r.claim.paid, red := r.next})

def execute (s : State) (e : Event) : Option Nat × State :=
  match if allowed s e then act s e.who e.op else none with
  | some (v,t) => (some v,t)
  | none => (none,s)

theorem claim_totals {bs : Book} {c : Controller} {s : Side} {n : Nat} {r : Drain}
    (h : claim c s bs n = some r) :
    unpriced r.next = unpriced bs ∧
    outputs r.next + r.claim.paid + r.released = outputs bs ∧ r.next.length = bs.length := by
  have ha := claim_accounted h
  simp [claim] at h
  obtain ⟨_, rfl⟩ := h
  exact ⟨drain_unpriced .., ha.2.2⟩

theorem act_cash {s t : State} {c : Controller} {op : Action} {v : Nat}
    (h : act s c op = some (v,t)) : t.cash = s.cash := by
  cases op <;> simp [act, guard, Option.bind_eq_some_iff] at h <;>
    grind [State.cash, add_total, sub_total]

theorem act_safe {s t : State} {c : Controller} {op : Action} {v : Nat}
    (hs : s.Safe) (h : act s c op = some (v,t)) : t.Safe := by
  cases op with
  | bumpEpoch =>
    simp [act] at h
    obtain ⟨_, rfl⟩ := h
    simpa [State.Safe, State.debt, unpriced, outputs, Batch.unpriced, Batch.total,
      Balances.total] using And.intro hs.1 hs.2.2
  | _ =>
    simp [act, guard, Option.bind_eq_some_iff] at h
    grind [State.Safe, State.debt, → post_totals, → claim_totals,
      → closed_only, → fulfill_unpriced]

theorem trace_safe (s : State) (es : List Event) (hs : s.Safe) :
    let t := es.foldl (fun q e => (execute q e).2) s
    t.Safe ∧ t.cash = s.cash := by
  induction es generalizing s with
  | nil => exact ⟨hs,rfl⟩
  | cons e es ih =>
    by_cases ha : allowed s e
    · cases h : act s e.who e.op with
      | none => simpa [execute, ha, h] using ih s hs
      | some p =>
        obtain ⟨v,t⟩ := p
        have ht := ih t (act_safe hs h)
        simpa [execute, ha, h] using And.intro ht.1 (ht.2.trans (act_cash h))
    · simpa [execute, ha] using ih s hs

/-- Released deposit residue stops counting as an outstanding share promise. -/
theorem mint_residue (s : State) (c : Controller) (side : Side) (n : Nat) (r : Drain)
    (h : claim c side s.dep n = some r) :
    let t := {s with shares := s.shares.add c r.claim.paid, dep := r.next}
    t.outstanding + r.released = s.outstanding ∧ t.totalAssets = s.totalAssets := by
  obtain ⟨hu, ho, _⟩ := claim_totals h
  simp only [State.outstanding, State.totalAssets, State.debt, add_total, hu, and_true]
  omega

/-- Released redemption residue becomes available to the vault. -/
theorem withdrawal_residue (s : State) (c : Controller) (side : Side) (n : Nat) (r : Drain)
    (hs : s.Safe) (h : claim c side s.red n = some r) :
    let t := {s with
      wallets := s.wallets.add c r.claim.paid,
      reserve := s.reserve-r.claim.paid, red := r.next}
    t.totalAssets = s.totalAssets + r.released ∧ t.outstanding = s.outstanding := by
  obtain ⟨hu, ho, _⟩ := claim_totals h
  unfold State.Safe State.debt at hs
  simp only [State.outstanding, State.totalAssets, State.debt, hu, and_true]
  omega

end Vault.OZ.Epoch
