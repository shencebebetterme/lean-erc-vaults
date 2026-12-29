import Std

/-!
An ERC-7887 profile for a single ID-zero vault. One key per controller
and direction. Quantities are in input units. At par, a normal claim
pays the same number of output units, and a refund pays input units.
The CLI interprets settlements as authenticated, already matched callbacks.
-/
namespace Vault.Cancel

inductive Side
  | deposit | redeem
  deriving Repr, DecidableEq

structure Key where
  controller : Nat
  side : Side
  deriving Repr, DecidableEq

structure Row where
  pending : Nat := 0
  ready : Nat := 0
  refund : Nat := 0
  locked : Bool := false
  deriving Repr, DecidableEq

inductive Command
  | request (caller amount : Nat)
  | cancel (caller : Nat)
  | settle (filled cancelled : Nat)
  | claim (caller receiver amount : Nat)
  | claimCancel (caller receiver : Nat)
  deriving Repr, DecidableEq

def Command.caller : Command → Option Nat
  | .request c _ | .cancel c | .claim c _ _ | .claimCancel c _ => some c
  | .settle _ _ => none

inductive Event
  | setOperator (controller operator : Nat) (enabled : Bool)
  | act (key : Key) (cmd : Command)
  deriving Repr, DecidableEq

inductive Fault
  | selfOperator | unauthorized | zero | overflow | pendingCancellation
  | noPending | noCancellation | excessSettlement | excessClaim
  deriving Repr, DecidableEq

inductive Receipt
  | ok (amount : Nat)
  | reject (fault : Fault)
  deriving Repr, DecidableEq

def limit := 2^128

/-- A cancellation covers the entire pending balance. A partial reply may
unlock one portion for a normal claim and another for a refund. Only a
separate pull can pay either portion. Empty refund pulls return zero. -/
def move (r : Row) : Command → Receipt × Row
  | .request _ n =>
    if n = 0 then (.reject .zero, r)
    else if r.locked then (.reject .pendingCancellation, r)
    else if r.pending + n ≥ limit then (.reject .overflow, r)
    else (.ok 0, { r with pending := r.pending + n })
  | .cancel _ =>
    if r.pending = 0 then (.reject .noPending, r)
    else if r.locked then (.reject .pendingCancellation, r)
    else (.ok 0, { r with locked := true })
  | .settle f c =>
    if r.pending = 0 then (.reject .noPending, r)
    else if c > 0 ∧ r.locked = false then (.reject .noCancellation, r)
    else if f + c > r.pending then (.reject .excessSettlement, r)
    else if r.ready + f ≥ limit ∨ r.refund + c ≥ limit then (.reject .overflow, r)
    else (.ok 0, ⟨r.pending - (f + c), r.ready + f, r.refund + c,
      r.locked && decide (f + c < r.pending)⟩)
  | .claim _ _ n =>
    if n > r.ready then (.reject .excessClaim, r)
    else (.ok n, { r with ready := r.ready - n })
  | .claimCancel _ _ =>
    (.ok r.refund, { r with refund := 0 })

structure Book where
  rows : List (Key × Row) := []
  approvals : List (Nat × Nat) := []
  deriving Repr, DecidableEq

def Book.get (s : Book) (k : Key) :=
  (s.rows.lookup k).getD ({} : Row)

def Book.put (s : Book) (k : Key) (r : Row) : Book :=
  { s with rows := (k, r) :: s.rows.filter (fun p => p.1 != k) }

def Book.authorized (s : Book) (controller caller : Nat) : Bool :=
  controller == caller || s.approvals.contains (controller, caller)

def Book.allowed (s : Book) (k : Key) (cmd : Command) : Bool :=
  match cmd.caller with
  | some caller => s.authorized k.controller caller
  | none => true

/-- Without a third-party share allowance, Centrifuge rejects an unapproved
    redemption at the share transfer. The amount and lock checks run earlier.
    This changes only the diagnostic when the same call violates two rules. -/
def denial (s : Book) (k : Key) (cmd : Command) : Fault :=
  match k.side, cmd with
  | .redeem, .request .. =>
    match (move (s.get k) cmd).1 with
    | .reject err => err
    | .ok _ => .unauthorized
  | _, _ => .unauthorized

/-- Approvals use the controller as sender. Unknown keys read as empty.
Every rejected call leaves both the ledger and the approval set intact. -/
def execute (s : Book) : Event → Receipt × Book
  | .setOperator c o enabled =>
    if c = o then (.reject .selfOperator, s) else
    let rest := s.approvals.filter (· != (c, o))
    (.ok 0, { s with approvals := if enabled then (c, o) :: rest else rest })
  | .act k cmd =>
    if s.allowed k cmd then
      match move (s.get k) cmd with
      | (.ok n, r) => (.ok n, s.put k r)
      | (.reject err, _) => (.reject err, s)
    else (.reject (denial s k cmd), s)

/-- A journal entry carries the actual result, including rejected calls.
    The row after the call is included only for actions with a direction. -/
structure Frame where
  event : Event
  receipt : Receipt
  row : Option Row
  deriving Repr, DecidableEq

def watch (s : Book) : Event → Option Row
  | .setOperator .. => none
  | .act k _ => some (s.get k)

structure Trace where
  book : Book := {}
  newest : List Frame := []
  deriving Repr, DecidableEq

def step (t : Trace) (e : Event) : Trace :=
  let (result, s) := execute t.book e
  ⟨s, ⟨e, result, watch s e⟩ :: t.newest⟩

def replay (es : List Event) := es.foldl step ({} : Trace)

end Vault.Cancel
