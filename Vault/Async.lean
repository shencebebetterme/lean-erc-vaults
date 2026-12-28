import Vault.Sync

namespace Vault.Async

/-- All four counters use input units. A claim pays the difference in cumulative output. -/
structure Row where
  controller : Nat
  total : Nat := 0
  pending : Nat := 0
  ready : Nat := 0
  claimed : Nat := 0
  deriving Repr, DecidableEq

def Row.balanced (r : Row) := r.total = r.pending + r.ready + r.claimed

def Row.add (r : Row) (x : Nat) : Row :=
  { r with total := r.total+x, pending := r.pending+x }

def Row.take (r : Row) (x : Nat) : Row :=
  { r with ready := r.ready-x, claimed := r.claimed+x }

def Row.release (r : Row) (n d : Nat) : Row :=
  let x := r.pending*n/d
  { r with pending := r.pending-x, ready := r.ready+x }

/-- One direction and one request ID per book. Rate uses output units per input unit. -/
structure Book where
  closed : Bool := false
  rows : List Row := []
  deriving Repr, DecidableEq

def Book.get (b : Book) (c : Nat) :=
  (b.rows.find? (·.controller == c)).getD { controller := c }

def Book.put (b : Book) (r : Row) : Book :=
  { b with rows := r :: b.rows.filter (·.controller != r.controller) }

theorem read_after_write (b : Book) (r : Row) : (b.put r).get r.controller = r := by
  simp [Book.get, Book.put]

theorem owner (b : Book) (c : Nat) : (b.get c).controller = c := by
  unfold Book.get
  cases h : b.rows.find? (·.controller == c) with
  | none => rfl
  | some r => simpa using List.find?_some h

inductive Event where
  | request (controller amount : Nat)
  | fill (target : Option Nat) (num den : Nat)
  | claim (controller amount : Nat)
  deriving Repr

def selected (target : Option Nat) (r : Row) := target.isNone || target == some r.controller

def step (id : Nat) (b : Book) : Event → Option Book
  | .request c x =>
    if x > 0 ∧ (id = 0 ∨ b.closed = false) then some (b.put ((b.get c).add x)) else none
  | .claim c x =>
    if 0 < x ∧ x ≤ (b.get c).ready then some (b.put ((b.get c).take x)) else none
  | .fill target n d =>
    if (target.isSome = true ↔ id = 0) ∧ 0 < n ∧ n ≤ d ∧
       b.rows.any (fun r => selected target r && r.pending > 0) ∧
       b.rows.all (fun r => !selected target r || r.pending*n%d == 0) then
      some ⟨true, b.rows.map (fun r => if selected target r then r.release n d else r)⟩
    else none

def Balanced (b : Book) := ∀ r ∈ b.rows, r.balanced

theorem get_balanced {b : Book} (h : Balanced b) (c : Nat) : (b.get c).balanced := by
  unfold Book.get
  cases h' : b.rows.find? (·.controller == c) with
  | none => rfl
  | some _ => exact h _ (List.mem_of_find?_eq_some h')

theorem put_balanced {b : Book} (h : Balanced b) {r : Row} (hr : r.balanced) :
    Balanced (b.put r) := by
  intro s hs
  simp [Book.put] at hs
  rcases hs with rfl | ⟨h', _⟩
  · exact hr
  · exact h _ h'

theorem release_balanced (r : Row) (h : r.balanced) {n d : Nat} (hn : 0 < n) (hd : n ≤ d) :
    (r.release n d).balanced := by
  have bound : r.pending*n/d ≤ r.pending :=
    Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ hd))
      (Nat.le_of_eq (Nat.mul_div_cancel _ (by omega)))
  simp only [Row.balanced, Row.release] at *
  omega

theorem step_balanced {id : Nat} {b b' : Book} {e : Event} (h : Balanced b)
    (s : step id b e = some b') : Balanced b' := by
  cases e with
  | request c x =>
    simp [step] at s
    obtain ⟨_, rfl⟩ := s
    apply put_balanced h
    have := get_balanced h c
    simp only [Row.balanced, Row.add] at *
    omega
  | claim c x =>
    simp [step] at s
    obtain ⟨⟨_, hx⟩, rfl⟩ := s
    apply put_balanced h
    have := get_balanced h c
    simp only [Row.balanced, Row.take] at *
    omega
  | fill target n d =>
    simp [step] at s
    obtain ⟨⟨_, hn, hd, _⟩, rfl⟩ := s
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    split
    · exact release_balanced _ (h _ ha) hn hd
    · exact h _ ha

theorem trace_balanced {id : Nat} {es : List Event} {b b' : Book}
    (h : Balanced b) (s : es.foldlM (step id) b = some b') : Balanced b' := by
  induction es generalizing b with
  | nil => simp at s; exact s ▸ h
  | cons e es ih =>
    simp only [List.foldlM_cons] at s
    cases he : step id b e with
    | none => simp [he] at s
    | some v => exact ih (step_balanced h he) (by simpa [he] using s)

end Vault.Async
