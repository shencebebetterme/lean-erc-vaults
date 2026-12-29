import Vault.Cancel.History
import Vault.Accrual.Abi

/-!
Single-controller deposits at two shares per asset. A fixed owner funds
requests. A distinct receiver gets all share claims and asset refunds.
The local escrow starts with enough shares for the entire owner balance.
No token is minted or burned during the recorded interval.
-/
namespace Vault.Custody
open Vault.Cancel (Command Receipt Row Totals move update)
open Vault.Accrual.Abi (Call)

def capital : Nat := 1000
def reserve : Nat := 2 * capital

-- Same fixed addresses as tests/custody/compare.mjs.
def hub := 0x1111111111111111111111111111111111111111
def owner := 0x2222222222222222222222222222222222222222
def receiver := 0x3333333333333333333333333333333333333333

inductive Action
  | request (assets : Nat)
  | cancel
  | settle (filled cancelled : Nat)
  | claim (assets : Nat)
  | refund
  deriving DecidableEq

def command : Action → Command
  | .request n => .request owner n
  | .cancel => .cancel owner
  | .settle f c => .settle f c
  | .claim n => .claim owner receiver n
  | .refund => .claimCancel owner receiver

structure State where
  row : Row := {}
  totals : Totals := {}

/-- The wallet balance is checked by AsyncVault before the manager
    sees the request. All other actions go straight to the ID-zero book. -/
def funded (s : State) : Action → Bool
  | .request n => decide (s.totals.posted + n ≤ capital)
  | _ => true

/-- None means insufficient funds. The manager returns claims in
    asset-equivalent units, which the ABI layer converts into shares. -/
def transition (s : State) (a : Action) : Option Receipt × State :=
  if funded s a then
    let (ret, row) := move s.row (command a)
    (some ret, ⟨row, update s.totals (command a) ret⟩)
  else (none, s)

/-- An admissible callback never exceeds the outstanding request.
    Out-of-scope messages do not count as observed EVM reverts. -/
def supported (s : State) : Action → Bool
  | .request n | .claim n => decide (n < 2^64)
  | .settle f c => decide (f < 2^64 ∧ c < 2^64 ∧ f + c ≤ s.row.pending)
  | _ => true

structure Reading where
  row : Row
  maxMint : Nat
  ownerAssets : Nat
  escrowAssets : Nat
  receiverAssets : Nat
  escrowShares : Nat
  receiverShares : Nat
  assetSupply : Nat
  shareSupply : Nat
  deriving DecidableEq

def snapshot (s : State) : Reading :=
  let t := s.totals
  ⟨s.row, 2 * s.row.ready, capital - t.posted, t.posted - t.returned,
    t.returned, reserve - 2 * t.claimed, 2 * t.claimed, capital, reserve⟩

structure Frame where
  action : Action
  success : Bool
  call : Call
  after : Reading
  deriving DecidableEq

structure Record where
  initial : Reading
  steps : List Frame
  deriving DecidableEq

def Safe (s : State) := Cancel.Safe s.row s.totals ∧ s.totals.posted ≤ capital

theorem start_safe : Safe {} := by
  simp [Safe, Cancel.Safe, Cancel.limit]

theorem transition_safe {s : State} (hs : Safe s) (a : Action) :
    Safe (transition s a).2 := by
  unfold transition
  split
  · rename_i hf
    refine ⟨Cancel.move_safe hs.1 _, ?_⟩
    have hc := hs.2
    cases a <;> simp only [command, funded, decide_eq_true_eq] at *
    all_goals unfold update
    all_goals split <;> simp_all
  · exact hs

def success : Option Receipt → Bool
  | some (.ok _) => true
  | _ => false

/-- A failed funding check or manager revert preserves both balances
    and the outstanding cancellation, including its accounting history. -/
theorem rollback {s : State} {a : Action} (h : success (transition s a).1 = false) :
    (transition s a).2 = s := by
  unfold transition at *
  split
  case isFalse => rfl
  rename_i hf
  rw [ite_eq_left hf] at h
  cases hm : move s.row (command a) with
  | mk ret row =>
    rw [hm] at h
    cases ret with
    | ok _ => contradiction
    | reject _ => rw [Cancel.move_reject hm]; rfl

end Vault.Custody
