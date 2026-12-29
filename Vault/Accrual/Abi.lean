import Vault.Accrual.Ledger

/-!
ABI words for tests/oz/Accrual.sol on the pinned local EVM. The sender and
first two deployment addresses are fixed by the fixture's creation order.
These are constants of this test profile, not live-chain identity claims.
-/
namespace Vault.Accrual.Abi

def user := 0x1111111111111111111111111111111111111111
def treasury := 0x3333333333333333333333333333333333333333
def asset := 0x8f7a45ebde059392e46a46dcc14ab24681a961ea
def vault := 0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4

def transferTopic := 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef
def depositTopic := 0xdcbc1c05240f31ff3ad067ef1ee35ce4997762752e3a095284754544f4c709d7

structure Log where
  emitter : Nat
  topics : List Nat
  words : List Nat
  deriving DecidableEq

inductive Output where
  | empty
  | word (amount : Nat)
  | revert (selector : Nat)
  deriving DecidableEq

structure Call where
  sender : Nat
  recipient : Nat
  selector : Nat
  args : List Nat
  output : Output
  logs : List Log
  deriving DecidableEq

def transfer (token src dst amount : Nat) : Log :=
  ⟨token, [transferTopic, src, dst], [amount]⟩

def deposit (capital : Nat) : Call :=
  ⟨user, vault, 0x6e553f65, [capital, user], .word capital,
    [transfer asset user vault capital, transfer vault 0 user capital,
     ⟨vault, [depositTopic, user, user], [capital, capital]⟩]⟩

/-- ERC20Mock logs even zero-value transfers. The bonus transfer is conditional
on crossing the mark, not on whether the floored fee is positive. -/
def checkpoint (r : Rates) (b : Book) (t : Tick) : Call :=
  let args := [t.time, t.loss]
  if valid r b t then
    let logs := [transfer asset 0 vault (gain r b t), transfer asset vault 0 t.loss,
      transfer asset vault treasury (charge r b t)]
    let bonus := if b.mark < value r b t then
        [transfer asset vault treasury (incentive r b t)] else []
    ⟨user, vault, 0x55116a3c, args, .empty, logs ++ bonus⟩
  else
    ⟨user, vault, 0x55116a3c, args, .revert 0x0f0f97d1, []⟩

def calls (r : Rates) (b : Book) : List Tick → List Call
  | [] => []
  | t :: ts => checkpoint r b t :: calls r (step r b t).2 ts

/-- Sum only transfers of the underlying asset from the vault to the fee recipient. -/
def paid (e : Log) : Nat :=
  if e.emitter = asset ∧ e.topics = [transferTopic, vault, treasury] then
    e.words.headD 0 else 0

def receipts (c : Call) : Nat := (c.logs.map paid).sum

theorem checkpoint_receipts (r : Rates) (b : Book) (t : Tick) :
    b.management + b.performance + receipts (checkpoint r b t) =
      (step r b t).2.management + (step r b t).2.performance := by
  unfold checkpoint step
  split
  · by_cases h : b.mark < value r b t
    · simp [h, receipts, paid, transfer, settle, vault, treasury]
      omega
    · have hi := recovery_free r b t (Nat.le_of_not_gt h)
      simp [h, hi, receipts, paid, transfer, settle, vault, treasury]
      omega
  · simp [receipts]

theorem all_receipts (r : Rates) (b : Book) (ts : List Tick) :
    b.management + b.performance + ((calls r b ts).map receipts).sum =
      (finish r b ts).management + (finish r b ts).performance := by
  induction ts generalizing b with
  | nil => simp [calls, finish]
  | cons t ts ih =>
    rw [calls, List.map_cons, List.sum_cons, ← Nat.add_assoc, checkpoint_receipts]
    exact ih _

def finalTreasury (rows : List Reading) := rows.foldl (fun _ row => row.2.2) 0

/-- Reconcile the last actual balance read with independent receipt logs. -/
theorem treasury_balance (r : Rates) (time capital : Nat) (ts : List Tick) :
    ((calls r (start time capital) ts).map receipts).sum =
      finalTreasury (readings r time capital ts) := by
  have aux (b : Book) (xs : List Tick) :
      ((replay r b xs).map fun f => (f, capital, f.2.management + f.2.performance)).foldl
        (fun _ row => row.2.2) (b.management + b.performance) =
        (finish r b xs).management + (finish r b xs).performance := by
    induction xs generalizing b with
    | nil => rfl
    | cons t ts ih => exact ih _
  apply Eq.trans _ (aux (start time capital) ts).symm
  simpa only [start, Nat.zero_add] using all_receipts r (start time capital) ts

end Vault.Accrual.Abi
