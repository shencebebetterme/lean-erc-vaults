import Vault.Custody.Ledger

/-! Reconstruct calls and ordered logs of the fixed local Cancun deployment.
    ABI decoding and identification of the deployment are host assumptions. -/
namespace Vault.Custody
open Vault.Cancel (Fault Receipt)
open Vault.Accrual.Abi (Call Log Output transfer depositTopic)

def asset := 0x8f7a45ebde059392e46a46dcc14ab24681a961ea
def share := 0x15452ec016c4dc8c549e7fe6ff4b26324ea8b7a4
def escrow := 0x39c2540cc64c8562269200ee459dc2853aab9d87
def manager := 0xb35b8b030a4bc592ea8ccf3684512ce083f108dc
def vault := 0xe52dd5d8bab96cacde411df0f1fc4d5075eb563c

def requestTopic := 0xbb58420bb8ce44e11b84e214cc0de10ce5e7c24d0355b2815c3d758b514cae72
def cancelTopic := 0x4ae0134aad5d0e98e82f45680facd628ee6b5aa85ad9a85248a7ef47319f8c50
def filledTopic := 0xad23d6d908f14df9b90c8c580954f8a95c4a6e3261e49af08db21e6aaadcd128
def cancelledTopic := 0xe60d0cd4e01ab7d1e0cf1917bddb6779ca8db0fb23138e3b7a4bab6a727b9661
def refundTopic := 0x295a9a8b44c0ac92394b0da92ef469784ff064156f08dab8316760c064c6cd2f

/-- The 81-byte callback payload concatenates tag 4, a right-padded owner,
    then three big-endian uint128 quantities. The share amount spans two
    words. The dynamic tail starts after four ABI head words. -/
def callback (f c : Nat) : List Nat :=
  [1, 2^128, 1, 128, 81, 4 * 2^248 + owner * 2^88,
    f * 2^120 + (2 * f) / 256, (2 * f % 256) * 2^248 + c * 2^120]

/-- Recover the three payload amounts from the last two ABI words.
    The high fifteen bytes of shares are in word six, the low byte in
    word seven. Padding below the cancellation amount is zero. -/
theorem callback_units {f c : Nat} (hf : f < 2^64) (hc : c < 2^64) :
    let high := (callback f c)[6]!
    let low := (callback f c)[7]!
    high < 2^256 ∧ low < 2^256 ∧ high / 2^120 = f ∧
    (high % 2^120) * 256 + low / 2^248 = 2 * f ∧
    (low % 2^248) / 2^120 = c ∧ low % 2^120 = 0 := by
  simp [callback] at *
  omega

def invoke (a : Action) (o : Output) (logs : List Log) : Call :=
  match a with
  | .request n => ⟨owner, vault, 0x85b77f45, [n, owner, owner], o, logs⟩
  | .cancel => ⟨owner, vault, 0xb9cf0634, [0, owner], o, logs⟩
  | .settle f c => ⟨hub, manager, 0x702cab54, callback f c, o, logs⟩
  | .claim n => ⟨owner, vault, 0x2e2d2984, [n, receiver, owner], o, logs⟩
  | .refund => ⟨owner, vault, 0x69d77a44, [0, receiver, owner], o, logs⟩

def output (paid : Nat) : Action → Output
  | .request _ => .word 0
  | .cancel | .settle .. => .empty
  | .claim _ => .word (2 * paid)
  | .refund => .word paid

def logs (paid : Nat) : Action → List Log
  | .request n => [transfer asset owner escrow n,
      ⟨vault, [requestTopic, owner, owner, 0], [owner, n]⟩]
  | .cancel => [⟨vault, [cancelTopic, owner, 0], [owner]⟩]
  | .settle f c =>
      (if f = 0 then [] else [⟨vault, [filledTopic, owner, 0], [f, 2 * f]⟩]) ++
      (if c = 0 then [] else [⟨vault, [cancelledTopic, owner, 0], [c]⟩])
  | .claim n =>
      (if paid = 0 then [] else [transfer share escrow receiver (2 * paid)]) ++
      [⟨vault, [depositTopic, owner, receiver], [n, 2 * paid]⟩]
  | .refund =>
      (if paid = 0 then [] else [transfer asset escrow receiver paid]) ++
      [⟨vault, [refundTopic, owner, receiver, 0], [owner, paid]⟩]

def revertCode : Fault → Nat
  | .zero => 0x0f43956a
  | .pendingCancellation => 0xdbb9b79d
  | .noPending | .noCancellation => 0xcc2c06e8
  | .excessClaim => 0xe4bac01b
  -- Outside this funded direct-owner profile.
  | _ => 0

/-- No supported trace with a funded ledger can reach the fallback
    above. Direct ownership removes the authorization branches, earlier
    funding and callback bounds exclude overflow and over-settlement. -/
theorem known_revert {s : State} {a : Action} {e : Fault} (hs : Safe s)
    (ha : supported s a = true) (hr : (transition s a).1 = some (.reject e)) :
    revertCode e ≠ 0 := by
  obtain ⟨hs, cap⟩ := hs
  unfold transition at hr
  split at hr
  · rename_i hf
    cases hm : Cancel.move s.row (command a) with
    | mk ret row =>
      rw [hm] at hr
      have he : ret = .reject e := Option.some.inj hr
      subst ret
      simp only [Cancel.Safe, capital] at hs cap
      cases a <;>
        simp only [command, Cancel.move, supported, funded, capital, decide_eq_true_eq] at hm ha hf
      all_goals
        repeat' split at hm
        all_goals simp at hm
        all_goals first | (rw [← hm.1]; decide) | (unfold Cancel.limit at *; omega)
  · contradiction

def transaction (a : Action) : Option Receipt → Call
  | none => invoke a (.revert 0xf4d678b8) []
  | some (.reject reason) => invoke a (.revert (revertCode reason)) []
  | some (.ok n) => invoke a (output n a) (logs n a)

def expected (s : State) (a : Action) : Frame :=
  let step := transition s a
  ⟨a, success step.1, transaction a step.1, snapshot step.2⟩

def replay (s : State) : List Frame → Bool
  | [] => true
  | f :: fs => supported s f.action && decide (expected s f.action = f) &&
      replay (transition s f.action).2 fs

def check (r : Record) : Bool :=
  decide (r.initial = snapshot {} ∧ 0 < r.steps.length ∧ r.steps.length ≤ 64) &&
  replay {} r.steps

end Vault.Custody
