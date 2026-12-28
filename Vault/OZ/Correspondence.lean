import Vault.OZ.Generated

namespace Vault.OZ.Ast

def noFees (c : Config) : Config := ⟨c.offset,0,0⟩

theorem fees_value (c : Config) (p : Pool) (m : Method) (x : Nat) :
    eval c p x (fees m) = source c p m x := by
  cases m <;> simp [fees, eval, source, feeOnTotal, feeOnRaw, Nat.add_comm _ 10000]

theorem plain_value (c : Config) (p : Pool) (m : Method) (x : Nat) :
    eval c p x (plain m) = source (noFees c) p m x := by
  cases m <;> simp [plain, eval, source, noFees, feeOnTotal, feeOnRaw, up] <;> rfl

theorem fee_le (x b : Nat) : up x b (10000+b) ≤ x := by
  rw [up_eq _ _ _ (by omega)]
  have := fee_accounting x b
  omega

theorem fees_defined (c : Config) (p : Pool) (m : Method) (x : Nat) (hx : x < limit) :
    defined c p x (fees m) ↔
      intermediatesFit c p m x ∧ source c p m x < limit := by
  have hl : 10000 < limit := by decide
  have hp : 0 < 10^c.offset := Nat.pow_pos (by decide)
  have he := fee_le x c.entryBps
  have hr := fee_le (x*(p.assets+1)/(p.shares+10^c.offset)) c.exitBps
  cases m <;> simp [fees, defined, eval, intermediatesFit, source, feeOnTotal, feeOnRaw,
    Nat.add_comm _ 10000] <;> grind

theorem plain_defined (c : Config) (p : Pool) (m : Method) (x : Nat) (hx : x < limit) :
    defined c p x (plain m) ↔
      intermediatesFit (noFees c) p m x ∧ source (noFees c) p m x < limit := by
  have hl : 10000 < limit := by decide
  have hp : 0 < 10^c.offset := Nat.pow_pos (by decide)
  cases m <;> simp [plain, defined, eval, intermediatesFit, source, feeOnTotal,
    feeOnRaw, noFees, up] <;> grind

theorem checked_fees_iff (c : Config) (p : Pool) (m : Method) (x y : Nat) :
    checked c p m x = some y ↔
      inputsFit c p x ∧ defined c p x (fees m) ∧ eval c p x (fees m) = y := by
  by_cases hi : inputsFit c p x
  · have hx : x < limit := by simp [inputsFit] at hi; exact hi.2
    simp [checked, fees_defined c p m x hx, hi, fees_value, and_assoc]
  · simp [checked, hi]

theorem checked_plain_iff (c : Config) (p : Pool) (m : Method) (x y : Nat) :
    checked (noFees c) p m x = some y ↔
      inputsFit (noFees c) p x ∧ defined c p x (plain m) ∧ eval c p x (plain m) = y := by
  by_cases hi : inputsFit (noFees c) p x
  · have hx : x < limit := by simp [inputsFit] at hi; exact hi.2
    simp [checked, plain_defined c p m x hx, hi, plain_value, and_assoc]
  · simp [checked, hi]

theorem max_withdraw_dispatch :
    feesMaxWithdraw = fees .previewRedeem ∧ plainMaxWithdraw = plain .previewRedeem :=
  ⟨rfl,rfl⟩

theorem max_withdraw_iff (c : Config) (p : Pool) (a owned : Nat) :
    eval c p a (fees .previewWithdraw) ≤ owned ↔ a ≤ eval c p owned feesMaxWithdraw := by
  rw [max_withdraw_dispatch.1, fees_value, fees_value, maxWithdraw_iff]

end Vault.OZ.Ast
