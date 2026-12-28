import Vault.OZ.Quotes

/-!
Arithmetic subset used by the solc AST extractor. Variables denote a fixed
snapshot and ABI inputs. The product inside mulDiv has full precision.
-/
namespace Vault.OZ.Ast

inductive Rounding where
  | floor | ceil
  deriving DecidableEq, Repr

inductive Expr where
  | lit (n : Nat)
  | arg | assets | supply | offset | entry | exit
  | add (a b : Expr)
  | sub (a b : Expr)
  | pow (a b : Expr)
  | mulDiv (r : Rounding) (a b d : Expr)
  deriving DecidableEq, Repr

def eval (c : Config) (p : Pool) (x : Nat) : Expr → Nat
  | .lit n => n
  | .arg => x
  | .assets => p.assets
  | .supply => p.shares
  | .offset => c.offset
  | .entry => c.entryBps
  | .exit => c.exitBps
  | .add a b => eval c p x a + eval c p x b
  | .sub a b => eval c p x a - eval c p x b
  | .pow a b => eval c p x a ^ eval c p x b
  | .mulDiv .floor a b d => eval c p x a * eval c p x b / eval c p x d
  | .mulDiv .ceil a b d => up (eval c p x a) (eval c p x b) (eval c p x d)

/-- Side conditions at every operation. Inputs are separately checked at
    the boundary by inputsFit. The only exponent in this fragment is uint8. -/
def defined (c : Config) (p : Pool) (x : Nat) : Expr → Prop
  | .lit n => n < limit
  | .arg | .assets | .supply | .offset | .entry | .exit => True
  | .add a b =>
    defined c p x a ∧ defined c p x b ∧ eval c p x (.add a b) < limit
  | .sub a b =>
    defined c p x a ∧ defined c p x b ∧ eval c p x b ≤ eval c p x a
  | .pow a b =>
    defined c p x a ∧ defined c p x b ∧ eval c p x (.pow a b) < limit
  | .mulDiv r a b d =>
    defined c p x a ∧ defined c p x b ∧ defined c p x d ∧
      0 < eval c p x d ∧ eval c p x (.mulDiv r a b d) < limit

end Vault.OZ.Ast
