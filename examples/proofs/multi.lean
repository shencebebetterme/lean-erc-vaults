import Vault

-- Normalized observations from the local EVM fixture in tests/multi.
-- Frames carry receipt, supply, retained value, reserves, holders and wallet rows.
open Vault.Multi
namespace ConcreteVault.Multi
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def market : Market := ⟨900, some true, 5, [
  ⟨101, 11, 900, true, some 101, 6⟩,
  ⟨102, 12, 900, true, some 102, 4⟩], [1, 2]⟩

def funds : Seed := [((11, 1), 30), ((12, 2), 30)]

def calls : List Call := [
  ⟨101, .deposit, 7, 1, 2, 2⟩,
  ⟨102, .redeem, 8, 2, 1, 2⟩,
  ⟨102, .mint, 7, 2, 1, 1⟩,
  ⟨102, .withdraw, 3, 2, 1, 2⟩,
  ⟨102, .redeem, 5, 2, 2, 2⟩,
  ⟨101, .redeem, 4, 2, 2, 1⟩,
  ⟨101, .withdraw, 7, 1, 1, 1⟩,
  ⟨102, .deposit, 31, 2, 2, 2⟩,
  ⟨101, .redeem, 7, 1, 1, 1⟩]

def observed : List Frame := [
  ⟨.ok ⟨7, 0, 8, 0⟩, 8, 2, [7, 0], [0, 8], [[23, 0], [0, 30]]⟩,
  ⟨.reject .liquidity, 8, 2, [7, 0], [0, 8], [[23, 0], [0, 30]]⟩,
  ⟨.ok ⟨9, 0, 7, 0⟩, 15, 3, [7, 9], [7, 8], [[23, 0], [0, 21]]⟩,
  ⟨.ok ⟨0, 3, 0, 3⟩, 12, 6, [7, 6], [7, 5], [[23, 0], [3, 21]]⟩,
  ⟨.ok ⟨0, 6, 0, 5⟩, 7, 7, [7, 0], [7, 0], [[23, 0], [3, 27]]⟩,
  ⟨.reject .unauthorized, 7, 7, [7, 0], [7, 0], [[23, 0], [3, 27]]⟩,
  ⟨.reject .shares, 7, 7, [7, 0], [7, 0], [[23, 0], [3, 27]]⟩,
  ⟨.reject .funds, 7, 7, [7, 0], [7, 0], [[23, 0], [3, 27]]⟩,
  ⟨.ok ⟨0, 5, 0, 7⟩, 0, 12, [2, 0], [0, 0], [[28, 0], [3, 27]]⟩]

theorem registered : market.Valid := by decide +kernel
theorem agrees : (replay market funds calls).newest.reverse = observed := by decide +kernel

theorem all_balanced : ∀ f ∈ observed, Frame.Balanced market funds f := by
  rw [← agrees]
  exact every_frame registered funds calls

theorem final_values :
    let b := (replay market funds calls).book
    outside market (opening funds) = 300 ∧ outside market b = 288 ∧
    backing market b = 12 ∧ b.dust = 12 := by decide +kernel

#print axioms registered
#print axioms agrees
#print axioms all_balanced
#print axioms final_values
end ConcreteVault.Multi
