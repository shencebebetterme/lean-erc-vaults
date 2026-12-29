import Vault.Accrual.Ledger

-- Normalized EVM observations, including supply and treasury balance.
open Vault.Accrual
namespace ConcreteVault.Accrual
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def rates : Rates := ⟨1000, 200, 2000⟩
def capital : Nat := 10000
def initial := start 0 capital
def ticks : List Tick := [
  ⟨31536000, 0⟩,
  ⟨31536000, 1⟩,
  ⟨63072000, 2000⟩,
  ⟨94608000, 0⟩,
  ⟨100000000, 99999⟩,
  ⟨126144000, 0⟩,
  ⟨126144001, 0⟩,
  ⟨31536000, 0⟩]

def observed : List (Frame × Nat × Nat) := [
  ((true, ⟨31536000, 10640, 10800, 1000, 0, 200, 160⟩), 10000, 360),
  ((false, ⟨31536000, 10640, 10800, 1000, 0, 200, 160⟩), 10000, 360),
  ((true, ⟨63072000, 9492, 10800, 2064, 2000, 412, 160⟩), 10000, 572),
  ((true, ⟨94608000, 10252, 10800, 3013, 2000, 601, 160⟩), 10000, 761),
  ((false, ⟨94608000, 10252, 10800, 3013, 2000, 601, 160⟩), 10000, 761),
  ((true, ⟨126144000, 11018, 11072, 4038, 2000, 806, 214⟩), 10000, 1020),
  ((true, ⟨126144001, 11018, 11072, 4038, 2000, 806, 214⟩), 10000, 1020),
  ((false, ⟨126144001, 11018, 11072, 4038, 2000, 806, 214⟩), 10000, 1020)]

theorem agrees :
    (replay rates initial ticks).map (fun f =>
      (f, capital, f.2.management + f.2.performance)) = observed := by decide +kernel

theorem accounted : ∀ row ∈ observed, Balanced capital row.1.2 := by
  rw [← agrees]
  intro row h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
  apply every_frame (r := rates) (by decide +kernel) (b := initial) _ ticks f hf
  simp [Balanced, initial, start]

#print axioms agrees
#print axioms accounted
end ConcreteVault.Accrual
