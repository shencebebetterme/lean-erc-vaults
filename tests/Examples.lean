import Vault
open Vault Vault.Async

example : deposit ⟨0,0⟩ 15 0 = 15 := by decide
example : mint ⟨5,3⟩ 3 0 = 5 := by decide
example : withdraw ⟨5,3⟩ 2 0 = 2 := by decide
example : redeem ⟨5,3⟩ 1 0 = 1 := by decide
example : [Event.request 5 8, .claim 5 1].foldlM (step 1) {} = none := by decide
example : [Event.request 5 8, .fill none 1 2, .claim 5 4, .claim 5 1].foldlM (step 1) {} =
    none := by decide
example : [Event.request 5 3, .fill none 1 2].foldlM (step 1) {} = none := by decide
