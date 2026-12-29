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

-- With a 1% fee the net quote on 102 is 100. The fee transfer on 100 is only 1.
example : net 102 100 = 100 ∧ gross 100 100 = 101 := by decide
example : OZ.checked ⟨0,0,0⟩ ⟨2^200,2^200⟩ .previewDeposit (2^180) = some (2^180) := by decide
example : OZ.checked ⟨78,0,0⟩ ⟨0,0⟩ .convertToAssets 0 = none := by decide
example : OZ.checked ⟨0,0,1⟩ ⟨9,0⟩ .previewWithdraw (OZ.limit-1) = none := by decide

section
open Vault.OZ.Admin

def locked : Bucket := ⟨0, 100, 125⟩
example : locked.price .input 50 = some ⟨50,62⟩ := by decide
example : (locked.consume ⟨50,62⟩).price .output 63 = some ⟨50,63⟩ := by decide
example : (Bucket.mk 0 10 0).price .output 0 = some ⟨10,0⟩ := by decide
example : (Bucket.mk 2 5 9).fill 3 1 = none := by decide
end

section
open Vault.OZ.Epoch

def first : Batch := ⟨⟨1,2⟩,2⟩
def later : Batch := ⟨⟨2,0⟩,5⟩
example : first.quota .alice .output = 0 ∧ first.quota .bob .output = 1 := by decide
example : (first.after .alice (first.slice .alice .input 1)).quota .bob .output = 2 := by decide
example : capacity .alice .input [{first with output := 0},later] = 0 := by decide
example : (drain .alice .output [first,later] 4).claim = ⟨3,4⟩ := by decide
example : (drain .alice .output [first,later] 4).released = 1 := by decide
example : memberships .alice [first,{},later] = [1,3] := by decide
end

section
-- A successful ordinary fill can fully resolve an outstanding cancellation.
-- No cancelled shares become claimable in that case.
private def redeemKey : Vault.Cancel.Key := ⟨8, .redeem⟩
private def resolve : List Vault.Cancel.Event := [
  .act redeemKey (.request 8 100),
  .act redeemKey (.cancel 8),
  .act redeemKey (.settle 25 0),
  .act redeemKey (.request 8 5),
  .act redeemKey (.settle 75 0),
  .act redeemKey (.request 8 3),
  .act redeemKey (.claimCancel 8 9)]
example : (Vault.Cancel.replay resolve).book.get redeemKey = ⟨3, 100, 0, false⟩ := by
  decide +kernel
example : (Vault.Cancel.totals redeemKey (Vault.Cancel.replay resolve)).watermark = 100 := by
  decide +kernel
end

section
open Vault.Multi

private def fixedMarket (price : Nat) : Market :=
  ⟨900, none, 5, [⟨101,11,900,true,none,6⟩, ⟨102,12,900,true,none,price⟩], [1,2]⟩
private def funded : Seed := [((12,1),5)]
private def give : Call := ⟨102,.deposit,5,1,2,2⟩
private def take : Call := ⟨101,.redeem,4,2,2,2⟩

-- Optional share-side discovery can be absent. An inconsistent lookup fails.
example : (fixedMarket 4).Valid := by decide +kernel
example : ¬ ({fixedMarket 4 with entries :=
    [⟨101,11,900,true,some 101,6⟩, ⟨102,12,900,true,some 101,4⟩]} : Market).Linked := by
  decide +kernel
example : (fixedMarket 0).Linked ∧ ¬ (fixedMarket 0).Priced := by decide +kernel

-- The holder can own enough shares and still be unable to redeem asset 11.
example : let t := replay (fixedMarket 4) funded [give, take]
    t.book.shares 2 = 4 ∧ t.newest.head?.map Frame.receipt = some (.reject .liquidity) := by
  decide +kernel

-- Charging floor for a withdrawal would surrender 12 units of value for 10.
example : (3*4/5)*5 < 3*4 ∧ (quote 4 5 .withdraw 3).burned = 3 := by decide

-- Both registries are valid. Changing the valuation after a deposit
-- breaks the fixed-price identity and can raise apparent outside value.
example : let old := fixedMarket 4
    let new := fixedMarket 2
    let b := (replay old funded [give]).book
    old.Valid ∧ new.Valid ∧ Backed old b ∧ ¬ Backed new b ∧
    outside new (opening funded) < outside new b := by
  simp only [Backed]
  decide +kernel
end
