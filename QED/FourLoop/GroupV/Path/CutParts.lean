/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ChosenParts
public import QED.FourLoop.GroupV.Path.CutGroupsSound

/-!
# The parts of the test of a group with cut digits

`countInCut` and `rowsInCut` are `countIn` and `rowsIn` with the digits of each function cut out of
their block, as in `cutInGroup`. They imply the tests without the cut, so the theorems of
`ChosenParts` put the parts of a group together.

* `countIn_of_cut`: the labels of a part of the tree.
* `rowsIn_of_cut`: some of the rows of a file.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay

noncomputable section

/-- `countIn` with the cut digits. -/
def countInCut (F : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (S : ItemTree StoredLabel)
    (c : Choice) (n : ℕ) : Bool :=
  Nat.beq (chosenSum (labelPassesCut F p g) S c) n

/-- `rowsIn` with the cut digits. -/
def rowsInCut (F F₂ : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (R : List ChosenRow) (n : ℕ) :
    Bool :=
  lazyAnd (Nat.beq (chosenTerms g R) n)
    (List.rec true (fun R _ s => lazyAnd (lazyAnd (checkCutInGroup F p g R.row.sum)
      (cutRowHolds F₂ (p g) g R)) s) R)

/-- **The count of labels** from the count with the cut digits. -/
theorem countIn_of_cut {F : ℕ → Factor} {p : ℕ → PackParams} {g : ℕ} {S : ItemTree StoredLabel}
    {c : Choice} {n : ℕ} (h : countInCut F p g S c n = true) : countIn F p g S c n = true := by
  have h1 : labelPassesCut F p g = labelPasses F p g := funext fun s => by
    rw [labelPassesCut, labelPasses, checkCutInGroup_eq]
  rwa [countInCut, h1] at h

/-- **The test of some rows of a file** from the test with the cut digits. -/
theorem rowsIn_of_cut {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {G m g n : ℕ} {T : ℕ → ℕ}
    {S : List (List StoredLabel)} {rows : List (List InsertedRow)} {tree : ItemTree StoredLabel}
    {R R' : List ChosenRow} {N : ℕ → ℕ} (h : ChosenTest G S rows tree R N)
    (hshape : every (insertedShape G T m) rows = true) (hR : R' ⊆ R)
    (hg : rowsInCut F F₂ p g R' n = true) : rowsIn F F₂ p g R' n = true := by
  have h2 : ∀ r ∈ R', r.terms.toList [] = rowTerms r.row.parts := fun r hr =>
    List.map_inj_left.1 h.terms r (hR hr)
  have h3 : ∀ r ∈ R', insertedShape G T m r.row = true := fun r hr =>
    every_of_mem hshape _ (h.rows ▸ List.mem_map_of_mem (hR hr))
  rw [rowsInCut, lazyAnd_eq, Bool.and_eq_true] at hg
  rw [rowsIn, lazyAnd_eq, Bool.and_eq_true]
  refine ⟨hg.1, ?_⟩
  replace hg := hg.2
  clear hR
  induction R' with
  | nil => rfl
  | cons r R' ih =>
    replace hg : lazyAnd (lazyAnd (checkCutInGroup F p g r.row.sum) (cutRowHolds F₂ (p g) g r))
      (List.rec true _ R') = true := hg
    change lazyAnd (lazyAnd (checkNamedInGroup F p g r.row.sum) (chosenRowHolds F₂ (p g) g r))
      (List.rec true _ R') = true
    rw [lazyAnd_eq, Bool.and_eq_true, lazyAnd_eq, Bool.and_eq_true, checkCutInGroup_eq] at hg
    exact lazyAnd_of (lazyAnd_of hg.1.1
      (chosenRowHolds_of_cut (h2 r List.mem_cons_self) (h3 r List.mem_cons_self) hg.1.2))
      (ih (fun a ha => h2 a (List.mem_cons_of_mem _ ha))
        (fun a ha => h3 a (List.mem_cons_of_mem _ ha)) hg.2)

end

end QED.FourLoop.GroupV.Path

end
