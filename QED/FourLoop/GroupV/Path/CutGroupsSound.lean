/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.CutDigitsSound
public import QED.FourLoop.GroupV.Path.ChosenGroups
public import QED.FourLoop.GroupV.Path.CutGroups

/-!
# The tests with cut digits are enough

`cutInGroup` differs from `chosenInGroup` only in the way the digits of a function are computed. The
two ways agree for a block that passes `checkBlock`. The test of a label contains this test for each
of its blocks, and the test of the form of the rows contains it for the records.

* `checkCutInGroup_eq`: the test of a label has the same result.
* `chosenInGroup_of_cut`: a file that passes `cutInGroup` passes `chosenInGroup`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay

noncomputable section

/-! ### The labels -/

/-- The block of a function that passes its test passes the test of a block. -/
private theorem checkBlock_of_inside {V : StoredValue} {p : ℕ} {S : DigitBlock} {r : ℕ}
    (h : functionInsideNamed V p S r = true) : checkBlock S = true := by
  have h1 : ∀ (B : DigitBlocks) (i : ℕ) (f : DigitBlock → Bool),
      withBlock B i (fun b => lazyAnd (blockInside S r b) (f b)) false = true →
        checkBlock S = true := by
    intro B
    induction B with
    | z => exact fun _ _ h => (Bool.false_ne_true h).elim
    | c b B ih =>
      intro i f h
      cases i with
      | succ i => exact ih i f h
      | zero =>
        replace h : lazyAnd (blockInside S r b) (f b) = true := h
        rw [lazyAnd_eq, Bool.and_eq_true] at h
        obtain ⟨b, z, l1, l2, x⟩ := b
        obtain ⟨b', z', l1', l2', x'⟩ := S
        have h2 := h.1
        simp only [blockInside, lazyAnd_eq, Bool.and_eq_true] at h2
        exact h2.1.1
  exact h1 _ _ _ h

/-- The digits of a function that passes its test are those of the block. -/
private theorem functionDigitsCut_eq {V : StoredValue} {p : ℕ} {S : DigitBlock} {r : ℕ}
    (h : functionInsideNamed V p S r = true) (c : DigitClass) :
    functionDigitsCut V c p S r =
      blockDigits c S (Nat.add r (firstRowNamed V p)) (rowCountNamed V p) :=
  cutDigits_eq (checkBlock_of_inside h) c _ _

/-- The bounds of the lanes: the same result with the cut digits. -/
private theorem lanesBoundedCut_eq (F : ℕ → Factor) (V : StoredValue) (c : DigitClass) (G : ℕ)
    (b : Bool) (l : StoredLanes) : lanesBoundedCut F V c G b l = lanesBoundedNamed F V c G b l := by
  induction l with
  | z => rfl
  | c d p S r f l ih =>
    rw [lanesBoundedCut, lanesBoundedNamed] at ih ⊢
    dsimp only at ih ⊢
    rw [ih]
    cases h : functionInsideNamed V p S r with
    | false => rfl
    | true => rw [functionDigitsCut_eq h]

/-- The value of lanes that pass their test: the same with the cut digits. -/
private theorem lanesValueCut_eq {F : ℕ → Factor} {V : StoredValue} {c : DigitClass} {G : ℕ}
    {b : Bool} (C : ℕ) {l : StoredLanes} (h : lanesBoundedNamed F V c G b l = true) :
    lanesValueCut V c C b l = lanesValueNamed V c C b l := by
  induction l with
  | z => rfl
  | c d p S r f l ih =>
    rw [lanesBoundedNamed] at h ih
    dsimp only at h
    rw [lazyAnd_eq, Bool.and_eq_true, lazyAnd_eq, Bool.and_eq_true] at h
    replace ih := ih h.2
    rw [lanesValueCut, lanesValueNamed] at ih ⊢
    dsimp only at ih ⊢
    rw [ih, functionDigitsCut_eq h.1.1]

/-- The test of a label in a group: the same result with the cut digits. -/
theorem checkCutInGroup_eq (F : ℕ → Factor) (p : ℕ → PackParams) (g : ℕ) (s : StoredLabel) :
    checkCutInGroup F p g s = checkNamedInGroup F p g s := by
  obtain ⟨L, V, l⟩ := s
  refine congrArg (lazyAnd (smallLabelFast (p g) g L)) ?_
  induction l with
  | z => rfl
  | c g' c a b l ih =>
    dsimp only at ih ⊢
    rw [ih]
    cases Nat.beq g' g with
    | false => rfl
    | true =>
      refine congrArg (fun x => lazyAnd x _) (congrArg (lazyAnd _) (congrArg (lazyAnd _) ?_))
      rw [lanesBoundedCut_eq, lanesBoundedCut_eq]
      cases h1 : lanesBoundedNamed F V c (storedLimits (p g)) true a with
      | false => rfl
      | true =>
        cases h2 : lanesBoundedNamed F V c (storedLimits (p g)) false b with
        | false => rfl
        | true => rw [lanesValueCut_eq _ h1, lanesValueCut_eq _ h2]

/-! ### The coefficients -/

/-- The digits of a coefficient of an accepted record. -/
private theorem coefficientDigits_eq {V : StoredValue} (h : checkBlocks V.B = true)
    (c : DigitClass) (a : ℕ) : coefficientDigits c V a = numeratorDigits c V a := by
  have h1 : ∀ (B : DigitBlocks) (i r n : ℕ), checkBlocks B = true →
      withBlock B i (fun _ => cutDigits c (withBlock B i (fun b => b) ⟨1, 0, 0, 0, 0⟩) r n)
          (nat_lit 0) =
        withBlock B i (fun b => blockDigits c b r n) (nat_lit 0) := by
    intro B
    induction B with
    | z => exact fun _ _ _ _ => rfl
    | c b B ih =>
      intro i r n h
      replace h : lazyAnd (checkBlock b) (checkBlocks B) = true := h
      rw [lazyAnd_eq, Bool.and_eq_true] at h
      cases i with
      | zero => exact cutDigits_eq h.1 c r n
      | succ i => exact ih i r n h.2
  exact h1 _ _ _ _ h

/-- The product of a coefficient of an accepted record: the same with the cut digits. -/
private theorem termProductCut_eq {u : StoredValue × Label × ℕ} (h : checkBlocks u.1.B = true)
    (c : DigitClass) (g : ℕ) (s : Bool) : termProductCut c g s u = termProduct c g s u := by
  obtain ⟨V, L, a⟩ := u
  simp only [termProductCut, termProduct, coefficientDigits_eq h]

/-- Sums over the same chosen items of functions that agree for all items. -/
private theorem chosenSum_congr {α : Type} {f h : α → ℕ} {T : ItemTree α} (c : Choice)
    (hf : ∀ a ∈ T.toList [], f a = h a) : chosenSum f T c = chosenSum h T c := by
  induction T generalizing c with
  | leaf a =>
    cases c
    case all => exact hf a (List.mem_singleton_self a)
    all_goals rfl
  | node l r hl hr =>
    have h1 : (ItemTree.node l r).toList [] = l.toList [] ++ r.toList [] := by
      change l.toList (r.toList []) = _
      rw [ItemTree.toList_eq]
    rw [h1] at hf
    replace hl := fun c => hl c fun a ha => hf a (List.mem_append_left _ ha)
    replace hr := fun c => hr c fun a ha => hf a (List.mem_append_right _ ha)
    cases c with
    | none => rfl
    | all => exact congrArg₂ Nat.add (hl .all) (hr .all)
    | left c => exact hl c
    | right c => exact hr c
    | both a b => exact congrArg₂ Nat.add (hl a) (hr b)

/-- The records of a row with the right form have blocks that pass their test. -/
private theorem checkBlocks_of_shape {G n : ℕ} {T : ℕ → ℕ} {W : InsertedRow}
    (h : insertedShape G T n W = true) {q : StoredValue × List Label} (hq : q ∈ W.parts) :
    checkBlocks q.1.B = true := by
  rw [insertedShape, lazyAnd_eq, Bool.and_eq_true] at h
  replace h := h.2
  rw [lazyAnd_eq, Bool.and_eq_true] at h
  replace h := h.2
  generalize W.parts = l at h hq
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    replace h : lazyAnd (lazyAnd (checkBlocks a.1.B) _) (List.rec true _ l) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true, lazyAnd_eq, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [h.1.1, ih h.2 hq]

/-- A row that passes the test with the cut digits passes the test. -/
theorem chosenRowHolds_of_cut {F : ℕ → Factor} {P : PackParams} {G n g : ℕ} {T : ℕ → ℕ}
    {R : ChosenRow} (hR : R.terms.toList [] = rowTerms R.row.parts)
    (hS : insertedShape G T n R.row = true) (h : cutRowHolds F P g R = true) :
    chosenRowHolds F P g R = true := by
  have h1 (s : Bool) : chosenSum (termProductCut (R.row.cls g) g s) R.terms (R.choice g) =
      chosenSum (termProduct (R.row.cls g) g s) R.terms (R.choice g) := by
    refine chosenSum_congr _ fun u hu => termProductCut_eq ?_ _ _ _
    rw [hR, rowTerms] at hu
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
    exact checkBlocks_of_shape hS hq
  rwa [cutRowHolds, h1, h1] at h

/-! ### The test of a file -/

/-- **A file that passes the test of a group with the cut digits passes the test of the group.** -/
theorem chosenInGroup_of_cut {F F₂ : ℕ → Factor} {p : ℕ → PackParams} {G n g : ℕ} {T : ℕ → ℕ}
    {S : List (List StoredLabel)} {rows : List (List InsertedRow)} {tree : ItemTree StoredLabel}
    {choice : ℕ → Choice} {R : List ChosenRow} {N : ℕ → ℕ} (h : ChosenTest G S rows tree R N)
    (hshape : every (insertedShape G T n) rows = true)
    (hg : cutInGroup F F₂ p tree choice R N g = true) :
    chosenInGroup F F₂ p tree choice R N g = true := by
  have h1 : labelPassesCut F p g = labelPasses F p g := funext fun s => by
    rw [labelPassesCut, labelPasses, checkCutInGroup_eq]
  have h2 : ∀ r ∈ R, r.terms.toList [] = rowTerms r.row.parts := List.map_inj_left.1 h.terms
  have h3 : ∀ r ∈ R, insertedShape G T n r.row = true := fun r hr =>
    every_of_mem hshape _ (h.rows ▸ List.mem_map_of_mem hr)
  rw [cutInGroup, h1, lazyAnd_eq, Bool.and_eq_true] at hg
  rw [chosenInGroup, lazyAnd_eq, Bool.and_eq_true]
  refine ⟨hg.1, ?_⟩
  replace hg := hg.2
  clear h hshape
  induction R with
  | nil => rfl
  | cons r R ih =>
    replace hg : lazyAnd (lazyAnd (checkCutInGroup F p g r.row.sum) (cutRowHolds F₂ (p g) g r))
      (List.rec true _ R) = true := hg
    change lazyAnd (lazyAnd (checkStoredInGroup F p g r.row.sum) (chosenRowHolds F₂ (p g) g r))
      (List.rec true _ R) = true
    rw [lazyAnd_eq, Bool.and_eq_true, lazyAnd_eq, Bool.and_eq_true, checkCutInGroup_eq] at hg
    exact lazyAnd_of (lazyAnd_of hg.1.1
      (chosenRowHolds_of_cut (h2 r List.mem_cons_self) (h3 r List.mem_cons_self) hg.1.2))
      (ih (fun a ha => h2 a (List.mem_cons_of_mem _ ha))
        (fun a ha => h3 a (List.mem_cons_of_mem _ ha)) hg.2)

end

end QED.FourLoop.GroupV.Path

end
