/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovRecipeTable

/-! # Label expansion using the checked affine recipe table -/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert

private theorem atom_recipe_mod (a b : Nat) :
    sdTraceAtomRecipe (Fin.ofNat 6 a).val (Fin.ofNat 6 b).val = sdTraceAtomRecipe a b := by
  simp [sdTraceAtomRecipe, sdTraceAtomGramTwice, Fin.ofNat]

private theorem atom_recipe_cached (a b : Nat) :
    sdTraceAtomRecipeTable (Fin.ofNat 6 a) (Fin.ofNat 6 b) = sdTraceAtomRecipe a b :=
  (sdTraceAtomRecipe_eq_table _ _).symm.trans (atom_recipe_mod a b)

/-- Expansion of a product of Gram entries with the affine data table. -/
@[expose] def sdTraceExpandLabelFast (l : List ℤ) (c : ℤ) :
    List (ℕ × ℕ) → List (List ℤ × Poly)
  | [] => [(l, [c])]
  | (i,j) :: es =>
    (sdTraceAtomRecipeTable (Fin.ofNat 6 i) (Fin.ofNat 6 j)).flatMap fun (k, a) =>
      sdTraceExpandLabelFast (match k with
        | none => l
        | some x => l.modify x.val (· - 1)) (c * a) es

private theorem expand_label_fast_eq (l : List ℤ) (c : ℤ) (es : List (ℕ × ℕ)) :
    sdTraceExpandLabelFast l c es = sdTraceExpandLabel l c es := by
  induction es generalizing l c with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    simp only [sdTraceExpandLabelFast, sdTraceExpandLabel, atom_recipe_cached, ih]
    rfl

/-- Collect the expanded labels for a single slot using the cached recipes. -/
@[expose] def sdTraceLabelBlockFast (σ : Fin 6) (j : Fin 4) (l : LinComb) : LinComb :=
  let label := sdTraceInsertionLabel σ j
  let ts := l.flatMap fun t =>
    sdTraceExpandLabelFast label (t.2.getD 0 0 * 2 ^ (4 - t.1.length)) (sdTraceDecodeEdges t.1)
  LinComb.sumTree 14 (ts.map fun t => [t])

/-- Caching the recipes leaves the computed label coefficients unchanged. -/
theorem sdTraceLabelBlockFast_eq (σ : Fin 6) (j : Fin 4) (l : LinComb) :
    sdTraceLabelBlockFast σ j l = sdTraceLabelBlock σ j l := by
  simp [sdTraceLabelBlockFast, sdTraceLabelBlock, expand_label_fast_eq]

end QED.ThreeLoopD.SetDTrace

end
