/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovPairings

/-!
# Compact affine recipes for the set (d) trace coefficients

The table caches the small integer affine recipes. Each row is checked
against the recipes obtained by sampling the twice-Gram table.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

/-- Cached coefficients for each ordered pair of momentum atoms. -/
@[expose] def sdTraceAtomRecipeTable : Fin 6 → Fin 6 → List (Option (Fin 9) × ℤ) :=
  ![![
      [(none, -2)],
      [(none, -2), (some 0, -1), (some 3, 1)],
      [(none, -2), (some 2, -1), (some 4, 1)],
      [(none, 2), (some 5, -1), (some 8, 1)],
      [(none, 2), (some 0, 1), (some 3, -1), (some 5, -1), (some 8, 1)],
      [(none, 2), (some 2, 1), (some 4, -1), (some 5, -1), (some 8, 1)]],
    ![
      [(none, -2), (some 0, -1), (some 3, 1)],
      [(none, -2), (some 3, 2)],
      [(none, -2), (some 1, -1), (some 3, 1), (some 4, 1)],
      [(none, 2), (some 0, 1), (some 6, -1), (some 8, 1)],
      [(none, 2), (some 3, -1), (some 6, -1), (some 8, 1)],
      [(none, 2), (some 1, 1), (some 4, -1), (some 6, -1), (some 8, 1)]],
    ![
      [(none, -2), (some 2, -1), (some 4, 1)],
      [(none, -2), (some 1, -1), (some 3, 1), (some 4, 1)],
      [(none, -2), (some 4, 2)],
      [(none, 2), (some 2, 1), (some 7, -1), (some 8, 1)],
      [(none, 2), (some 1, 1), (some 3, -1), (some 7, -1), (some 8, 1)],
      [(none, 2), (some 4, -1), (some 7, -1), (some 8, 1)]],
    ![
      [(none, 2), (some 5, -1), (some 8, 1)],
      [(none, 2), (some 0, 1), (some 6, -1), (some 8, 1)],
      [(none, 2), (some 2, 1), (some 7, -1), (some 8, 1)],
      [(none, -2), (some 5, 2)],
      [(none, -2), (some 0, -1), (some 5, 1), (some 6, 1)],
      [(none, -2), (some 2, -1), (some 5, 1), (some 7, 1)]],
    ![
      [(none, 2), (some 0, 1), (some 3, -1), (some 5, -1), (some 8, 1)],
      [(none, 2), (some 3, -1), (some 6, -1), (some 8, 1)],
      [(none, 2), (some 1, 1), (some 3, -1), (some 7, -1), (some 8, 1)],
      [(none, -2), (some 0, -1), (some 5, 1), (some 6, 1)],
      [(none, -2), (some 6, 2)],
      [(none, -2), (some 1, -1), (some 6, 1), (some 7, 1)]],
    ![
      [(none, 2), (some 2, 1), (some 4, -1), (some 5, -1), (some 8, 1)],
      [(none, 2), (some 1, 1), (some 4, -1), (some 6, -1), (some 8, 1)],
      [(none, 2), (some 4, -1), (some 7, -1), (some 8, 1)],
      [(none, -2), (some 2, -1), (some 5, 1), (some 7, 1)],
      [(none, -2), (some 1, -1), (some 6, 1), (some 7, 1)],
      [(none, -2), (some 7, 2)]]]

private theorem recipe_row0 (b : Fin 6) :
    sdTraceAtomRecipe 0 b.val = sdTraceAtomRecipeTable 0 b := by
  fin_cases b <;> decide +kernel

private theorem recipe_row1 (b : Fin 6) :
    sdTraceAtomRecipe 1 b.val = sdTraceAtomRecipeTable 1 b := by
  fin_cases b <;> decide +kernel

private theorem recipe_row2 (b : Fin 6) :
    sdTraceAtomRecipe 2 b.val = sdTraceAtomRecipeTable 2 b := by
  fin_cases b <;> decide +kernel

private theorem recipe_row3 (b : Fin 6) :
    sdTraceAtomRecipe 3 b.val = sdTraceAtomRecipeTable 3 b := by
  fin_cases b <;> decide +kernel

private theorem recipe_row4 (b : Fin 6) :
    sdTraceAtomRecipe 4 b.val = sdTraceAtomRecipeTable 4 b := by
  fin_cases b <;> decide +kernel

private theorem recipe_row5 (b : Fin 6) :
    sdTraceAtomRecipe 5 b.val = sdTraceAtomRecipeTable 5 b := by
  fin_cases b <;> decide +kernel

/-- The compact table gives the computed affine recipe for any momentum atom pair. -/
theorem sdTraceAtomRecipe_eq_table (a b : Fin 6) :
    sdTraceAtomRecipe a.val b.val = sdTraceAtomRecipeTable a b := by
  fin_cases a
  · exact recipe_row0 b
  · exact recipe_row1 b
  · exact recipe_row2 b
  · exact recipe_row3 b
  · exact recipe_row4 b
  · exact recipe_row5 b

end QED.ThreeLoopD.SetDTrace

end
