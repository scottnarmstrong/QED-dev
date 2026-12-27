/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionTable

/-!
# The kernel check of the table
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The exponents of the variables `r`, `h`, `s` in the test. -/
def tableExps : List ℕ := [32, 1100, 16000]

private theorem table_row0 : ∀ j, isZero (tableId 0 j) tableExps = true := by
  decide +kernel

private theorem table_row1 : ∀ j, isZero (tableId 1 j) tableExps = true := by
  decide +kernel

private theorem table_row2 : ∀ j, isZero (tableId 2 j) tableExps = true := by
  decide +kernel

private theorem table_row3 : ∀ j, isZero (tableId 3 j) tableExps = true := by
  decide +kernel

private theorem table_row4 : ∀ j, isZero (tableId 4 j) tableExps = true := by
  decide +kernel

private theorem table_row5 : ∀ j, isZero (tableId 5 j) tableExps = true := by
  decide +kernel

/-- **The thirty identities between the certificates and the table.** -/
theorem table_check (i : Fin 6) (j : Fin 5) : isZero (tableId i j) tableExps = true := by
  fin_cases i
  exacts [table_row0 j, table_row1 j, table_row2 j, table_row3 j, table_row4 j, table_row5 j]

end QED.FourLoop.SetFourA.Num.Reduction

end
