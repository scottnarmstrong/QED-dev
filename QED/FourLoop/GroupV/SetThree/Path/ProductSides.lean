/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ProductSplit
public import QED.FourLoop.GroupV.Path.ProductTest
public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.FactorComparison
public import QED.FourLoop.GroupV.SetThree.Path.Limits
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers

/-!
# The tests of the rows of the path of set 3 without the products

The kernel checks the change of columns once: the sizes of its digits, and that its groups are the
438 columns in their order. For each of the 796 rows it checks the cofactors, the denominators, the
places and the sizes, as `ProductTest` describes. The numbers are the bits of a digit (432), the
places, orders and bits of the numbers of the columns (82, 11, 166) and the largest power of `d - 4`
in the denominators of the columns (4); the factor `d - 4` has the number 20.
-/

-- one theorem after the other: together they need much more memory
set_option Elab.async false

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Products

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path RowFactors Columns ProductRows

theorem columns : checkColumns groups 432 82 11 166 4 = true := by decide +kernel

theorem cover : checkCover groups 438 = true := by decide +kernel

private theorem sides_from_0 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 0 55 = true := by
  decide +kernel

private theorem sides_from_55 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 55 47 = true := by
  decide +kernel

private theorem sides_from_102 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 102 89 = true := by
  decide +kernel

private theorem sides_from_191 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 191 124 = true := by
  decide +kernel

private theorem sides_from_315 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 315 70 = true := by
  decide +kernel

private theorem sides_from_385 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 385 54 = true := by
  decide +kernel

private theorem sides_from_439 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 439 32 = true := by
  decide +kernel

private theorem sides_from_471 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 471 32 = true := by
  decide +kernel

private theorem sides_from_503 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 503 37 = true := by
  decide +kernel

private theorem sides_from_540 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 540 72 = true := by
  decide +kernel

private theorem sides_from_612 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 612 100 = true := by
  decide +kernel

private theorem sides_from_712 : checkFrom (fun i => checkRowSides factors 20 differentFactors 432
    (places i) 82 11 166 4 (rowPowers i) (rows i) (Limits.rows i)) 712 84 = true := by
  decide +kernel

/-- **The tests of all rows without the products.** -/
theorem sides : ∀ i < 796, checkRowSides factors 20 differentFactors 432 (places i) 82 11 166 4
    (rowPowers i) (rows i) (Limits.rows i) = true := by
  intro i hi
  rcases Nat.lt_or_ge i 55 with h | h1
  · exact of_checkFrom sides_from_0 i i.zero_le h
  rcases Nat.lt_or_ge i 102 with h | h2
  · exact of_checkFrom sides_from_55 i h1 h
  rcases Nat.lt_or_ge i 191 with h | h3
  · exact of_checkFrom sides_from_102 i h2 h
  rcases Nat.lt_or_ge i 315 with h | h4
  · exact of_checkFrom sides_from_191 i h3 h
  rcases Nat.lt_or_ge i 385 with h | h5
  · exact of_checkFrom sides_from_315 i h4 h
  rcases Nat.lt_or_ge i 439 with h | h6
  · exact of_checkFrom sides_from_385 i h5 h
  rcases Nat.lt_or_ge i 471 with h | h7
  · exact of_checkFrom sides_from_439 i h6 h
  rcases Nat.lt_or_ge i 503 with h | h8
  · exact of_checkFrom sides_from_471 i h7 h
  rcases Nat.lt_or_ge i 540 with h | h9
  · exact of_checkFrom sides_from_503 i h8 h
  rcases Nat.lt_or_ge i 612 with h | h10
  · exact of_checkFrom sides_from_540 i h9 h
  rcases Nat.lt_or_ge i 712 with h | h11
  · exact of_checkFrom sides_from_612 i h10 h
  exact of_checkFrom sides_from_712 i h11 hi

end QED.FourLoop.GroupV.SetThree.Path.Products

end
