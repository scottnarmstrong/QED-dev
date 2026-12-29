/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.NumberedProofs
public meta import QED.FourLoop.GroupV.Path.NumberedProofs
public import QED.FourLoop.GroupV.SetThree.Path.Limits
public import QED.FourLoop.GroupV.SetThree.Path.ProductSides
public import QED.FourLoop.GroupV.SetThree.Path.Products01
public import QED.FourLoop.GroupV.SetThree.Path.Products02
public import QED.FourLoop.GroupV.SetThree.Path.Products03
public import QED.FourLoop.GroupV.SetThree.Path.Products04
public import QED.FourLoop.GroupV.SetThree.Path.Products05
public import QED.FourLoop.GroupV.SetThree.Path.Products06
public import QED.FourLoop.GroupV.SetThree.Path.Products07
public import QED.FourLoop.GroupV.SetThree.Path.Products08
public import QED.FourLoop.GroupV.SetThree.Path.Products09
public import QED.FourLoop.GroupV.SetThree.Path.Products10

/-!
# The products of all rows of the path of set 3 with the change of columns

The theorem `products` has the tests of all 796 rows in the form that `HasMatrixLimits.of_tests`
needs. The other tests are in `ProductSides`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Products

open QED.Algebra.RatCert.Replay RowFactors Columns ProductRows

/-- The numerators of the rows are the stored records of the rows. -/
theorem value : ∀ i < 796, (rows i).V = RowValues.value i := by
  have h : rowsTree.map ProductRow.V = RowValues.valueTree := rfl
  intro i _
  exact (LookupTree.get_map ProductRow.V row0 rowsTree i).trans (h ▸ rfl)

/-- **The products of all rows with all new columns.** -/
theorem products : ∀ i < 796,
    checkProducts factors groups 432 (places i) 4 (rows i) (Limits.rows i) = true :=
  numbered_proofs% products

end QED.FourLoop.GroupV.SetThree.Path.Products

end
