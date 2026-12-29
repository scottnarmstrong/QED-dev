/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FactorTables
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors

/-!
# The two tables of factors along the path of set 3

The sectors use the factors `Common.factors`, the stored rows use `RowFactors.factors`. Both tables
have the same factor with the number `i`, except for the numbers in `differentFactors`. The factor
with the number 20 is `d - 4`, and no other factor of the rows vanishes at `d = 4`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path

open QED.Algebra.RowCert (py)
open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

/-- The numbers of the factors that are different in the two tables: five bits for each factor, with
all bits set if the factors are different. -/
def differentFactors : ℕ :=
  53488534187626870885114854553855971888308746040549204337636028014624768

/-- **The two tables have the same factors**, except for the numbers in `differentFactors`. -/
theorem factors_eq_or_different : ∀ i < 64, factorPower differentFactors i = 31 ∨
    Common.factors i = RowFactors.factors i := by
  intro i hi
  interval_cases i <;> first | exact .inl (by decide +kernel) | exact .inr rfl

/-- The factor with the number 20 is `d - 4`. -/
theorem pol_factor_twenty : (RowFactors.factors 20).pol = py := by
  have h : RowFactors.factors 20 = Common.F20 := rfl
  rw [h]
  simp [Common.F20, Factor.pol, ShortPoly.pol]

/-- **No other factor of the rows vanishes at `d = 4`.** -/
theorem factors_at_four : checkFactorsAtFour RowFactors.factors 20 64 = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path

end
