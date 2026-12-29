/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ProductTest
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.FactorComparison
public import QED.FourLoop.GroupV.SetThree.Path.LimitDeterminant
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.RowValueColumns

/-!
# The tables along the path of set 3 from the tests of the stored rows

The stored rows, their columns, the two tables of factors and the limits of the products are the
constants of set 3. `tablesOfTests` gives the tables along the path from the values of the 796 rows,
the tests of the products of these rows with a change of columns, and the identities between the
limits of the slopes and of the functions.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path

open Polynomial QED.DimReg QED.FourLoop.GroupV.Path
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour toFour_nhds)

/-- **The tables along the path of set 3**, from the values of the rows, the tests of the products
and the identities between the limits. The four relations, the rows 434 to 437, may occur in the
identities. -/
noncomputable def tablesOfTests
    (rows : ∀ i < 796, HasRowValue toFour Common.factors RowFactors.factors (pathRow i)
      (rowPowers i) (RowValues.value i))
    -- the products of the rows with the new columns
    {R : ℕ → ProductRow} (hR : ∀ i < 796, (R i).V = RowValues.value i)
    {Gs : ColumnGroupList} {B Z A b s : ℕ} (columns : checkColumns Gs B Z A b s = true)
    (cover : checkCover Gs 438 = true) {nz : ℕ → ℕ}
    (sides : ∀ i < 796, checkRowSides RowFactors.factors 20 differentFactors B (nz i) Z A b s
      (rowPowers i) (R i) (Limits.rows i) = true)
    (products : ∀ i < 796, checkProducts RowFactors.factors Gs B (nz i) s (R i) (Limits.rows i) =
      true)
    -- the identities between the limits
    {c : Fin 358 → ℤ[X]} {M : Fin 358 → Fin 438 → ℤ[X]} (factor_ne : ∀ i, c i ≠ 0)
    (system : ∀ i : Fin 358, ∀ k : Fin 438, c i * (Limits.rows (438 + i)).Y.numerator k =
      ∑ j : Fin 438, M i j * (Limits.rows j).Y.numerator k)
    (coefficient : ∀ i j : Fin 358, M i (Fin.castLE (by norm_num) j) *
      ((pathLead i).comp (1 - X) * (hostDenominator (pathFunction j) : ℤ[X]) *
        denominatorPoly RowFactors.factors 20 (Limits.rows j).Y.K (Limits.rows j).Y.E) =
      -2 * X * (hostDenominator (pathFunction i) : ℤ[X]) * (pathCoefficient i j).comp (1 - X) *
        (c i * denominatorPoly RowFactors.factors 20 (Limits.rows (438 + i)).Y.K
          (Limits.rows (438 + i)).Y.E))
    (relation : ∀ i, ∀ j : Fin 438, 358 ≤ (j : ℕ) → pathTableRow j = [] ∨ M i j = 0) :
    PathTables toFour (n := 358) (N := 438) (by norm_num) pathTableRow
      (fun i => hostDenominator (pathFunction i)) pathLead pathCoefficient :=
  have h (i) (hi : i < 796) : { R i with V := RowValues.value i } = R i := by rw [← hR i hi]
  pathTables RowFactors.factors_ok rows pathColumn_injective RowValues.exists_pathColumn_eq_value
    (HasMatrixLimits.of_tests toFour_nhds toFour_ne
      (factors_ne_zero toFour_nhds toFour_ne RowFactors.factors_ok) (by norm_num) pol_factor_twenty
      factors_at_four factors_eq_or_different pathColumn_injective
      (R := fun i => { R i with V := RowValues.value i }) RowValues.exists_pathColumn_eq_value
      columns cover (nz := nz) (fun i hi => by rw [h i hi]; exact sides i hi)
      (fun i hi => by rw [h i hi]; exact products i hi) Limits.det_ne_zero factor_ne system
      coefficient relation).choose_spec.hasProducts

end QED.FourLoop.GroupV.SetThree.Path

end
