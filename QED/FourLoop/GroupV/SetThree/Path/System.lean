/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.System01
public import QED.FourLoop.GroupV.SetThree.Path.System02
public import QED.FourLoop.GroupV.SetThree.Path.System03
public import QED.FourLoop.GroupV.SetThree.Path.System04
public import QED.FourLoop.GroupV.SetThree.Path.System05
public import QED.FourLoop.GroupV.SetThree.Path.System06
public import QED.FourLoop.GroupV.SetThree.Path.System07
public import QED.FourLoop.GroupV.SetThree.Path.System08
public import QED.FourLoop.GroupV.SetThree.Path.System09
public import QED.FourLoop.GroupV.SetThree.Path.System10
public import QED.FourLoop.GroupV.SetThree.Path.System11
public import QED.FourLoop.GroupV.SetThree.Path.System12
public import QED.FourLoop.GroupV.SetThree.Path.System13
public import QED.FourLoop.GroupV.SetThree.Path.System14
public import QED.FourLoop.GroupV.SetThree.Path.System15
public import QED.FourLoop.GroupV.SetThree.Path.System16
public import QED.FourLoop.GroupV.SetThree.Path.System17
public import QED.FourLoop.GroupV.SetThree.Path.System18
public import QED.FourLoop.GroupV.SetThree.Path.System19
public import QED.FourLoop.GroupV.SetThree.Path.System20
public import QED.FourLoop.GroupV.SetThree.Path.System21
public import QED.FourLoop.GroupV.SetThree.Path.System22
public import QED.FourLoop.GroupV.SetThree.Path.System23
public import QED.FourLoop.GroupV.SetThree.Path.System24
public import QED.FourLoop.GroupV.SetThree.Path.System25
public import QED.FourLoop.GroupV.SetThree.Path.System26
public import QED.FourLoop.GroupV.SetThree.Path.System27
public import QED.FourLoop.GroupV.SetThree.Path.System28
public import QED.FourLoop.GroupV.SetThree.Path.System29
public import QED.FourLoop.GroupV.SetThree.Path.System30
public import QED.FourLoop.GroupV.SetThree.Path.Coefficients01
public import QED.FourLoop.GroupV.SetThree.Path.Coefficients02
public import QED.FourLoop.GroupV.SetThree.Path.Coefficients03
public import QED.FourLoop.GroupV.SetThree.Path.Coefficients04
public import QED.FourLoop.GroupV.SetThree.Path.Coefficients05
public import QED.FourLoop.GroupV.SetThree.Path.Coefficients06
public import QED.FourLoop.GroupV.SetThree.Path.Coefficients07
public import QED.FourLoop.GroupV.SetThree.PathTables

/-!
# The system for the limits of the products, set 3

`factor i` and `coefficient i j` are the polynomials `c i` and `M i j`. For all slopes `i`:

* `factor_ne_zero`: `c i` is not zero;
* `system`: `c i` times the row `438 + i` of the limits is the sum of `M i j` times the row `j`;
* `coefficient_eq`: `M i j` is `c i` times the coefficient of the differential equations, with the
  denominators of the rows and of the functions;
* `coefficient_eq_zero`: `M i j` is zero for the rows `j` that do not belong to a function.
-/

@[expose] public section

open Polynomial QED.FourLoop.GroupV.Path QED.Algebra.RatCert.Replay QED.FourLoop.Passage.Leg

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The factor of the slope `i`. -/
noncomputable def factor (i : Fin 358) : ℤ[X] := (coefficientRow i).entry (coefficientRow i).n

/-- The coefficient of the row `j` in the slope `i`. -/
noncomputable def coefficient (i : Fin 358) (j : Fin 438) : ℤ[X] := (coefficientRow i).numerator j

/-- The system for the columns of one test. -/
private theorem system_of_block {a g m : ℕ}
    (h : checkSystem 438 323 7 166 9 0 358 a g m limitRow coefficientRow = true) (i : Fin 358)
    (k : Fin 438) (h1 : a ≤ k) (h2 : (k : ℕ) < a + g) :
    factor i * (Limits.rows (438 + i)).Y.numerator k =
      ∑ j : Fin 438, coefficient i j * (Limits.rows j).Y.numerator k :=
  system_of_checks (N := 438) (n := 358) (by norm_num) (by norm_num) (by norm_num) limitShapes
    coefficientShapes h i i.2 (Nat.zero_le _) (by omega) k h1 h2

/-- `c i` times the row `438 + i` of the limits is the sum of `M i j` times the row `j`. -/
theorem system (i : Fin 358) (k : Fin 438) :
    factor i * (Limits.rows (438 + i)).Y.numerator k =
      ∑ j : Fin 438, coefficient i j * (Limits.rows j).Y.numerator k := by
  rcases Nat.lt_or_ge (k : ℕ) 24 with h | h
  · exact system_of_block system1 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 48 with h | h
  · exact system_of_block system2 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 72 with h | h
  · exact system_of_block system3 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 95 with h | h
  · exact system_of_block system4 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 119 with h | h
  · exact system_of_block system5 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 143 with h | h
  · exact system_of_block system6 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 167 with h | h
  · exact system_of_block system7 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 191 with h | h
  · exact system_of_block system8 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 215 with h | h
  · exact system_of_block system9 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 239 with h | h
  · exact system_of_block system10 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 263 with h | h
  · exact system_of_block system11 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 287 with h | h
  · exact system_of_block system12 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 311 with h | h
  · exact system_of_block system13 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 333 with h | h
  · exact system_of_block system14 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 346 with h | h
  · exact system_of_block system15 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 358 with h | h
  · exact system_of_block system16 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 367 with h | h
  · exact system_of_block system17 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 379 with h | h
  · exact system_of_block system18 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 386 with h | h
  · exact system_of_block system19 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 393 with h | h
  · exact system_of_block system20 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 401 with h | h
  · exact system_of_block system21 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 406 with h | h
  · exact system_of_block system22 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 410 with h | h
  · exact system_of_block system23 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 414 with h | h
  · exact system_of_block system24 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 418 with h | h
  · exact system_of_block system25 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 421 with h | h
  · exact system_of_block system26 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 426 with h | h
  · exact system_of_block system27 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 429 with h | h
  · exact system_of_block system28 i k (by omega) h
  rcases Nat.lt_or_ge (k : ℕ) 431 with h | h
  · exact system_of_block system29 i k (by omega) h
  exact system_of_block system30 i k h k.2

/-- The coefficients for the slopes of one test. -/
private theorem coefficients_of_block {i₁ m : ℕ}
    (h : checkSlopes 438 358 207 7 20873541058560000 9 i₁ m RowFactors.factors 20 denominator lead columnEntries
      limitRow coefficientRow = true) (i : Fin 358) (h1 : i₁ ≤ i) (h2 : (i : ℕ) < i₁ + m) :
    factor i ≠ 0 ∧ (∀ j, 358 ≤ j → (coefficientRow i).numerator j = 0) ∧
      ∀ j < 358, (coefficientRow i).numerator j * ((polL (lead i)).comp (1 - X) *
        (denominator j : ℤ[X]) * limitDenominator RowFactors.factors 20 (limitRow j)) =
          -2 * X * (denominator i : ℤ[X]) * (polL (entL i (columnEntries j))).comp (1 - X) *
            (factor i * limitDenominator RowFactors.factors 20 (limitRow (438 + i))) :=
  coefficients_of_checks (N := 438) (n := 358) (by norm_num) (by norm_num) (by norm_num)
    coefficientShapes' bounds present h i i.2 h1 h2

/-- The coefficients for all slopes. -/
private theorem coefficients (i : Fin 358) :
    factor i ≠ 0 ∧ (∀ j, 358 ≤ j → (coefficientRow i).numerator j = 0) ∧
      ∀ j < 358, (coefficientRow i).numerator j * ((polL (lead i)).comp (1 - X) *
        (denominator j : ℤ[X]) * limitDenominator RowFactors.factors 20 (limitRow j)) =
          -2 * X * (denominator i : ℤ[X]) * (polL (entL i (columnEntries j))).comp (1 - X) *
            (factor i * limitDenominator RowFactors.factors 20 (limitRow (438 + i))) := by
  rcases Nat.lt_or_ge (i : ℕ) 4 with h | h
  · exact coefficients_of_block coefficients1 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 8 with h | h
  · exact coefficients_of_block coefficients2 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 16 with h | h
  · exact coefficients_of_block coefficients3 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 26 with h | h
  · exact coefficients_of_block coefficients4 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 33 with h | h
  · exact coefficients_of_block coefficients5 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 38 with h | h
  · exact coefficients_of_block coefficients6 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 45 with h | h
  · exact coefficients_of_block coefficients7 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 50 with h | h
  · exact coefficients_of_block coefficients8 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 55 with h | h
  · exact coefficients_of_block coefficients9 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 61 with h | h
  · exact coefficients_of_block coefficients10 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 66 with h | h
  · exact coefficients_of_block coefficients11 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 73 with h | h
  · exact coefficients_of_block coefficients12 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 80 with h | h
  · exact coefficients_of_block coefficients13 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 90 with h | h
  · exact coefficients_of_block coefficients14 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 101 with h | h
  · exact coefficients_of_block coefficients15 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 120 with h | h
  · exact coefficients_of_block coefficients16 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 137 with h | h
  · exact coefficients_of_block coefficients17 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 149 with h | h
  · exact coefficients_of_block coefficients18 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 162 with h | h
  · exact coefficients_of_block coefficients19 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 172 with h | h
  · exact coefficients_of_block coefficients20 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 185 with h | h
  · exact coefficients_of_block coefficients21 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 202 with h | h
  · exact coefficients_of_block coefficients22 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 228 with h | h
  · exact coefficients_of_block coefficients23 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 264 with h | h
  · exact coefficients_of_block coefficients24 i (by omega) h
  rcases Nat.lt_or_ge (i : ℕ) 298 with h | h
  · exact coefficients_of_block coefficients25 i (by omega) h
  exact coefficients_of_block coefficients26 i h i.2

/-- The factors of the slopes are not zero. -/
theorem factor_ne_zero (i : Fin 358) : factor i ≠ 0 := (coefficients i).1

/-- Only rows of functions have a coefficient. -/
theorem coefficient_eq_zero (i : Fin 358) (j : Fin 438) (h : 358 ≤ (j : ℕ)) :
    coefficient i j = 0 := (coefficients i).2.1 j h

/-- The same with the four relations left out, in the form that the tables along the path use. -/
theorem relation (i : Fin 358) (j : Fin 438) (h : 358 ≤ (j : ℕ)) :
    pathTableRow j = [] ∨ coefficient i j = 0 := .inr (coefficient_eq_zero i j h)

/-- `M i j` belongs to the coefficient of the function `j` in the equation of the function `i`. -/
theorem coefficient_eq (i j : Fin 358) : coefficient i (Fin.castLE (by norm_num) j) *
    ((pathLead i).comp (1 - X) * (hostDenominator (pathFunction j) : ℤ[X]) *
      denominatorPoly RowFactors.factors 20 (Limits.rows j).Y.K (Limits.rows j).Y.E) =
    -2 * X * (hostDenominator (pathFunction i) : ℤ[X]) * (pathCoefficient i j).comp (1 - X) *
      (factor i * denominatorPoly RowFactors.factors 20 (Limits.rows (438 + i)).Y.K
        (Limits.rows (438 + i)).Y.E) := by
  rw [denominator_eq, denominator_eq, pathLead_eq, pathCoefficient,
    eqCoef, pathSystem_getD]
  exact (coefficients i).2.2 j j.2

end QED.FourLoop.GroupV.SetThree.Path.System

end
