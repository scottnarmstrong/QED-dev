/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourPhotonData

/-!
# Mixed partial fractions on the photon ray

The six physical root labels are those of the affine table. The
outside logarithm rows have only negative poles, and the sole
centered root is treated separately.
-/

public section

open scoped BigOperators

namespace QED.ThreeLoopE

/-- The noncentered roots of the four-term formula are strictly negative. -/
theorem i1FourPhotonRoot_neg {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    {i : Fin 14} (h8 : i ≠ 8) (h5 : i ≠ 5) : i1FourPhotonRoot y i < 0 := by
  unfold i1FourPhotonRoot
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (i1LastAffine_intercept_pos h0 h1 h2 h3 h4 _ h8))
    (i1LastAffine_slope_pos h0 h1 h2 h3 h4 _ h5)

/-- The four-term formula uses the same six roots as the grouped photon integral. -/
theorem i1FourPhotonRoot_eq (y : Fin 8 → ℝ) (i : Fin 6) :
    i1FourPhotonRoot y (i.natAdd 8) = i1LastRoot y i := rfl

private theorem i1FourPhotonRoot_ne {y : Fin 8 → ℝ} (hi : Function.Injective (i1LastRoot y))
    {i j : Fin 6} (h : i ≠ j) :
    i1FourPhotonRoot y (i.natAdd 8) ≠ i1FourPhotonRoot y (j.natAdd 8) := hi.ne h

/-- The centered determinant term's two simple coefficients and its double coefficient. -/
theorem i1FourPhotonRational_center {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) {x : ℝ} (hx : 0 ≤ x)
    (hN : x ≠ i1FourPhotonRoot y 8) :
    let r := i1FourPhotonRoot y 8
    let v := i1FourPhotonRoot y 10
    let w := i1FourPhotonRoot y 11
    let a := i1FourDeterminantSimple y 0 8 10 11
    let c := i1FourDeterminantSimple y 0 8 11 10
    let b := i1FourDeterminantDouble y 0 8 10 11
    i1FourPhotonRational y 0 x =
      a/(x-v)+c/(x-w)-(a+c)/(x-r)+b/(x-r)^2 := by
  have hs (i : Fin 14) (h : i ≠ 5) := (i1LastAffine_slope_pos h0 h1 h2 h3 h4 i h).ne'
  have hn (i : Fin 14) (h : i ≠ 8) (h' : i ≠ 5) : x ≠ i1FourPhotonRoot y i :=
    ne_of_gt ((i1FourPhotonRoot_neg h0 h1 h2 h3 h4 h h').trans_le hx)
  exact i1FourDeterminant_partialFraction (hs 10 (by decide)) (hs 11 (by decide))
    (hs 8 (by decide)) (i1FourPhotonRoot_ne hi (i := 2) (j := 3) (by decide))
    (i1FourPhotonRoot_ne hi (i := 2) (j := 0) (by decide))
    (i1FourPhotonRoot_ne hi (i := 3) (j := 0) (by decide))
    (hn 10 (by decide) (by decide)) (hn 11 (by decide) (by decide)) hN

/-- The three outside rational weights equal their explicitly indexed partial fractions. -/
theorem i1FourPhotonRational_outside {y : Fin 8 → ℝ}
    (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hi : Function.Injective (i1LastRoot y)) {x : ℝ} (hx : 0 ≤ x) (row : Fin 3) :
    i1FourPhotonRational y row.succ x =
      ∑ i, (i1FourOutsideSimple y row i/(x-i1FourPhotonRoot y (i1FourOutsideRootIndex row i)) +
        i1FourOutsideDouble y row i/(x-i1FourPhotonRoot y (i1FourOutsideRootIndex row i))^2) := by
  have hs (i : Fin 14) (h : i ≠ 5) := (i1LastAffine_slope_pos h0 h1 h2 h3 h4 i h).ne'
  have hn (i : Fin 14) (h : i ≠ 8) (h' : i ≠ 5) : x ≠ i1FourPhotonRoot y i :=
    ne_of_gt ((i1FourPhotonRoot_neg h0 h1 h2 h3 h4 h h').trans_le hx)
  simp only [Fin.sum_univ_three]
  fin_cases row
  · have H := i1FourDeterminant_partialFraction (y := y) (n := 1) (x := x)
      (hs 10 (by decide)) (hs 11 (by decide)) (hs 9 (by decide))
      (i1FourPhotonRoot_ne hi (i := 2) (j := 3) (by decide))
      (i1FourPhotonRoot_ne hi (i := 2) (j := 1) (by decide))
      (i1FourPhotonRoot_ne hi (i := 3) (j := 1) (by decide))
      (hn 10 (by decide) (by decide)) (hn 11 (by decide) (by decide))
      (hn 9 (by decide) (by decide))
    simp [i1FourPhotonRational,i1FourOutsideSimple,i1FourOutsideDouble,i1FourOutsideRootIndex]
    rw [neg_div, H]
    ring
  · have H := i1FourCorrection_partialFraction (y := y) (n := 10) (x := x)
      (hs 11 (by decide)) (hs 12 (by decide))
      (i1FourPhotonRoot_ne hi (i := 3) (j := 4) (by decide))
      (hn 11 (by decide) (by decide)) (hn 12 (by decide) (by decide))
    simp [i1FourPhotonRational,i1FourOutsideSimple,i1FourOutsideDouble,i1FourOutsideRootIndex]
    rw [H]
    ring
  · have H := i1FourCorrection_partialFraction (y := y) (n := 11) (x := x)
      (hs 10 (by decide)) (hs 13 (by decide))
      (i1FourPhotonRoot_ne hi (i := 2) (j := 5) (by decide))
      (hn 10 (by decide) (by decide)) (hn 13 (by decide) (by decide))
    simp [i1FourPhotonRational,i1FourOutsideSimple,i1FourOutsideDouble,i1FourOutsideRootIndex]
    rw [H]
    ring

end QED.ThreeLoopE
