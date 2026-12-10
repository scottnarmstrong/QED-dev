/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourPhotonClosed
public import QED.ThreeLoopE.SetEMastersI1FourScaleResidues

/-!
# Grouping the photon moments by their simple scale coefficients

After the photon integration the two simple scale denominators multiply
differences of weight-two functions. The remaining four contributions
come from doubled photon poles.
-/

public section

open scoped BigOperators

namespace QED.ThreeLoopE

/-- Photon moment of a single affine logarithm at one root of the four-term table. -/
@[expose] noncomputable def i1FourPhotonAtPole (y : Fin 8 → ℝ) (r i : Fin 14) (a b : ℝ) : ℝ :=
  let v := i1LastAffine y i
  if r = 8 then i1LastCenteredMoment v.2 v.1 (i1FourPhotonRoot y r) a b
  else i1LastPoleMoment v.2 v.1 (i1FourPhotonRoot y r) a b

private theorem i1FourPhotonAtPole_linear (y : Fin 8 → ℝ) (r i : Fin 14) (a b : ℝ) :
    i1FourPhotonAtPole y r i a b =
      a*i1FourPhotonAtPole y r i 1 0 + b*i1FourPhotonAtPole y r i 0 1 := by
  by_cases hr : r = 8
  · simp only [i1FourPhotonAtPole, hr, ite_true, i1LastCenteredMoment]
    ring
  · by_cases hi : (i1LastAffine y i).2 = 0
    · simp only [i1FourPhotonAtPole, hr, hi, ite_false, ite_true, i1LastPoleMoment]
      ring
    · simp only [i1FourPhotonAtPole, hr, hi, ite_false, i1LastPoleMoment]
      ring

/-- A signed photon moment for a single row of the affine logarithm table. -/
@[expose] noncomputable def i1FourPhotonRowMoment (y : Fin 8 → ℝ) (r : Fin 14) (row : Fin 4)
    (a b : ℝ) : ℝ :=
  ∑ i, i1FourPhotonLogSign i * i1FourPhotonAtPole y r (i1FourPhotonLogIndex row i) a b

private theorem i1FourPhotonRowMoment_linear (y : Fin 8 → ℝ) (r : Fin 14) (row : Fin 4)
    (a b : ℝ) :
    i1FourPhotonRowMoment y r row a b =
      a*i1FourPhotonRowMoment y r row 1 0 + b*i1FourPhotonRowMoment y r row 0 1 := by
  unfold i1FourPhotonRowMoment
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [i1FourPhotonAtPole_linear y r _ a b]
  ring

/-- The four double-pole contributions with their exact rational coefficients. -/
@[expose] noncomputable def i1FourPhotonDoubleSum (y : Fin 8 → ℝ) : ℝ :=
  i1FourDeterminantDouble y 0 8 10 11 * i1FourPhotonRowMoment y 8 0 0 1 -
    i1FourDeterminantDouble y 1 9 10 11 * i1FourPhotonRowMoment y 9 1 0 1 +
    i1FourCorrectionDouble y 10 11 12 * i1FourPhotonRowMoment y 12 2 0 1 +
    i1FourCorrectionDouble y 11 10 13 * i1FourPhotonRowMoment y 13 3 0 1

/-- The common centered-minus-outside determinant moment. -/
@[expose] noncomputable def i1FourPhotonG0 (y : Fin 8 → ℝ) : ℝ :=
  i1FourPhotonRowMoment y 8 0 1 0 - i1FourPhotonRowMoment y 9 1 1 0

/-- The two simple moment groups paired with the reciprocal squares of the scale factors. -/
@[expose] noncomputable def i1FourPhotonG (y : Fin 8 → ℝ) (j : Fin 2) : ℝ :=
  let M (r : Fin 14) (k : Fin 4) := i1FourPhotonRowMoment y r k 1 0
  i1FourPhotonG0 y +
    ![M 12 2+M 11 1-M 11 0-M 11 2, M 13 3+M 10 1-M 10 0-M 10 3] j

private theorem i1FourPhotonCentered_rows (y : Fin 8 → ℝ) :
    let a := i1FourDeterminantSimple y 0 8 10 11
    let c := i1FourDeterminantSimple y 0 8 11 10
    i1FourPhotonCenteredEndpoint y =
      i1FourPhotonRowMoment y 8 0 (-(a+c)) (i1FourDeterminantDouble y 0 8 10 11) +
        i1FourPhotonRowMoment y 10 0 a 0 +
        i1FourPhotonRowMoment y 11 0 c 0 := by
  dsimp only
  simp [i1FourPhotonCenteredEndpoint, i1FourPhotonRowMoment, i1FourPhotonAtPole,
    i1LastEdgeSigns, i1LastEdgeSlope, i1LastEdgeOffset, i1LastEdgeIndex,
    i1FourPhotonLogSign, i1FourPhotonLogIndex, Fin.sum_univ_four]
  ring

private theorem i1FourPhotonOutside_rows (y : Fin 8 → ℝ) :
    i1FourPhotonOutsideEndpoint y =
      ∑ row : Fin 3, ∑ k : Fin 3,
        i1FourPhotonRowMoment y (i1FourOutsideRootIndex row k) row.succ
          (i1FourOutsideSimple y row k) (i1FourOutsideDouble y row k) := by
  unfold i1FourPhotonOutsideEndpoint
  apply Finset.sum_congr rfl
  intro row _
  simp only [Finset.mul_sum, i1FourPhotonRowMoment]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have H : i1FourOutsideRootIndex row k ≠ 8 := by fin_cases row <;> fin_cases k <;> decide
  simp only [i1FourPhotonAtPole, H, ite_false]

/-- The two rational scale weights multiply exactly the two simple moment groups. -/
theorem i1FourPhotonClosed_scaleGroups {s a b c d : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hK : a+c*(a+b)*s ≠ d+b*(c+d)*s) :
    let y := i1ScaleAmplitudePoint s a b c d
    let L := a+c*(a+b)*s
    let M := d+b*(c+d)*s
    s^3*i1FourPhotonClosed y = i1FourPhotonG y 0/(2*L^2*(L-M)) -
      i1FourPhotonG y 1/(2*M^2*(L-M)) + s^3*i1FourPhotonDoubleSum y := by
  let y := i1ScaleAmplitudePoint s a b c d
  let L := a+c*(a+b)*s
  let M := d+b*(c+d)*s
  let B := 1/(2*L^2*(L-M))
  let C := -(1/(2*M^2*(L-M)))
  obtain ⟨h0,h1,h2,h3⟩ := i1FourDeterminantScaleSimple hs ha hb hc hd hK
  obtain ⟨h4,h5⟩ := i1FourCorrectionScaleSimple hs ha hb hc hd hK
  have E (u v : ℝ) (h : s^3*u = v) : u = v/s^3 :=
    (eq_div_iff (pow_ne_zero 3 hs.ne')).2 (by simpa only [mul_comm] using h)
  change s^3*i1FourDeterminantSimple y 0 8 10 11 = 1/(2*M^2*(L-M)) at h0
  have h0' : s^3*i1FourDeterminantSimple y 0 8 10 11 = -C := by simpa [C] using h0
  change s^3*i1FourDeterminantSimple y 0 8 11 10 = (-1)/(2*L^2*(L-M)) at h1
  have h1' : s^3*i1FourDeterminantSimple y 0 8 11 10 = -B := by
    rw [h1, neg_div]
  change s^3*i1FourDeterminantSimple y 1 9 10 11 = 1/(2*M^2*(L-M)) at h2
  have h2' : s^3*i1FourDeterminantSimple y 1 9 10 11 = -C := by simpa [C] using h2
  change s^3*i1FourDeterminantSimple y 1 9 11 10 = (-1)/(2*L^2*(L-M)) at h3
  have h3' : s^3*i1FourDeterminantSimple y 1 9 11 10 = -B := by
    rw [h3, neg_div]
  change s^3*i1FourCorrectionDoubleRootSimple y 10 11 12 = B at h4
  change s^3*i1FourCorrectionDoubleRootSimple y 11 10 13 = (-1)/(2*M^2*(L-M)) at h5
  have h5' : s^3*i1FourCorrectionDoubleRootSimple y 11 10 13 = C := by
    rw [h5, neg_div]
  have H : B*i1FourPhotonG y 0+C*i1FourPhotonG y 1 =
      i1FourPhotonG y 0/(2*L^2*(L-M)) - i1FourPhotonG y 1/(2*M^2*(L-M)) := by
    simp only [B,C, div_eq_mul_inv]
    ring
  change s^3*i1FourPhotonClosed y =
    i1FourPhotonG y 0/(2*L^2*(L-M)) -
      i1FourPhotonG y 1/(2*M^2*(L-M)) + s^3*i1FourPhotonDoubleSum y
  rw [← H]
  rw [i1FourPhotonClosed, i1FourPhotonCentered_rows, i1FourPhotonOutside_rows]
  have hS (i : Fin 3) : i.succ = ![1,2,3] i := by fin_cases i <;> rfl
  simp [Fin.sum_univ_three, i1FourOutsideRootIndex, i1FourOutsideSimple,
    i1FourOutsideDouble, hS]
  rw [E _ _ h0', E _ _ h1', E _ _ h2', E _ _ h3', E _ _ h4, E _ _ h5']
  simp (config := { singlePass := true }) only [i1FourPhotonRowMoment_linear]
  simp only [i1FourPhotonG, i1FourPhotonG0, i1FourPhotonDoubleSum, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hs.ne']
  ring

end QED.ThreeLoopE
