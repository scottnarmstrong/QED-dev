/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1J3Def

/-!
# Coefficients of the closed density J₃

The affine crosses of the last-photon table factor into positive polynomials, the difference
`δ = α - β` and the second collision polynomial `y₀y₄ - y₁y₃`. This gives the partial-fraction
coefficients of the four rows in closed form, and shows that the logarithms with a double pole have
a root different from that pole off the two collision loci.
-/

public section

namespace QED.ThreeLoopE

/-- The first collision polynomial is `δ = α - β`. -/
theorem i1J3_collisionA (y : Fin 8 → ℝ) : i1LastCollisionA y = i1J3Alpha y - i1J3Beta y := by
  unfold i1LastCollisionA i1J3Alpha i1J3Beta
  ring

/-- The intercept of the centred factor is `-y₂` times the second collision polynomial. -/
theorem i1J3_intercept_eight (y : Fin 8 → ℝ) :
    (i1LastAffine y 8).1 = -(y 2 * i1LastCollisionB y) := by
  simp only [i1LastAffine, i1LastCollisionB]
  norm_num
  ring

local macro "i1J3_cross" : tactic => `(tactic|
  (norm_num [i1FourPhotonCross, i1LastAffine, i1J3Alpha, i1J3Beta, i1LastCollisionB]; ring))

variable (y : Fin 8 → ℝ)

private theorem i1J3_cross_10_0 : i1FourPhotonCross y 10 0 =
    y 2 * (i1J3Alpha y + y 2 * y 3) := by i1J3_cross

private theorem i1J3_cross_10_8 : i1FourPhotonCross y 10 8 =
    -(i1J3Beta y * (i1J3Alpha y + y 2 * y 3)) := by i1J3_cross

private theorem i1J3_cross_8_10 : i1FourPhotonCross y 8 10 =
    i1J3Beta y * (i1J3Alpha y + y 2 * y 3) := by i1J3_cross

private theorem i1J3_cross_10_11 : i1FourPhotonCross y 10 11 =
    y 2 * (i1J3Alpha y - i1J3Beta y) := by i1J3_cross

private theorem i1J3_cross_11_10 : i1FourPhotonCross y 11 10 =
    -(y 2 * (i1J3Alpha y - i1J3Beta y)) := by i1J3_cross

private theorem i1J3_cross_11_0 : i1FourPhotonCross y 11 0 =
    y 2 * ((y 3 + y 4) * (y 0 + y 1 + y 2)) := by i1J3_cross

private theorem i1J3_cross_11_8 : i1FourPhotonCross y 11 8 =
    -(i1J3Alpha y * ((y 3 + y 4) * (y 0 + y 1 + y 2))) := by i1J3_cross

private theorem i1J3_cross_8_11 : i1FourPhotonCross y 8 11 =
    i1J3Alpha y * ((y 3 + y 4) * (y 0 + y 1 + y 2)) := by i1J3_cross

private theorem i1J3_cross_8_0 : i1FourPhotonCross y 8 0 =
    (i1J3Alpha y + y 2 * y 3) * ((y 3 + y 4) * (y 0 + y 1 + y 2)) := by i1J3_cross

private theorem i1J3_cross_10_1 : i1FourPhotonCross y 10 1 = y 2 * (y 2 + y 3) := by i1J3_cross

private theorem i1J3_cross_10_9 : i1FourPhotonCross y 10 9 =
    -(i1J3Beta y * (y 2 + y 3)) := by i1J3_cross

private theorem i1J3_cross_9_10 : i1FourPhotonCross y 9 10 =
    i1J3Beta y * (y 2 + y 3) := by i1J3_cross

private theorem i1J3_cross_11_1 : i1FourPhotonCross y 11 1 =
    y 2 * (y 2 + y 3 + y 4) := by i1J3_cross

private theorem i1J3_cross_11_9 : i1FourPhotonCross y 11 9 =
    -(i1J3Alpha y * (y 2 + y 3 + y 4)) := by i1J3_cross

private theorem i1J3_cross_9_11 : i1FourPhotonCross y 9 11 =
    i1J3Alpha y * (y 2 + y 3 + y 4) := by i1J3_cross

private theorem i1J3_cross_9_1 : i1FourPhotonCross y 9 1 =
    (y 2 + y 3) * (y 2 + y 3 + y 4) := by i1J3_cross

private theorem i1J3_cross_11_12 : i1FourPhotonCross y 11 12 =
    -(i1J3Alpha y * (i1J3Alpha y - i1J3Beta y)) := by i1J3_cross

private theorem i1J3_cross_12_11 : i1FourPhotonCross y 12 11 =
    i1J3Alpha y * (i1J3Alpha y - i1J3Beta y) := by i1J3_cross

private theorem i1J3_cross_12_10 : i1FourPhotonCross y 12 10 =
    y 1 * y 3 * (i1J3Alpha y - i1J3Beta y) := by i1J3_cross

private theorem i1J3_cross_10_13 : i1FourPhotonCross y 10 13 =
    -(i1J3Beta y * (i1J3Alpha y - i1J3Beta y)) := by i1J3_cross

private theorem i1J3_cross_13_10 : i1FourPhotonCross y 13 10 =
    i1J3Beta y * (i1J3Alpha y - i1J3Beta y) := by i1J3_cross

private theorem i1J3_cross_13_11 : i1FourPhotonCross y 13 11 =
    (y 2 + y 3 + y 4) * (y 0 + y 1 + y 2) * (i1J3Alpha y - i1J3Beta y) := by i1J3_cross

private theorem i1J3_slope_8 : (i1LastAffine y 8).2 = y 3 * (y 0 + y 1 + y 2) := by
  norm_num [i1LastAffine]; ring

private theorem i1J3_slope_9 : (i1LastAffine y 9).2 = y 1 + y 2 + y 3 := by
  norm_num [i1LastAffine]

private theorem i1J3_slope_12 : (i1LastAffine y 12).2 = y 0 * (y 1 + y 2 + y 3) := by
  norm_num [i1LastAffine]; ring

private theorem i1J3_slope_13 :
    (i1LastAffine y 13).2 = (y 0 + y 1 + y 2) * (y 1 + y 2 + y 3) := by
  norm_num [i1LastAffine]; ring

private theorem i1J3_cross_9_3 : i1FourPhotonCross y 9 3 =
    y 4 * (y 2 + y 3) * (y 1 + y 2 + y 3) := by i1J3_cross

private theorem i1J3_cross_9_5 : i1FourPhotonCross y 9 5 =
    (y 2 + y 3 + y 4) ^ 2 * (y 1 + y 2 + y 3) := by
  simp only [i1FourPhotonCross, i1LastAffine, Matrix.cons_val]; ring

private theorem i1J3_cross_9_7 : i1FourPhotonCross y 9 7 =
    y 4 * (y 1 + y 2 + y 3) ^ 2 * (y 2 + y 3 + y 4) := by i1J3_cross

private theorem i1J3_cross_12_2 : i1FourPhotonCross y 12 2 =
    -(y 1 * y 3 * (y 0 * y 1 * y 3 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4 + y 0 * y 3 * y 4 +
      y 1 * y 3 * y 4 + y 2 * y 3 * y 4)) := by i1J3_cross

private theorem i1J3_cross_12_3 : i1FourPhotonCross y 12 3 =
    -(y 1 * y 3 * y 4 * (y 1 + y 2 + y 3)) := by i1J3_cross

private theorem i1J3_cross_12_6 : i1FourPhotonCross y 12 6 =
    i1LastCollisionB y * ((y 1 + y 2 + y 3) * (y 0 * y 1 * y 3 + y 0 * y 1 * y 4 +
      y 0 * y 2 * y 4 + y 0 * y 3 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4)) := by i1J3_cross

private theorem i1J3_cross_12_7 : i1FourPhotonCross y 12 7 =
    i1LastCollisionB y * (y 4 * (y 1 + y 2 + y 3) ^ 2) := by i1J3_cross

private theorem i1J3_cross_13_4 : i1FourPhotonCross y 13 4 =
    (y 0 + y 1 + y 2) ^ 2 * (y 2 + y 3 + y 4) *
      (i1J3Alpha y + y 2 * y 3 + y 3 ^ 2 + y 3 * y 4) := by i1J3_cross

private theorem i1J3_cross_13_5 : i1FourPhotonCross y 13 5 =
    (y 2 + y 3 + y 4) ^ 2 * ((y 0 + y 1 + y 2) * (y 1 + y 2 + y 3)) := by i1J3_cross

private theorem i1J3_cross_13_6 : i1FourPhotonCross y 13 6 =
    i1LastCollisionB y * ((y 0 + y 1 + y 2) * (y 1 + y 2 + y 3) *
      (i1J3Alpha y + y 2 * y 3 + y 3 ^ 2 + y 3 * y 4)) := by i1J3_cross

private theorem i1J3_cross_13_7 : i1FourPhotonCross y 13 7 =
    i1LastCollisionB y * ((y 1 + y 2 + y 3) ^ 2 * (y 2 + y 3 + y 4)) := by i1J3_cross

variable {y}

/-- The six simple coefficients of the four rows are `±y₂/(2β²δ)` and `±y₂/(2α²δ)`. -/
theorem i1J3_simple (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hA : i1LastCollisionA y ≠ 0) :
    let u := y 2 / (2 * i1J3Beta y ^ 2 * (i1J3Alpha y - i1J3Beta y))
    let v := y 2 / (2 * i1J3Alpha y ^ 2 * (i1J3Alpha y - i1J3Beta y))
    i1FourDeterminantSimple y 0 8 10 11 = u ∧ i1FourDeterminantSimple y 0 8 11 10 = -v ∧
    i1FourDeterminantSimple y 1 9 10 11 = u ∧ i1FourDeterminantSimple y 1 9 11 10 = -v ∧
    i1FourCorrectionDoubleRootSimple y 10 11 12 = v ∧
    i1FourCorrectionDoubleRootSimple y 11 10 13 = -u := by
  rw [i1J3_collisionA] at hA
  have ha : 0 < i1J3Alpha y := by unfold i1J3Alpha; positivity
  have hb : 0 < i1J3Beta y := by unfold i1J3Beta; positivity
  unfold i1FourDeterminantSimple i1FourCorrectionDoubleRootSimple
  rw [i1J3_cross_10_0, i1J3_cross_10_8, i1J3_cross_10_11, i1J3_cross_11_0, i1J3_cross_11_8,
    i1J3_cross_11_10, i1J3_cross_10_1, i1J3_cross_10_9, i1J3_cross_11_1, i1J3_cross_11_9,
    i1J3_cross_11_12, i1J3_cross_10_13]
  generalize i1J3Alpha y = α at *
  generalize i1J3Beta y = β at *
  generalize α - β = δ at *
  have e1 : α + y 2 * y 3 ≠ 0 := by positivity
  have e2 : (y 3 + y 4) * (y 0 + y 1 + y 2) ≠ 0 := by positivity
  have e3 : y 2 + y 3 ≠ 0 := by positivity
  have e4 : y 2 + y 3 + y 4 ≠ 0 := by positivity
  generalize α + y 2 * y 3 = p at *
  generalize (y 3 + y 4) * (y 0 + y 1 + y 2) = q at *
  generalize y 2 + y 3 + y 4 = r at *
  generalize y 2 + y 3 = s at *
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The four double coefficients are the table `i1J3D`. -/
theorem i1J3_double (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3) (h4 : 0 < y 4)
    (hA : i1LastCollisionA y ≠ 0) :
    i1FourDeterminantDouble y 0 8 10 11 = i1J3D y 0 ∧
    -i1FourDeterminantDouble y 1 9 10 11 = i1J3D y 1 ∧
    i1FourCorrectionDouble y 10 11 12 = i1J3D y 2 ∧
    i1FourCorrectionDouble y 11 10 13 = i1J3D y 3 := by
  rw [i1J3_collisionA] at hA
  have ha : 0 < i1J3Alpha y := by unfold i1J3Alpha; positivity
  have hb : 0 < i1J3Beta y := by unfold i1J3Beta; positivity
  unfold i1FourDeterminantDouble i1FourCorrectionDouble
  rw [i1J3_cross_8_0, i1J3_cross_8_10, i1J3_cross_8_11, i1J3_cross_9_1, i1J3_cross_9_10,
    i1J3_cross_9_11, i1J3_cross_12_10, i1J3_cross_12_11, i1J3_cross_13_11, i1J3_cross_13_10,
    i1J3_slope_8, i1J3_slope_9, i1J3_slope_12, i1J3_slope_13]
  simp only [i1J3D, Matrix.cons_val]
  generalize i1J3Alpha y = α at *
  generalize i1J3Beta y = β at *
  generalize α - β = δ at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- Off the collision loci, the logarithms of the last three rows do not vanish at the double pole
of their row. -/
theorem i1J3_cross_ne_zero (h0 : 0 < y 0) (h1 : 0 < y 1) (h2 : 0 < y 2) (h3 : 0 < y 3)
    (h4 : 0 < y 4) (hB : i1LastCollisionB y ≠ 0) (row : Fin 3) (i : Fin 4) :
    i1FourPhotonCross y (i1J3Pole row.succ) (i1FourPhotonLogIndex row.succ i) ≠ 0 := by
  have ha : 0 < i1J3Alpha y := by unfold i1J3Alpha; positivity
  have e {z : ℝ} (hz : 0 < z) : i1LastCollisionB y * z ≠ 0 := mul_ne_zero hB hz.ne'
  fin_cases row <;> fin_cases i
  · change i1FourPhotonCross y 9 1 ≠ 0
    rw [i1J3_cross_9_1]; positivity
  · change i1FourPhotonCross y 9 7 ≠ 0
    rw [i1J3_cross_9_7]; positivity
  · change i1FourPhotonCross y 9 3 ≠ 0
    rw [i1J3_cross_9_3]; positivity
  · change i1FourPhotonCross y 9 5 ≠ 0
    rw [i1J3_cross_9_5]; positivity
  · change i1FourPhotonCross y 12 2 ≠ 0
    rw [i1J3_cross_12_2]; exact neg_ne_zero.mpr (by positivity)
  · change i1FourPhotonCross y 12 7 ≠ 0
    rw [i1J3_cross_12_7]; exact e (by positivity)
  · change i1FourPhotonCross y 12 3 ≠ 0
    rw [i1J3_cross_12_3]; exact neg_ne_zero.mpr (by positivity)
  · change i1FourPhotonCross y 12 6 ≠ 0
    rw [i1J3_cross_12_6]; exact e (by positivity)
  · change i1FourPhotonCross y 13 4 ≠ 0
    rw [i1J3_cross_13_4]; positivity
  · change i1FourPhotonCross y 13 7 ≠ 0
    rw [i1J3_cross_13_7]; exact e (by positivity)
  · change i1FourPhotonCross y 13 5 ≠ 0
    rw [i1J3_cross_13_5]; positivity
  · change i1FourPhotonCross y 13 6 ≠ 0
    rw [i1J3_cross_13_6]; exact e (by positivity)

end QED.ThreeLoopE
