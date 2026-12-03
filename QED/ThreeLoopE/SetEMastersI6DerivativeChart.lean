/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeFubini

/-!
# An affine-factor chart for the logarithmic period

The four positive parameters after the outer photon integration are
expressed in coordinates q, h, w, z, with w < q < 1 − w and 0 < z < h.
The dilogarithm depends only on w and z, and the logarithmic
companion has explicit affine factors.
-/

public section

open Set Real

namespace QED.ThreeLoopE

/-- The quadratic in the folded photon share. -/
@[expose] def i6DerivW (w : ℝ) : ℝ := w * (1 - w)

/-- The positive gap between the two shares. -/
@[expose] def i6DerivV (w q : ℝ) : ℝ := (q - w) * (1 - q - w)

/-- The product of the shifted linear factors. -/
@[expose] def i6DerivH (w h : ℝ) : ℝ := (h + w) * (h + 1 - w)

/-- The central scale in the derivative chart. -/
@[expose] noncomputable def i6ChartC (q : ℝ) : ℝ := q / (1 - q)

/-- The positive parameter on line eight in the derivative chart. -/
@[expose] noncomputable def i6ChartN (q h : ℝ) : ℝ := i6ChartC q / h

/-- The positive parameter on line seven in the derivative chart. -/
@[expose] noncomputable def i6ChartM (w q h : ℝ) : ℝ :=
  q * i6DerivW w * (h + 1 - q) / (h * i6DerivV w q)

/-- The fractional scale used to compactify the parameter on line one. -/
@[expose] noncomputable def i6ChartR (w q h : ℝ) : ℝ :=
  i6DerivW w * (h + 1 - q) / ((1 - q) * i6DerivH w h)

/-- The positive parameter on line one in the derivative chart. -/
@[expose] noncomputable def i6ChartA (w q h z : ℝ) : ℝ := i6ChartR w q h * (h - z) / z

/-- The dilogarithm argument after factoring the quadratic. -/
@[expose] noncomputable def i6DerivZ (w z : ℝ) : ℝ := i6DerivW w / i6DerivH w z

/-- The first logarithmic factor in the affine chart. -/
@[expose] noncomputable def i6DerivL (w z : ℝ) : ℝ :=
  log (i6DerivH w z / (z * (z + 1)))

/-- The second logarithmic factor in the affine chart. -/
@[expose] noncomputable def i6DerivP (w q h z : ℝ) : ℝ :=
  log ((q * (1 - q)) ^ 2 * (1 + z) ^ 2 * i6DerivZ w z * i6DerivH w h ^ 3 /
    (h ^ 4 * (h + 1 - q) ^ 2 * i6DerivV w q))

/-- The absolute Jacobian of the chart on its positive domain. -/
@[expose] noncomputable def i6DerivJac (w q h z : ℝ) : ℝ :=
  (1 - q)⁻¹ ^ 2 * (i6ChartC q / h ^ 2) *
    (q ^ 2 * (1 - q) * (h + 1 - q) * (1 - 2 * w) / (h * i6DerivV w q ^ 2)) *
    (i6ChartR w q h * h / z ^ 2)

/-- The measure density after the determinant square cancels. -/
@[expose] noncomputable def i6DerivDensity (w q h : ℝ) : ℝ :=
  (1 - 2 * w) / (i6DerivW w * q * (1 - q) * i6DerivH w h)

/-- The derivative integrand in the affine-factor chart. -/
@[expose] noncomputable def i6DerivChartKernel (w q h z : ℝ) : ℝ :=
  i6DerivDensity w q h * i6OuterMoment (i6DerivL w z) (i6DerivP w q h z) (i6DerivZ w z)

/-- The expression as a sum of the two quadratics in the chart. -/
theorem i6_derivH_expand (w h : ℝ) : i6DerivH w h = h * (h + 1) + i6DerivW w := by
  unfold i6DerivH i6DerivW
  ring

/-- The chart maps its domain into the positive parameter orthant. -/
theorem i6_chart_params_pos {w q h z : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hq : q ∈ Ioo w (1 - w))
    (hz : z ∈ Ioo (0 : ℝ) h) :
    0 < i6ChartA w q h z ∧ 0 < i6ChartC q ∧ 0 < i6ChartM w q h ∧ 0 < i6ChartN q h := by
  have hw0 := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hq0 := hw0.trans hq.1
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have hv1 := sub_pos.mpr hq.1
  have hv2 : 0 < 1 - q - w := by linarith [hq.2]
  have hz0 := hz.1
  have h0 := hz0.trans hz.2
  have hhz := sub_pos.mpr hz.2
  have he : 0 < h + 1 - q := by linarith
  have hhw : 0 < h + 1 - w := by linarith
  unfold i6ChartA i6ChartM i6ChartN i6ChartR i6ChartC i6DerivV i6DerivH i6DerivW
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

private theorem i6_chart_coefficients {w q h z : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hq : q ∈ Ioo w (1 - w))
    (hz : z ∈ Ioo (0 : ℝ) h) :
    let a := i6ChartA w q h z
    let c := i6ChartC q
    let m := i6ChartM w q h
    let n := i6ChartN q h
    let B := q ^ 2 * i6DerivH w h / (h ^ 2 * i6DerivV w q)
    let D := q ^ 2 * (h + 1 - q) / (h * (1 - q) * i6DerivV w q)
    let d := B * i6ChartR w q h * h / z
    i6OuterU0 a c m n = d * (1 + z) ∧ i6OuterU1 c m n = B ∧
      i6OuterF1 c m n = D ∧ i6OuterDelta a c m n = d := by
  have hw0 := hw.1
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have hv1 := sub_pos.mpr hq.1
  have hv2 : 0 < 1 - q - w := by linarith [hq.2]
  have hz0 := hz.1
  have hh0 := hz0.trans hz.2
  have hhw : 0 < h + 1 - w := by linarith [hw.2]
  have hHw : 0 < h + w := by positivity
  dsimp only
  unfold i6OuterDelta i6OuterU0 i6OuterU1 i6OuterF1 i6ChartA i6ChartN i6ChartC i6ChartM
  unfold i6ChartR i6DerivW i6DerivH i6DerivV
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The logarithmic kernel and the measure transform together to the affine chart. -/
theorem i6_derivChart_density_eq {w q h z : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (hq : q ∈ Ioo w (1 - w))
    (hz : z ∈ Ioo (0 : ℝ) h) :
    i6DerivJac w q h z *
      i6OuterLog (i6ChartA w q h z) (i6ChartC q) (i6ChartM w q h) (i6ChartN q h) =
        i6DerivChartKernel w q h z := by
  let a := i6ChartA w q h z
  let c := i6ChartC q
  let m := i6ChartM w q h
  let n := i6ChartN q h
  let B := q ^ 2 * i6DerivH w h / (h ^ 2 * i6DerivV w q)
  let D := q ^ 2 * (h + 1 - q) / (h * (1 - q) * i6DerivV w q)
  let d := B * i6ChartR w q h * h / z
  have ⟨eA, eB, eD, ed⟩ := i6_chart_coefficients hw hq hz
  change i6OuterU0 a c m n = d * (1 + z) at eA
  change i6OuterU1 c m n = B at eB
  change i6OuterF1 c m n = D at eD
  change i6OuterDelta a c m n = d at ed
  have hw0 := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hq0 := hw0.trans hq.1
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have hv1 := sub_pos.mpr hq.1
  have hv2 : 0 < 1 - q - w := by linarith [hq.2]
  have hz0 := hz.1
  have hh0 := hz0.trans hz.2
  have he : 0 < h + 1 - q := by linarith
  have hhw : 0 < h + 1 - w := by linarith
  have hHw : 0 < h + w := by positivity
  have hzw : 0 < z + 1 - w := by linarith
  have hZw : 0 < z + w := by positivity
  have hW : 0 < i6DerivW w := mul_pos hw0 hw1
  have hH : 0 < i6DerivH w h := mul_pos hHw hhw
  have hZ : 0 < i6DerivH w z := mul_pos hZw hzw
  have hV : 0 < i6DerivV w q := mul_pos hv1 hv2
  have hb : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hd : 0 < d := by unfold d i6ChartR; positivity
  have hA' : D = d * z / i6DerivW w := by
    unfold D d B i6ChartR
    field_simp
  have hAD : d * (1 + z) * D = d ^ 2 * (z * (z + 1)) / i6DerivW w := by
    rw [hA']
    ring
  have eC : B * i6OuterF0 a c m n = d ^ 2 * i6DerivH w z / i6DerivW w := by
    have H := i6_outer_det a c m n
    rw [eA, eB, eD, ed, hAD] at H
    rw [i6_derivH_expand]
    field_simp at H ⊢
    linear_combination H
  have hc : i6OuterF0 a c m n = d ^ 2 * i6DerivH w z / (i6DerivW w * B) := by
    apply (eq_div_iff (mul_pos hW hb).ne').mpr
    field_simp at eC
    linear_combination eC
  have eJ : i6DerivJac w q h z / d ^ 2 = i6DerivDensity w q h := by
    unfold i6DerivJac d B i6ChartR i6ChartC i6DerivDensity
    field_simp
  have eP : (d * (1 + z)) ^ 2 * B ^ 2 / (D ^ 2 * i6OuterF0 a c m n) =
      (q * (1 - q)) ^ 2 * (1 + z) ^ 2 * i6DerivZ w z * i6DerivH w h ^ 3 /
        (h ^ 4 * (h + 1 - q) ^ 2 * i6DerivV w q) := by
    rw [hc]
    unfold D B i6DerivZ
    field_simp
  change i6DerivJac w q h z * i6OuterLog a c m n = _
  unfold i6OuterLog i6DerivChartKernel i6DerivP i6DerivL
  dsimp only
  rw [eA, eB, eD, ed, eP, hAD, eC]
  have eL : (d ^ 2 * i6DerivH w z / i6DerivW w) / (d ^ 2 * (z * (z + 1)) / i6DerivW w) =
      i6DerivH w z / (z * (z + 1)) := by field_simp
  have ez : d ^ 2 / (d ^ 2 * i6DerivH w z / i6DerivW w) =
      i6DerivW w / i6DerivH w z := by field_simp
  rw [eL, ez, ← eJ]
  unfold i6DerivZ
  ring

end QED.ThreeLoopE
