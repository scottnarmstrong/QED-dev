/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeChartDomain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Jacobian of the chart for the logarithmic period

In the chosen order q, h, w, z the chart is triangular. The two
negative diagonal entries come from the reciprocal coordinates.
-/

public section

open Set Real

namespace QED.ThreeLoopE

private abbrev ChartSpace := Fin 4 → ℝ
private abbrev Row := ChartSpace →L[ℝ] ℝ

private theorem i6_fderiv_div {F G : ChartSpace → ℝ} {F' G' : Row} {p : ChartSpace}
    (hF : HasFDerivAt F F' p) (hG : HasFDerivAt G G' p) (hG0 : G p ≠ 0) :
    HasFDerivAt (fun p => F p / G p)
      ((G p)⁻¹ • F' - (F p / (G p) ^ 2) • G') p := by
  have h := hF.mul ((hasDerivAt_inv hG0).hasFDerivAt.comp p hG)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul,
      div_eq_mul_inv]
    ring
  · exact Filter.Eventually.of_forall fun x => div_eq_mul_inv _ _

private theorem i6_selected_row_apply (i j : Fin 4) :
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)
      (Pi.single j 1) = if i = j then 1 else 0 := by
  simp [Pi.single_apply]

/-- At every chart point the absolute determinant is the positive rational Jacobian. -/
theorem i6_derivChart_hasJacobian (p : Fin 4 → ℝ) (hp : p ∈ i6DerivDomain) :
    ∃ D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivWithinAt i6DerivChart D i6DerivDomain p ∧
        |D.toLinearMap.det| = i6DerivJac (p 2) (p 0) (p 1) (p 3) := by
  obtain ⟨hw, hq, hz⟩ := hp
  let q := p 0
  let h := p 1
  let w := p 2
  let z := p 3
  have hw0 : 0 < w := hw.1
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have hw2 : 0 < 1 - 2 * w := by linarith [hw.2]
  have hq0 : 0 < q := hw.1.trans hq.1
  have hq1 : 0 < 1 - q := by linarith [hw.1, hq.2]
  have hz0 : 0 < z := hz.1
  have hh0 : 0 < h := hz.1.trans hz.2
  have hqw : 0 < q - w := sub_pos.mpr hq.1
  have hqw' : 0 < 1 - q - w := by linarith [hq.2]
  have he : 0 < h + 1 - q := by linarith
  have hhw : 0 < h + 1 - w := by linarith
  have hHw : 0 < h + w := by positivity
  let R (i : Fin 4) : Row := ContinuousLinearMap.proj i
  have H (i : Fin 4) : HasFDerivAt (fun x : ChartSpace => x i) (R i) p :=
    hasFDerivAt_apply i p
  have HC : HasFDerivAt (fun _ : ChartSpace => (1 : ℝ)) (0 : Row) p :=
    hasFDerivAt_const (1 : ℝ) p
  let W := i6DerivW w
  let V := i6DerivV w q
  let T := i6DerivH w h
  let W' : Row := w • (-R 2) + (1 - w) • R 2
  let V' : Row := (q - w) • (-R 0 - R 2) + (1 - q - w) • (R 0 - R 2)
  let T' : Row := (h + w) • (R 1 - R 2) + (h + 1 - w) • (R 1 + R 2)
  have hW : HasFDerivAt (fun x => i6DerivW (x 2)) W' p := by
    simpa only [i6DerivW, zero_sub, W', w] using (H 2).fun_mul (HC.fun_sub (H 2))
  have hV : HasFDerivAt (fun x => i6DerivV (x 2) (x 0)) V' p := by
    simpa only [i6DerivV, zero_sub, V', q, w] using
      ((H 0).fun_sub (H 2)).fun_mul ((HC.fun_sub (H 0)).fun_sub (H 2))
  have hT : HasFDerivAt (fun x => i6DerivH (x 2) (x 1)) T' p := by
    simpa only [i6DerivH, add_zero, T', h, w] using
      ((H 1).fun_add (H 2)).fun_mul (((H 1).fun_add HC).fun_sub (H 2))
  let C' : Row := (1 - q)⁻¹ • R 0 - (q / (1 - q) ^ 2) • (-R 0)
  let N' : Row := h⁻¹ • C' - (i6ChartC q / h ^ 2) • R 1
  have fC : HasFDerivAt (fun x => i6ChartC (x 0)) C' p := by
    simpa only [i6ChartC, zero_sub, C', q] using i6_fderiv_div (H 0) (HC.fun_sub (H 0)) hq1.ne'
  have fN : HasFDerivAt (fun x => i6ChartN (x 0) (x 1)) N' p := by
    simpa only [i6ChartN, N', q, h] using i6_fderiv_div fC (H 1) hh0.ne'
  let X' : Row := (q * W) • (R 1 - R 0) + (h + 1 - q) • (q • W' + W • R 0)
  let Y' : Row := h • V' + V • R 1
  let M' : Row := (h * V)⁻¹ • X' - (q * W * (h + 1 - q) / (h * V) ^ 2) • Y'
  have hfE := ((H 1).fun_add HC).fun_sub (H 0)
  have hMf := i6_fderiv_div (((H 0).fun_mul hW).fun_mul hfE) ((H 1).fun_mul hV)
    (mul_pos hh0 (mul_pos hqw hqw')).ne'
  have fM : HasFDerivAt (fun x => i6ChartM (x 2) (x 0) (x 1)) M' p := by
    simpa only [i6ChartM, q, h, w, W, V, M', X', Y', add_zero] using hMf
  let U' : Row := W • (R 1 - R 0) + (h + 1 - q) • W'
  let F' : Row := (1 - q) • T' + T • (-R 0)
  let R' : Row := ((1 - q) * T)⁻¹ • U' - (W * (h + 1 - q) / ((1 - q) * T) ^ 2) • F'
  have hRf := i6_fderiv_div (hW.fun_mul hfE) ((HC.fun_sub (H 0)).fun_mul hT)
    (mul_pos hq1 (mul_pos hHw hhw)).ne'
  have fR : HasFDerivAt (fun x => i6ChartR (x 2) (x 0) (x 1)) R' p := by
    simpa only [i6ChartR, q, h, w, W, T, R', U', F', add_zero, zero_sub] using hRf
  let r := i6ChartR w q h
  let A' : Row := z⁻¹ • (r • (R 1 - R 3) + (h - z) • R') -
    (r * (h - z) / z ^ 2) • R 3
  have fA : HasFDerivAt (fun x => i6ChartA (x 2) (x 0) (x 1) (x 3)) A' p := by
    simpa only [i6ChartA, A', r, q, h, w, z] using
      i6_fderiv_div (fR.fun_mul ((H 1).fun_sub (H 3))) (H 3) hz0.ne'
  let D := ContinuousLinearMap.pi ![C', N', M', A']
  have fD : HasFDerivAt i6DerivChart D p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i <;> first | exact fC | exact fN | exact fM | exact fA
  refine ⟨D, fD.hasFDerivWithinAt, ?_⟩
  let J := LinearMap.toMatrix' D.toLinearMap
  have EJ (i j : Fin 4) : J i j = ![C', N', M', A'] i (Pi.single j 1) := rfl
  have hTri : J.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    case «0».«1» => simp [EJ, C', R, smul_eq_mul]
    case «0».«2» => simp [EJ, C', R, smul_eq_mul]
    case «0».«3» => simp [EJ, C', R, smul_eq_mul]
    case «1».«2» => simp [EJ, N', C', R, smul_eq_mul]
    case «1».«3» => simp [EJ, N', C', R, smul_eq_mul]
    case «2».«3» => simp [EJ, M', X', Y', W', V', R, smul_eq_mul]
  have e0 : J 0 0 = (1 - q)⁻¹ ^ 2 := by
    simp only [EJ, Matrix.cons_val_zero, C', sub_apply,
      neg_apply, smul_apply, smul_eq_mul, R,
      i6_selected_row_apply]
    norm_num
    field_simp
    ring
  have e1 : J 1 1 = -(i6ChartC q / h ^ 2) := by
    simp [EJ, N', C', R, smul_eq_mul]
  have e2 : J 2 2 = q ^ 2 * (1 - q) * (h + 1 - q) * (1 - 2 * w) / (h * V ^ 2) := by
    simp [EJ, M', X', Y', W', V', R, smul_eq_mul]
    have hv : 0 < V := mul_pos hqw hqw'
    unfold V W i6DerivV i6DerivW
    field_simp
    ring
  have e3 : J 3 3 = -(r * h / z ^ 2) := by
    simp [EJ, A', R', U', F', T', W', R, smul_eq_mul]
    field_simp
    ring
  rw [← LinearMap.det_toMatrix' D.toLinearMap]
  change |J.det| = _
  rw [Matrix.det_of_isLowerTriangular J hTri, Fin.prod_univ_four, e0, e1, e2, e3]
  have hc : 0 < i6ChartC q := by unfold i6ChartC; positivity
  have hv : 0 < V := mul_pos hqw hqw'
  have hwr : 0 < W := mul_pos hw0 hw1
  have hTr : 0 < T := mul_pos hHw hhw
  have hr : 0 < r := by change 0 < W * (h + 1 - q) / ((1 - q) * T); positivity
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by positivity : 0 < i6ChartC q / h ^ 2),
    abs_of_pos (by positivity :
      0 < q ^ 2 * (1 - q) * (h + 1 - q) * (1 - 2 * w) / (h * V ^ 2)),
    abs_of_pos (by positivity : 0 < r * h / z ^ 2)]
  rfl

end QED.ThreeLoopE
