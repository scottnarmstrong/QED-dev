/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadPowerLogGeom
public import QED.Polylog.HPLCalculus

/-!
# Set (d), master I₁₂: finite HPL expansion at zero

The all-zero words are exact logarithms. A leading zero divides
the suffix by the scale before integration, and the other letters
use the regular affine-kernel expansion.
-/

public section

open Set Real Filter Asymptotics QED.Polylog.HPL
open scoped Topology

namespace QED.ThreeLoopD

open Letter

theorem i12HSBad_hpl_left_isBigO (w : List Letter) {δ : ℝ} (hδ : δ < 1) :
    hpl w =O[𝓝[>] 0] (fun t => t ^ (δ - 1)) := by
  obtain ⟨C, -, hC⟩ := abs_hpl_le_rpow_neg w (δ := 1 - δ) (by linarith)
    (b := 1 / 2) (by norm_num)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
    neg_sub] using hC t ⟨ht.1, ht.2.le⟩

theorem i12HSBad_hpl_right_isBigO (w : List Letter) {δ : ℝ} (hδ : δ < 1) :
    (fun t => hpl w (1 - t)) =O[𝓝[>] 0] (fun t => t ^ (δ - 1)) := by
  obtain ⟨C, -, hC⟩ := abs_hpl_le_one_sub_rpow w (ε := 1 - δ) (by linarith)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have H := hC (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
    sub_sub_cancel, neg_sub] using H

/-- Left HPL expansion through the indicated power of the scale. -/
@[expose] noncomputable def i12HSBadHplLeftSeries (n : ℕ) :
    List Letter → List I12HSBadPowerLogTerm
  | [] => [i12HSBadPowerLogConstant 1]
  | a :: w =>
    if AllZero (a :: w) then [⟨1 / ((a :: w).length.factorial : ℝ), 0, (a :: w).length⟩]
    else
      match a with
      | zero => i12HSBadPowerLogIntegrate (i12HSBadHplLeftSeries n w)
      | one => i12HSBadPowerLogGeomInt n 1 1 (i12HSBadHplLeftSeries n w)
      | negOne => i12HSBadPowerLogGeomInt n 1 (-1) (i12HSBadHplLeftSeries n w)

private theorem i12HSBad_powerLogGeomInt_positive (n : ℕ) (a b : ℝ)
    (ms : List I12HSBadPowerLogTerm) (m : I12HSBadPowerLogTerm)
    (hm : m ∈ i12HSBadPowerLogGeomInt n a b ms) : 0 < m.power := by
  apply i12HSBadPowerLogIntegrate_positive _ _ m hm
  intro u hu
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
  change 0 < 1 + v.power
  omega

private theorem i12HSBad_hplLeftSeries_positive (n : ℕ) (w : List Letter)
    (hw : ¬AllZero w) : ∀ m ∈ i12HSBadHplLeftSeries n w, 0 < m.power := by
  induction w with
  | nil => exact False.elim (hw allZero_nil)
  | cons a w ih =>
    simp only [i12HSBadHplLeftSeries, ite_eq_right hw]
    cases a with
    | zero =>
      have hw' : ¬AllZero w := fun h => hw (allZero_cons.mpr ⟨rfl, h⟩)
      exact i12HSBadPowerLogIntegrate_positive _ (ih hw')
    | one => exact i12HSBad_powerLogGeomInt_positive _ _ _ _
    | negOne => exact i12HSBad_powerLogGeomInt_positive _ _ _ _

/-- The left expansion has a remainder of order strictly higher than its truncation order. -/
theorem i12HSBad_hpl_left_series_error (n : ℕ) (w : List Letter) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) :
    (fun t => hpl w t - i12HSBadPowerLogEval (i12HSBadHplLeftSeries n w) t)
      =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ)) := by
  induction w with
  | nil =>
    simp [i12HSBadHplLeftSeries, hpl_nil, i12HSBadPowerLogEval,
      i12HSBadPowerLogConstant, I12HSBadPowerLogTerm.eval]
    exact isBigO_zero _ _
  | cons a w ih =>
    by_cases hw : AllZero (a :: w)
    · have he (t : ℝ) : i12HSBadPowerLogEval (i12HSBadHplLeftSeries n (a :: w)) t =
          log t ^ (a :: w).length / (a :: w).length.factorial := by
        simp [i12HSBadHplLeftSeries, hw, i12HSBadPowerLogEval, I12HSBadPowerLogTerm.eval,
          div_eq_mul_inv, mul_comm]
      simp only [hpl_of_allZero hw, he, sub_self]
      exact isBigO_zero _ _
    simp only [i12HSBadHplLeftSeries, ite_eq_right hw]
    have hlim := tendsto_hpl_zero hw
    have hg := i12HSBad_hpl_left_isBigO w hδ₁
    have hm := ih.trans (i12HSBad_isBigO_rpow_mono (by linarith :
      (n : ℝ) + δ - 1 ≤ (n : ℝ) + δ))
    cases a with
    | zero =>
      let P := i12HSBadHplLeftSeries n w
      let F := fun t => hpl (zero :: w) t -
        i12HSBadPowerLogEval (i12HSBadPowerLogIntegrate P) t
      let D := fun t => (hpl w t - i12HSBadPowerLogEval P t) * t⁻¹
      have hw' : ¬AllZero w := fun h => hw (allZero_cons.mpr ⟨rfl, h⟩)
      have hp := i12HSBad_hplLeftSeries_positive n w hw'
      have hI := tendsto_i12HSBadPowerLogEval_zero _ (i12HSBadPowerLogIntegrate_positive P hp)
      have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by simpa only [F, sub_zero] using hlim.sub hI
      have hd' : D =O[𝓝[>] 0] (fun t => t ^ ((n : ℝ) + δ - 1)) := by
        refine i12HSBad_isBigO_mul_rpow ih ?_
        simp only [Real.rpow_neg_one]
        exact isBigO_refl _ _
      have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (D t) t := by
        refine ((hasDerivAt_hpl_cons zero w ht).sub
          (hasDerivAt_i12HSBadPowerLogIntegrate P ht.1)).congr_deriv ?_
        simp only [D, kernel_zero, div_eq_mul_inv]
        ring
      exact i12HSBad_isBigO_of_derivative (by positivity) hd hd' h0
    | one =>
      have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          HasDerivAt (hpl (one :: w)) (1 / (1 - 1 * t) * hpl w t) t := by
        simpa only [kernel_one, one_mul, one_div] using hasDerivAt_hpl_cons one w ht
      refine (i12HSBadPowerLogGeom_approx n 1 1 0 _ hδ hδ₁ hd hg hm hlim).congr_left fun t => ?_
      rw [i12HSBadPowerLogEval_constant_cons, zero_add]
    | negOne =>
      have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          HasDerivAt (hpl (negOne :: w)) (1 / (1 - (-1) * t) * hpl w t) t := by
        simpa only [kernel_negOne, neg_one_mul, sub_neg_eq_add, one_div] using
          hasDerivAt_hpl_cons negOne w ht
      refine (i12HSBadPowerLogGeom_approx n 1 (-1) 0 _ hδ hδ₁ hd hg hm hlim).congr_left fun t => ?_
      rw [i12HSBadPowerLogEval_constant_cons, zero_add]

end QED.ThreeLoopD
