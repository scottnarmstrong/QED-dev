/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Int
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (d), master `I₁₂`: reversal of the positive term's two inner integrals

The slice change of variable in
`QED/ThreeLoopD/SetDMastersI12RHighSBadR1Cov.lean` preserves the norm integrals.
This transfers absolute convergence to the curved region before reversing
the order of integration. Its inner integral in `u` is the exact `U` kernel.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The nonnegative root `w` of `z=w(1+w)` for `z ≥ 0`. -/
@[expose] noncomputable def i12HSWofZ (z : ℝ) : ℝ := (Real.sqrt (1 + 4 * z) - 1) / 2

/-- The root used in the forward positive slice is nonnegative. -/
theorem i12HSWofZ_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ i12HSWofZ z := by
  have h : 1 ≤ Real.sqrt (1 + 4 * z) :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  unfold i12HSWofZ
  linarith

/-- The positive parabolic substitution and its inverse. -/
theorem i12HSWofZ_mul_one_add {z : ℝ} (hz : 0 ≤ z) :
    i12HSWofZ z * (1 + i12HSWofZ z) = z := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + 4 * z by linarith)
  unfold i12HSWofZ
  nlinarith only [h]

private theorem integral_norm_i12HSR1Pos_cov (ε : ℂ) {c u : ℝ}
    (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo (0 : ℝ) 1, ‖i12HSR1Positive ε c t u‖) =
      ∫ z in Ioo (0 : ℝ) (u / (1 - u) ^ 2), ‖i12HSR1Mellin ε c z * i12HSURaw ε z u‖ := by
  let s := Ioo (0 : ℝ) (u / (1 - u) ^ 2)
  have hs : MeasurableSet s := measurableSet_Ioo
  have hd : ∀ z ∈ s, HasDerivWithinAt (i12HSR1PosT u) (i12HSR1PosJ u z) s z :=
    fun z hz => (hasDerivAt_i12HSR1PosT hu hz.1.le).hasDerivWithinAt
  have hinj := ((i12HSR1Pos_mono hu).mono Ioo_subset_Icc_self).injOn
  rw [← i12HSR1Pos_img hu, integral_image_eq_integral_abs_deriv_smul hs hd hinj]
  apply setIntegral_congr_fun hs
  intro z hz
  have h := congrArg norm (i12HSR1Pos_pulled_eq ε hc hu hz)
  dsimp only at h ⊢
  simpa only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul] using h

private theorem i12HSR1_positive_pair {ε : ℂ} {c : ℝ} (hc : 0 < c)
    (hI : IntegrableOn (fun p : ℝ × ℝ => i12HSR1Positive ε c p.1 p.2)
      (Ioo 0 1 ×ˢ Ioo 0 1)) :
    (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, i12HSR1Positive ε c p.1 p.2) =
      ∫ z in Ioi (0 : ℝ), i12HSR1Mellin ε c z * i12HSUParam ε (i12HSWofZ z) := by
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1) with hμ
  let F : ℝ × ℝ → ℂ := fun p => i12HSR1Positive ε c p.1 p.2
  let s : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0 : ℝ) (p.2 / (1 - p.2) ^ 2)}
  let G : ℝ × ℝ → ℂ := s.indicator fun p => i12HSR1Mellin ε c p.1 * i12HSURaw ε p.1 p.2
  have hS : MeasurableSet s := by
    change MeasurableSet ({p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 < p.2 / (1 - p.2) ^ 2})
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst (by fun_prop))
  have hGm : Measurable G := by
    apply Measurable.indicator _ hS
    unfold i12HSR1Mellin i12Phi0 i12HSURaw
    fun_prop
  have hF : Integrable F (μ.prod μ) := by
    rw [hμ, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hI
  have hPu : ∀ u : ℝ, (fun z => G (z, u)) =
      (Ioo (0 : ℝ) (u / (1 - u) ^ 2)).indicator
        (fun z => i12HSR1Mellin ε c z * i12HSURaw ε z u) := by
    intro u
    funext z
    simp only [G, s, indicator_apply, mem_ofPred_eq]
  have hae : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) 1 ∧ Integrable (fun t => F (t, u)) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hF.prod_left_ae] with u hu hi
    exact ⟨hu, hi⟩
  have hG : Integrable G (volume.prod μ) := by
    refine (integrable_prod_iff' hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hae] with u hu
      rw [hPu, integrable_indicator_iff measurableSet_Ioo]
      exact (i12HSR1Pos_cov ε hc hu.1).1.1 hu.2
    · refine hF.integral_norm_prod_right.congr ?_
      filter_upwards [hae] with u hu
      change (∫ t in Ioo (0 : ℝ) 1, ‖F (t, u)‖) = ∫ z, ‖G (z, u)‖
      simp_rw [congrFun (hPu u), norm_indicator_eq_indicator_norm,
        integral_indicator measurableSet_Ioo]
      exact integral_norm_i12HSR1Pos_cov ε hc hu.1
  have hEq : (∫ p, F p ∂(μ.prod μ)) = ∫ p, G p ∂(volume.prod μ) := by
    rw [integral_prod_symm F hF, integral_prod_symm G hG]
    apply integral_congr_ae
    filter_upwards [hae] with u hu
    rw [hPu, integral_indicator measurableSet_Ioo]
    exact (i12HSR1Pos_cov ε hc hu.1).2
  have hQ : ∀ z : ℝ, (∫ u, G (z, u) ∂μ) =
      (Ioi (0 : ℝ)).indicator (fun z => i12HSR1Mellin ε c z *
        i12HSUParam ε (i12HSWofZ z)) z := by
    intro z
    by_cases hz : 0 < z
    · let w := i12HSWofZ z
      have hw : 0 ≤ w := i12HSWofZ_nonneg hz.le
      have hwz : w * (1 + w) = z := i12HSWofZ_mul_one_add hz.le
      have ha : 0 ≤ w / (1 + w) := div_nonneg hw (by positivity)
      have hb : Ioo (w / (1 + w)) 1 ⊆ Ioo (0 : ℝ) 1 :=
        Ioo_subset_Ioo_left ha
      have he : ∀ u ∈ Ioo (0 : ℝ) 1,
          G (z, u) = (Ioo (w / (1 + w)) 1).indicator
            (fun v => i12HSR1Mellin ε c z * i12HSURaw ε z v) u := by
        intro u hu
        have hiff := i12HSR1Pos_slice_iff hw hu
        rw [hwz] at hiff
        simp only [G, s, indicator_apply, mem_ofPred_eq, mem_Ioo, hz, true_and, hiff, hu.2,
          and_true]
      rw [indicator_of_mem (mem_Ioi.2 hz), hμ,
        setIntegral_congr_fun measurableSet_Ioo he, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr hb, integral_const_mul, i12HSUParam_eq_raw ε hw, hwz]
    · have he : (fun u => G (z, u)) = 0 := by
        funext u
        simp only [G, s, indicator_apply, mem_ofPred_eq, mem_Ioo, hz, false_and, ite_false,
          Pi.zero_apply]
      have hn : z ∉ Ioi (0 : ℝ) := fun h => hz h
      rw [he, indicator_of_notMem hn]
      exact integral_zero _ _
  rw [show (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, i12HSR1Positive ε c p.1 p.2) =
      ∫ p, F p ∂(μ.prod μ) by rw [hμ, Measure.prod_restrict, ← Measure.volume_eq_prod],
    hEq, integral_prod G hG]
  simp_rw [hQ]
  rw [integral_indicator measurableSet_Ioi]

/-- The positive cube integral is the Mellin factor integrated against the exact kernel `U`. -/
theorem integral_i12HSR1_positive {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (hε₀ : 0 < ε.re) :
    (∫ p in i12Cube, i12HSR1Positive ε (p.1 * (1 - p.1)) p.2.1 p.2.2) =
      ∫ y in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        i12HSR1Mellin ε (y * (1 - y)) z * i12HSUParam ε (i12HSWofZ z) := by
  have h := (integrableOn_i12HSR1Phi0_terms hε hε₀).1
  set μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1) with hμ
  set ν : Measure (ℝ × ℝ) := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) with hν
  let f : ℝ × ℝ × ℝ → ℂ := fun p => i12HSR1Positive ε (p.1 * (1 - p.1)) p.2.1 p.2.2
  have hf : Integrable f (μ.prod ν) := by
    rw [hμ, hν, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact h
  rw [show (∫ p in i12Cube, i12HSR1Positive ε (p.1 * (1 - p.1)) p.2.1 p.2.2) =
    ∫ p, f p ∂(μ.prod ν) by rw [hμ, hν, Measure.prod_restrict, ← Measure.volume_eq_prod],
    integral_prod f hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with y hy hy'
  exact i12HSR1_positive_pair (mul_pos hy'.1 (sub_pos.mpr hy'.2)) hy

end QED.ThreeLoopD
