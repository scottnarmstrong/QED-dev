/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeScaleNumerator
import QED.Polylog.ParamHPL

/-!
# Evaluation of the scale integral by its word primitive

The scale integrand is the derivative of a finite word expression.
Absolute integrability fixes the finite endpoint limit of this
primitive, so the scale integral is its shuffle constant term.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

open I6MovingLetter (one negShare negInvShare)
open I6PeriodExpr I6AffineExpr

/-- Prefix the exact two scale differentials to the affine numerator. -/
@[expose] def i6ScaleIntegrate (P : I6AffineExpr) : I6PeriodExpr :=
  prefixScale negShare P.1 ++ scale (-1) (prefixScale negInvShare P.1) ++
    scale (-1) (timesShare (prefixScale negShare P.2)) ++
    prefixScale negInvShare P.2 ++ scale (-1) (timesShare (prefixScale negInvShare P.2)) ++
    scale 2 (timesShare (prefixScale one P.2)) ++ scale (-1) (prefixScale one P.2)

private theorem i6_scaleIntegrate_deriv {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (P : I6AffineExpr) :
    HasDerivAt (fun t => value (i6ShareOfOdds s) s t (i6ScaleIntegrate P))
      ((negShare.kernel s t - negInvShare.kernel s t) * atScale s t P) t := by
  let w := i6ShareOfOdds s
  have H (a : I6MovingLetter) (Q : I6PeriodExpr) :=
    hasDerivAt_prefixScale (r := w) ⟨hs.1, hs.2.le⟩ ht a Q
  have h := ((((((H negShare P.1).fun_add ((H negInvShare P.1).const_mul (-1))).fun_add
    (((H negShare P.2).const_mul w).const_mul (-1))).fun_add (H negInvShare P.2)).fun_add
    (((H negInvShare P.2).const_mul w).const_mul (-1))).fun_add
    (((H one P.2).const_mul w).const_mul 2)).fun_add ((H one P.2).const_mul (-1))
  have ee := i6_scaleOfUnit_linear_density hs ht
  simp only [i6ScaleIntegrate, value_append, value_scale, value_timesShare,
    Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
  refine h.congr_deriv ?_
  unfold atScale
  dsimp only at ee
  rw [mul_add, ← mul_assoc (negShare.kernel s t - negInvShare.kernel s t)
    (i6ScaleOfUnit t), mul_comm (negShare.kernel s t - negInvShare.kernel s t)
    (i6ScaleOfUnit t), ee]
  unfold w
  ring

private theorem i6_scaleIntegrate_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (P : I6AffineExpr) :
    Tendsto (fun t => value (i6ShareOfOdds s) s t (i6ScaleIntegrate P)) (𝓝[>] 0) (𝓝 0) := by
  let w := i6ShareOfOdds s
  have H (a : I6MovingLetter) (ha : a.fixed ≠ QED.Polylog.HPL.Letter.zero) (Q : I6PeriodExpr) :=
    i6_value_prefixScale_zero (r := w) ⟨hs.1,hs.2.le⟩ ha Q
  have h := ((((((H negShare (by decide) P.1).add
    ((H negInvShare (by decide) P.1).const_mul (-1))).add
    (((H negShare (by decide) P.2).const_mul w).const_mul (-1))).add
    (H negInvShare (by decide) P.2)).add
    (((H negInvShare (by decide) P.2).const_mul w).const_mul (-1))).add
    (((H one (by decide) P.2).const_mul w).const_mul 2)).add
    ((H one (by decide) P.2).const_mul (-1))
  simpa only [i6ScaleIntegrate, value_append, value_scale, value_timesShare,
    Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, mul_zero, add_zero, w] using h

/-- The absolutely integrable scale density is the derivative in compact coordinates. -/
theorem i6_scale_integrand {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((1 - t) ^ 2)⁻¹ * i6DerivativeTwo (i6ShareOfOdds s) (i6ScaleOfUnit t) =
      (i6DerivW (i6ShareOfOdds s))⁻¹ *
        ((negShare.kernel s t - negInvShare.kernel s t) * atScale s t i6ScaleNumerator) := by
  let w := i6ShareOfOdds s
  let h := i6ScaleOfUnit t
  have e := i6_scaleOfUnit_density hs ht
  have E := i6_atScale_numerator hs ht
  change _ = (i6DerivW w)⁻¹ * (_ * atScale s t i6ScaleNumerator)
  unfold i6DerivativeTwo
  rw [← E, show (1 - 2 * w) / (i6DerivW w * i6DerivH w h) =
    (i6DerivW w)⁻¹ * ((1 - 2 * w) / i6DerivH w h) by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring]
  rw [← e]
  unfold i6DerivH w h
  ring

/-- A primitive on the open unit interval has the limits determined by the integral. -/
theorem i6_primitive_endpoint {F f : ℝ → ℝ} (hi : IntegrableOn f (Ioo (0 : ℝ) 1))
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt f t)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f t) t)
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    Tendsto F (𝓝[<] 1) (𝓝 (∫ t in Ioo (0 : ℝ) 1, f t)) := by
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  let G (t : ℝ) := ∫ x in (0 : ℝ)..t, f x
  have hc : ContinuousOn G (Icc 0 1) := by
    have H := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hI
    rw [← uIcc_of_le zero_le_one] at H ⊢
    exact intervalIntegral.continuousOn_primitive_interval H
  have hdG (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt G (f t) t := by
    have h := hI.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2.le)
    exact intervalIntegral.integral_hasDerivAt_right h
      ((show ContinuousOn f (Ioo (0 : ℝ) 1) from
        fun x hx => (hf x hx).continuousWithinAt).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hf t ht)
  have he (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) {l : Filter ℝ}
      (hl : Tendsto id l (𝓝[Icc (0 : ℝ) 1] z)) : Tendsto G l (𝓝 (G z)) :=
    (hc z hz).tendsto.mono_left hl
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h := he 0 ⟨le_rfl, zero_le_one⟩ (l := 𝓝[>] (0 : ℝ)) (by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      exact mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    simpa [G] using h
  have hG1 : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) := by
    apply he 1 ⟨zero_le_one, le_rfl⟩
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
    exact mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
  have e := eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one hd hdG h0 hG0
  have h := hG1.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (e ht).symm)
  unfold G at h
  rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h

/-- Finite endpoint expression for an integrable scale fiber. -/
theorem i6_scale_integral_value_of_data {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hi : IntegrableOn (i6DerivativeTwo (i6ShareOfOdds s)) (Ioi 0))
    (P : I6AffineExpr) (C : I6PeriodExpr)
    (hP : ∀ t ∈ Ioo (0 : ℝ) 1, atScale s t P = atScale s t i6ScaleNumerator)
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1,
      value (i6ShareOfOdds s) s t (i6ScaleIntegrate P) = value (i6ShareOfOdds s) s t C) :
    (∫ h in Ioi (0 : ℝ), i6DerivativeTwo (i6ShareOfOdds s) h) =
      (i6DerivW (i6ShareOfOdds s))⁻¹ *
        value (i6ShareOfOdds s) s 1 (regularScale C) := by
  let w := i6ShareOfOdds s
  let J := i6DerivW w
  let f (t : ℝ) := (negShare.kernel s t - negInvShare.kernel s t) * atScale s t i6ScaleNumerator
  let F (t : ℝ) := value w s t (i6ScaleIntegrate P)
  have hw := i6_shareOfOdds_mem hs
  have hJ : 0 < J := mul_pos hw.1 (by linarith [hw.2])
  have hi' := (i6_integrable_scaleOfUnit _).mp hi
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      J * (((1 - t) ^ 2)⁻¹ * i6DerivativeTwo w (i6ScaleOfUnit t)) = f t := by
    rw [i6_scale_integrand hs ht]
    change J * (J⁻¹ * f t) = f t
    rw [← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
  have hif : IntegrableOn f (Ioo 0 1) :=
    (hi'.const_mul J).congr ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ he))
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (f t) t := by
    have he := i6_scaleIntegrate_deriv hs ht P
    rwa [hP t ht] at he
  have hf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ContinuousAt f t := by
    have H (a : I6MovingLetter) : ContinuousAt (a.kernel s) t :=
      (i6_movingKernel_cont hs.1 a t ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have c (P : I6PeriodExpr) : ContinuousAt (fun x => value w s x P) t := by
      induction P with
      | nil => exact continuousAt_const
      | cons p P ih =>
        exact (((i6_movingHPL_control ⟨hs.1,hs.2.le⟩ p.scaleWord).1 t ht).continuousAt
          (Ioo_mem_nhds ht.1 ht.2) |>.const_mul (p.scaleCoefficient w s)).add ih
    exact ((H negShare).sub (H negInvShare)).mul
      ((c _).add ((i6_scaleOfUnit_hasDerivAt ht).continuousAt.mul (c _)))
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := i6_scaleIntegrate_zero hs _
  have hl := i6_primitive_endpoint hif hf hd h0
  have hl' : Tendsto (fun t => value w s t C) (𝓝[<] 1)
      (𝓝 (∫ t in Ioo (0 : ℝ) 1, f t)) := hl.congr' (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact hC t ht)
  have hv := limit_scale_eq_regular ⟨hs.1,hs.2.le⟩ _ hl'
  rw [← hv, i6_integral_scaleOfUnit]
  rw [← setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul]
  change _ = J⁻¹ * (J * _)
  rw [← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul]

end QED.ThreeLoopE
