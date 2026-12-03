/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6UnitAbel
public import QED.ThreeLoopE.SetEMastersI6Moments
import QED.ThreeLoopD.SetDMastersI3FValXInt
import QED.Polylog.ExtraIntegrals

/-!
# The product of logarithms in the constant period

Integrating the share gives the dilogarithm at the negative scale.
Landen's identity reduces its compact-scale moment to two weight-four
moments.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog QED.ThreeLoopD QED.TwoLoop.UnitXClose
open scoped ENNReal

namespace QED.ThreeLoopE

private theorem i6_share_log_moment {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun x => log (1 + t * (1 - x) ^ 2) / (1 - x)) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, log (1 + t * (1 - x) ^ 2) / (1 - x)) = -dilogI (-t) / 2 := by
  let G (x : ℝ) := dilogI (-(t * (1 - x) ^ 2)) / 2
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt G (log (1 + t * (1 - x) ^ 2) / (1 - x)) x := by
    have hk : 0 < t * (1 - x) ^ 2 := mul_pos ht (sq_pos_of_pos (sub_pos.mpr hx.2))
    have h := ((((hasDerivAt_id' x).const_sub 1).pow 2).const_mul t).neg
    refine (((hasDerivAt_dilogI_of_ne (by linarith : -(t * (1 - x) ^ 2) < 1)
      (neg_ne_zero.mpr hk.ne')).comp x h).div_const 2).congr_deriv ?_
    have hx1 := sub_pos.mpr hx.2
    rw [sub_neg_eq_add]
    field_simp
    ring
  have hc : Continuous G := by
    unfold G
    have hh (x : ℝ) : ContinuousAt (fun x : ℝ => -(t * (1 - x) ^ 2)) x := by fun_prop
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn : -(t * (1 - x) ^ 2) < 1 := by
      have h := mul_nonneg ht.le (sq_nonneg (1 - x))
      linarith
    have hcomp : ContinuousAt (dilogI ∘ fun x : ℝ => -(t * (1 - x) ^ 2)) x :=
      (hasDerivAt_dilogI hn).continuousAt.comp (f := fun x : ℝ => -(t * (1 - x) ^ 2)) (hh x)
    exact hcomp.div_const 2
  have h₀ : Tendsto G (𝓝[>] 0) (𝓝 (dilogI (-t) / 2)) := by
    simpa [G] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have h₁ : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    simpa [G] using (hc.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
  obtain ⟨hi, hv⟩ := intervalIntegrable_and_integral_eq_of_nonneg hd
    (fun x hx => by
      have h := mul_nonneg ht.le (sq_nonneg (1 - x))
      exact div_nonneg (log_nonneg (by linarith)) (sub_nonneg.mpr hx.2.le))
    h₀ h₁
  exact ⟨hi, hv.trans (by ring)⟩

private theorem i6_li₂_scale {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    -dilogI (-(u / (1 - u))) = Li₂ u + log (1 - u) ^ 2 / 2 := by
  have h := i3X_dilogI_landen hu
  rw [dilogI_eq_Li₂ (show u ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith [hu.1], hu.2⟩)] at h
  linarith only [h]

private theorem i6_log_product_compact_moment :
    IntervalIntegrable (fun u =>
      (-log u / (u * (1 - u))) * ((Li₂ u + log (1 - u) ^ 2 / 2) / 2)) volume 0 1 ∧
      (∫ u in (0 : ℝ)..1, (-log u / (u * (1 - u))) *
        ((Li₂ u + log (1 - u) ^ 2 / 2) / 2)) = π ^ 4 / 60 := by
  obtain ⟨hi₁, hv₁⟩ := i6_dilog_compact_moment
  obtain ⟨hi₂, hv₂⟩ := i6_logSq_compact_moment
  have h₁ := hi₁.const_mul (-(1 / 2) : ℝ)
  have h₂ := hi₂.const_mul (-(1 / 4) : ℝ)
  have he (u : ℝ) :
      -(1 / 2) * (log u * Li₂ u / (u * (1 - u))) +
        -(1 / 4) * (log u * log (1 - u) ^ 2 / (u * (1 - u))) =
      (-log u / (u * (1 - u))) * ((Li₂ u + log (1 - u) ^ 2 / 2) / 2) := by ring
  simp_rw [← he]
  exact ⟨h₁.add h₂, by
    rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hv₁, hv₂]
    ring⟩

/-- The nonnegative lower integral of the negative log-product summand. -/
theorem i6_unit_logProduct_moment :
    (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (-i6UnitLogProduct x u / (x * (u * (1 - u))))) =
        ENNReal.ofReal (π ^ 4 / 60) := by
  let H (u : ℝ) := (-log u / (u * (1 - u))) * ((Li₂ u + log (1 - u) ^ 2 / 2) / 2)
  have hH (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ H u := by
    have hu0 := hu.1
    have hu1 := sub_pos.mpr hu.2
    have hh := neg_nonneg.mpr (log_nonpos hu.1.le hu.2.le)
    have hL := Li₂_nonneg hu.1.le
    unfold H
    positivity
  calc
    _ = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (H u) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      let t := u / (1 - u)
      let E := -log u / (u * (1 - u))
      let f (x : ℝ) := log (1 + t * (1 - x) ^ 2) / (1 - x)
      have hu0 := hu.1
      have hu1 := sub_pos.mpr hu.2
      have ht : 0 < t := by unfold t; positivity
      have hE : 0 ≤ E := by
        unfold E
        exact div_nonneg (neg_nonneg.mpr (log_nonpos hu.1.le hu.2.le)) (by positivity)
      have hf : Measurable f := by unfold f; fun_prop
      have he (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
          -i6UnitLogProduct x u / (x * (u * (1 - u))) = E * f x := by
        have hx0 := hx.1
        have hx1 := sub_pos.mpr hx.2
        have hV : (1 - x * (2 - x) * u) / (1 - u) = 1 + t * (1 - x) ^ 2 := by
          unfold t
          field_simp
          ring
        unfold i6UnitLogProduct E f
        rw [hV]
        field_simp
      have hf0 : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_
        have hpos := sub_pos.mpr hx.2
        have hlog : 0 ≤ log (1 + t * (1 - x) ^ 2) := log_nonneg
          (by linarith [mul_nonneg ht.le (sq_nonneg (1 - x))])
        exact div_nonneg hlog hpos.le
      obtain ⟨hfi, hfv⟩ := i6_share_log_moment ht
      rw [setLIntegral_congr_fun measurableSet_Ioo (fun x hx => by
        rw [he x hx, ENNReal.ofReal_mul hE]), lintegral_const_mul _ hf.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (hfi.1.mono_set Ioo_subset_Ioc_self) hf0,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hfv,
        ← ENNReal.ofReal_mul hE]
      unfold H t
      rw [show -dilogI (-(u / (1 - u))) / 2 =
        (Li₂ u + log (1 - u) ^ 2 / 2) / 2 by rw [i6_li₂_scale hu]]
    _ = _ := by
      obtain ⟨hi, hv⟩ := i6_log_product_compact_moment
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.1.mono_set Ioo_subset_Ioc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo hH), ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      exact congrArg ENNReal.ofReal hv

end QED.ThreeLoopE
