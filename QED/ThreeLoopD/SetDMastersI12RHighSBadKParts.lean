/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Set (d), master I₁₂: contiguous quadratic moments by integration by parts

The derivative of the angular variable times the subtracted power
gives the adjacent beta-weight identity. It applies at both powers
needed to reduce the bulk second difference.
-/

public section

open Set Filter MeasureTheory Complex
open scoped Topology

namespace QED.ThreeLoopD

private noncomputable def i12HSBadKBoundary (b a : ℂ) (x σ : ℝ) : ℂ :=
  (σ : ℂ) * i12HSBadKWeight b σ * i12HSBadKDifference a x σ

private noncomputable def i12HSBadKBoundaryDeriv (b a : ℂ) (x σ : ℝ) : ℂ :=
  (2 * b + 1) * (i12HSBadKWeight b σ * i12HSBadKDifference a x σ) -
    2 * b * (i12HSBadKWeight (b - 1) σ * i12HSBadKDifference a x σ) -
    (2 * a * ((x ^ 2 : ℝ) : ℂ)) *
      (((σ ^ 2 : ℝ) : ℂ) * i12HSBadKWeight b σ * i12HSBadKPower (a - 1) x σ)

theorem i12HSBadKUnit_hasDerivAt (σ : ℝ) :
    HasDerivAt i12HSBadKUnit (-(2 * σ)) σ := by
  unfold i12HSBadKUnit
  simpa using (hasDerivAt_pow 2 σ).const_sub 1

theorem i12HSBadKQuadratic_hasDerivAt (x σ : ℝ) :
    HasDerivAt (i12HSBadKQuadratic x) (-(x ^ 2 * (2 * σ))) σ := by
  unfold i12HSBadKQuadratic
  simpa using ((hasDerivAt_pow 2 σ).const_mul (x ^ 2)).const_sub 1

private theorem i12HSBadKBoundary_hasDerivAt (b a : ℂ) {x σ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hs : σ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (i12HSBadKBoundary b a x) (i12HSBadKBoundaryDeriv b a x σ) σ := by
  have ht := i12HSBadKUnit_pos hs
  obtain ⟨hq, hg, -⟩ := i12HSBadK_base_bounds hx (Ioo_subset_Icc_self hs)
  have d₁ : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 σ :=
    Complex.ofRealCLM.hasDerivAt
  have d₂ := i12HSBad_hasDerivAt_cpow_real (i12HSBadKUnit_hasDerivAt σ) ht b
  have dg := i12HSBad_hasDerivAt_cpow_real (i12HSBadKQuadratic_hasDerivAt x σ) (hq.trans_le hg) a
  have d₃ := dg.sub_const (i12HSBadKWeight a x)
  have h : i12HSBadKWeight b σ =
      i12HSBadKWeight (b - 1) σ * ((i12HSBadKUnit σ : ℝ) : ℂ) := by
    unfold i12HSBadKWeight
    simpa only [sub_add_cancel, cpow_one] using
      cpow_add (b - 1) 1 (ofReal_ne_zero.mpr ht.ne')
  have e : (i12HSBadKWeight (b - 1) σ : ℂ) * ((σ ^ 2 : ℝ) : ℂ) =
      i12HSBadKWeight (b - 1) σ - i12HSBadKWeight b σ := by
    rw [h, i12HSBadKUnit]
    push_cast
    ring
  refine ((d₁.mul d₂).mul d₃).congr_deriv ?_
  simp only [i12HSBadKBoundaryDeriv, i12HSBadKDifference, i12HSBadKWeight, i12HSBadKPower,
    Pi.mul_apply, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_pow]
  unfold i12HSBadKWeight at e
  push_cast at e
  linear_combination
    (-2 * b * (((i12HSBadKQuadratic x σ : ℝ) : ℂ) ^ a -
      ((i12HSBadKUnit x : ℝ) : ℂ) ^ a)) * e

private theorem i12HSBadKBoundary_limits {b a : ℂ} (hb : -1 < b.re) (ha : a.re ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (i12HSBadKBoundary b a x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (i12HSBadKBoundary b a x) (𝓝[<] 1) (𝓝 0) := by
  let C := ‖a‖ * x ^ 2 * (i12HSBadKUnit x) ^ (a.re - 1)
  let G : ℝ → ℝ := fun σ => C * σ * (i12HSBadKUnit σ) ^ (b.re + 1)
  have hB (σ : ℝ) (hs : σ ∈ Ioo (0 : ℝ) 1) : ‖i12HSBadKBoundary b a x σ‖ ≤ G σ := by
    have ht := i12HSBadKUnit_pos hs
    unfold i12HSBadKBoundary i12HSBadKWeight
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs.1.le, norm_cpow_eq_rpow_re_of_pos ht]
    calc
      _ ≤ σ * i12HSBadKUnit σ ^ b.re * (C * i12HSBadKUnit σ) :=
        mul_le_mul_of_nonneg_left (norm_i12HSBadKDifference_le ha hx hs)
          (mul_nonneg hs.1.le (Real.rpow_nonneg ht.le _))
      _ = G σ := by unfold G; rw [Real.rpow_add_one ht.ne']; ring
  have hρ : 0 < b.re + 1 := by linarith
  have hG : Continuous G := by
    exact (continuous_const.mul continuous_id).mul
      ((Real.continuous_rpow_const hρ.le).comp (by unfold i12HSBadKUnit; fun_prop))
  have h0 : G 0 = 0 := by simp [G]
  have h1 : G 1 = 0 := by simp [G, i12HSBadKUnit, Real.zero_rpow hρ.ne']
  constructor
  · have h := hG.continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [h0] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with σ hs
    exact hB σ hs
  · have h := hG.continuousAt (x := 1) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    rw [h1] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with σ hs
    exact hB σ hs

/-- The subtracted quadratic moments satisfy an exact adjacent-weight identity. -/
theorem i12HSBadK_contiguous {b a : ℂ} (hb : -1 < b.re) (ha : a.re ≤ 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * b * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (b - 1) σ * i12HSBadKDifference a x σ) =
      (2 * b + 1) *
        (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ * i12HSBadKDifference a x σ) -
      (2 * a * ((x ^ 2 : ℝ) : ℂ)) *
        (∫ σ in Ioo (0 : ℝ) 1,
          ((σ ^ 2 : ℝ) : ℂ) * i12HSBadKWeight b σ * i12HSBadKPower (a - 1) x σ) := by
  have hi := integrableOn_i12HSBadKDelta (b := b) (by linarith) ha hx
  have hj := integrableOn_i12HSBadKDelta (b := b - 1) (by simp; linarith) ha hx
  have hk := integrableOn_i12HSBadKMoment_sq hb (a - 1) hx
  have hi' := hi.const_mul (2 * b + 1)
  have hj' := hj.const_mul (2 * b)
  have hk' := hk.const_mul (2 * a * ((x ^ 2 : ℝ) : ℂ))
  have hD : IntervalIntegrable (i12HSBadKBoundaryDeriv b a x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ((hi'.sub hj').sub hk')
  obtain ⟨h0, h1⟩ := i12HSBadKBoundary_limits hb ha hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun σ hs => i12HSBadKBoundary_hasDerivAt b a hx hs) hD h0 h1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  unfold i12HSBadKBoundaryDeriv at h
  have hij : IntegrableOn (fun σ =>
      (2 * b + 1) * (i12HSBadKWeight b σ * i12HSBadKDifference a x σ) -
        2 * b * (i12HSBadKWeight (b - 1) σ * i12HSBadKDifference a x σ)) (Ioo 0 1) :=
    hi'.sub hj'
  rw [integral_sub hij hk', integral_sub hi' hj', integral_const_mul,
    integral_const_mul, integral_const_mul, sub_zero] at h
  linear_combination -h

end QED.ThreeLoopD
