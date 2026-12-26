/-
Portions adapted from QED/ChainProof/
SetCRegBndFTC.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Affine rescaling and integration by parts at fixed cutoffs
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Centered
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

variable {A k : ℝ}

theorem affine_int (h : Ready T R) (hA : 0 < A) (hk : 0 < k) :
    IntegrableOn (fun z => R (A+k*z)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff (fun z => R (A+z)) 0 hk).2
    (by simpa only [mul_zero] using shift h hA.le)

theorem affine_diff (h : Ready T R) {z : ℝ} (hs : 0 < A+k*z) :
    HasDerivAt (fun w => R (A+k*w)) (deriv R (A+k*z)*k) z := by
  obtain ⟨_,hc⟩ := h.decay
  have h' : HasDerivAt (fun w : ℝ => A+k*w) k z := by
    simpa using ((hasDerivAt_id' z).const_mul k).const_add A
  exact (hc.smooth _ hs).hasDerivAt.comp z h'

theorem affine_weight (h : Ready T R) (hA : 0 < A) (hk : 0 < k)
    {w : ℝ → ℝ} (hw : Measurable w) (hC : 0 ≤ C)
    (hb : ∀ z : ℝ, 0 < z → |w z| ≤ C*(1+(A+k*z))) :
    IntegrableOn (fun z => w z * deriv R (A+k*z)) (Ioi 0) ∧
    Tendsto (fun z => w z * R (A+k*z)) atTop (𝓝 0) := by
  constructor
  · have hj := (integrableOn_Ioi_comp_mul_left_iff (fun u => (1+(A+u))*deriv R (A+u))
      0 hk).2 (by simpa only [mul_zero] using deriv_shift h hA.le)
    refine (hj.norm.const_mul C).mono'
      (hw.mul ((measurable_deriv _).comp (measurable_const.add
        (measurable_const.mul measurable_id)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hs : 0 < A+k*z := add_pos hA (mul_pos hk hz)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (add_pos one_pos hs),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb z hz) (abs_nonneg _)
  obtain ⟨K,hK⟩ := h.decay
  have ht : Tendsto (fun z => 1+(A+k*z)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_atTop_add_const_left atTop A
      ((tendsto_const_mul_atTop_of_pos hk).2 tendsto_id))
  have ht' : Tendsto (fun z => C*K*(1+(A+k*z))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ht).const_mul (C*K)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hs := add_pos hA (mul_pos hk hz)
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (hb z hz) (hK.bound _ hs) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

theorem primitive (h : Ready T R) (hA : 0 < A) (hk : 0 < k) :
    IntegrableOn (fun z => deriv R (A+k*z)) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), deriv R (A+k*z)) = -R A/k := by
  obtain ⟨hi,ht⟩ := affine_weight h hA hk (w := fun _ => 1) measurable_const
    zero_le_one fun z hz => by
      rw [abs_one,one_mul]
      exact le_add_of_nonneg_right (add_pos hA (mul_pos hk hz)).le
  simp only [one_mul] at hi ht
  refine ⟨hi,(eq_div_iff hk.ne').2 ?_⟩
  rw [← integral_mul_const]
  have hd (z : ℝ) (hz : z ∈ Ici 0) := affine_diff h
    (add_pos_of_pos_of_nonneg hA (mul_nonneg hk.le hz))
  simpa only [mul_zero, add_zero, zero_sub] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi.mul_const k) ht
theorem linear_primitive (h : Ready T R) (hA : 0 < A) (hk : 0 < k) :
    IntegrableOn (fun z => z * deriv R (A+k*z)) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), z * deriv R (A+k*z)) = -photonTail R A / k^2 := by
  let F := fun z => R (A+k*z)
  obtain ⟨hI,hTop⟩ := affine_weight h hA hk (w := id) measurable_id
    (inv_pos.mpr hk).le (fun z hz => by
      rw [id_eq,abs_of_pos hz,← div_eq_inv_mul,le_div_iff₀ hk]
      nlinarith)
  have hF := affine_int h hA hk
  have hZero : Tendsto (fun z => z * F z) (𝓝[>] 0) (𝓝 0) := by
    have hd := affine_diff h (z := 0)
      (show 0 < A+k*0 by simpa only [mul_zero,add_zero] using hA)
    have hC : ContinuousAt (fun z => z * F z) 0 := continuousAt_id.mul hd.continuousAt
    simpa only [zero_mul] using hC.tendsto.mono_left nhdsWithin_le_nhds
  have e := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u := id) (u' := fun _ => 1)
    (v := F) (v' := fun z => deriv R (A + k * z) * k)
    (fun z _ => hasDerivAt_id z)
    (fun z hz => affine_diff h (add_pos hA (mul_pos hk hz)))
    (by
      change Integrable (fun z => z * (deriv R (A + k * z) * k)) (volume.restrict (Ioi 0))
      simpa only [← mul_assoc, id_eq] using hI.mul_const k)
    (by
      change IntegrableOn (fun z => 1 * F z) (Ioi 0)
      simpa only [one_mul] using hF) hZero hTop
  simp only [id_eq, ← mul_assoc, integral_mul_const, sub_self, one_mul, zero_sub] at e
  have et := integral_affine_photon_tail R 1 A 0 hk one_pos
  simp only [div_one, one_div, one_mul, add_zero, mul_zero, mul_comm _ k] at et
  refine ⟨hI, (eq_div_iff (pow_ne_zero 2 hk.ne')).2 ?_⟩
  rw [pow_two, ← mul_assoc, e]
  change -(∫ z in Ioi (0 : ℝ), R (A + k * z)) * k = -photonTail R A
  rw [et]
  field_simp


theorem shifted_primitive (c : ℝ) (h : Ready T R) (hA : 0 < A) (hk : 0 < k) :
    IntegrableOn (fun z => (z+c) * deriv R (A+k*z)) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), (z+c) * deriv R (A+k*z)) =
      -photonTail R A / k^2 - c*R A/k := by
  obtain ⟨hi, ei⟩ := primitive h hA hk
  obtain ⟨hj, ej⟩ := linear_primitive h hA hk
  have hci := hi.const_mul c
  simp only [add_mul]
  refine ⟨hj.add hci, ?_⟩
  rw [integral_add hj hci, integral_const_mul, ei, ej]
  ring

end
end QED.ChainPilot.Centered
end
