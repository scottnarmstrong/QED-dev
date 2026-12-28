/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Chain.VPChainPiHat
public import QED.TotalProof.LblSetIVa
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The one-loop vacuum polarization as an integral over the squared mass of a photon

The renormalized vacuum polarization `piHatTwo` of a fermion of mass one is the integral over
`T > 4` of `s / (s + T)`, with the positive weight
`massWeight T = √(1 - 4 / T) (1 + 2 / T) / (3 T)`.
The function `s / (s + T)`, times the propagator `1 / s`, is the propagator of a photon with the
squared mass `T`.

* `piHatTwo_eq_integral`: the spectral form;
* `massWeight_le`, `integrableOn_massWeight_mul_rpow`: the weight is at most `1 / (2 T)`, and it is
  integrable with every negative power of `T`;
* `massPhoton_le_rpow`: `s / (s + T) ≤ (s / T) ^ a` for `0 ≤ a ≤ 1`.
-/

@[expose] public section

open MeasureTheory Set
open QED.ThreeLoop (piHatTwo)

namespace QED.FourLoop.LoopA

/-- The weight of the squared mass `T` in the vacuum polarization of a fermion of mass `1`. -/
noncomputable def massWeight (T : ℝ) : ℝ := √(1 - 4 / T) * (1 + 2 / T) / (3 * T)

/-- The function which replaces the vacuum polarization: `s / (s + T)`. -/
noncomputable def massPhoton (T s : ℝ) : ℝ := s / (s + T)

/-! ### The weight -/

theorem massWeight_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ massWeight T := by
  unfold massWeight; positivity

theorem massWeight_le {T : ℝ} (hT : 4 ≤ T) : massWeight T ≤ 1 / 2 * T⁻¹ := by
  have h0 : 0 < T := by linarith
  have h1 : √(1 - 4 / T) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) h0]
  have h2 : 1 + 2 / T ≤ 3 / 2 := by
    have : 2 / T ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h0 (by norm_num)]
      linarith
    linarith
  unfold massWeight
  calc √(1 - 4 / T) * (1 + 2 / T) / (3 * T) ≤ 1 * (3 / 2) / (3 * T) := by gcongr
    _ = _ := by field_simp

theorem measurable_massWeight : Measurable massWeight := by unfold massWeight; fun_prop

/-- The weight is integrable with every negative power of `T`. -/
theorem integrableOn_massWeight_mul_rpow {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun T => massWeight T * T ^ (-a)) (Ioi 4) := by
  have h := (integrableOn_Ioi_rpow_of_lt (a := -1 - a) (by linarith)
    (by norm_num : (0 : ℝ) < 4)).const_mul (1 / 2)
  refine Integrable.mono' h (measurable_massWeight.mul (by fun_prop)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun T hT => ?_)
  have h4 : (4 : ℝ) < T := hT
  have h0 : 0 < T := by linarith
  have w0 := massWeight_nonneg h0.le
  rw [Real.norm_of_nonneg (by positivity)]
  calc massWeight T * T ^ (-a) ≤ 1 / 2 * T⁻¹ * T ^ (-a) := by
        gcongr
        exact massWeight_le h4.le
    _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add h0, Real.rpow_neg_one]
        ring

/-! ### The massive photon -/

theorem massPhoton_nonneg {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) : 0 ≤ massPhoton T s := by
  unfold massPhoton; positivity

theorem measurable_massPhoton : Measurable fun p : ℝ × ℝ => massPhoton p.1 p.2 := by
  unfold massPhoton; fun_prop

theorem massPhoton_le_rpow {T s a : ℝ} (hT : 0 < T) (hs : 0 < s) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    massPhoton T s ≤ T ^ (-a) * s ^ a := by
  have hu : 0 < s / T := div_pos hs hT
  have e : T ^ (-a) * s ^ a = (s / T) ^ a := by
    rw [Real.div_rpow hs.le hT.le, Real.rpow_neg hT.le]
    ring
  rw [e]
  unfold massPhoton
  rcases le_total (s / T) 1 with h | h
  · calc s / (s + T) ≤ s / T := by gcongr; linarith
      _ = (s / T) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hu h h1
  · calc s / (s + T) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      _ ≤ _ := Real.one_le_rpow h h0

/-! ### The spectral form -/

private theorem image_threshold : (fun v : ℝ => 4 / (1 - v ^ 2)) '' Ioo 0 1 = Ioi 4 := by
  ext T
  constructor
  · rintro ⟨v, ⟨h0, h1⟩, rfl⟩
    have hv : 0 < 1 - v ^ 2 := by nlinarith
    change 4 < 4 / (1 - v ^ 2)
    rw [lt_div_iff₀ hv]
    nlinarith [pow_pos h0 2]
  · intro hT
    have h4 : (4 : ℝ) < T := hT
    have h0 : 0 < T := by linarith
    have hd : 4 / T < 1 := (div_lt_one h0).2 h4
    have hp : 0 < 4 / T := by positivity
    refine ⟨√(1 - 4 / T), ⟨Real.sqrt_pos.2 (by linarith), ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' one_pos]
      linarith
    · change 4 / (1 - √(1 - 4 / T) ^ 2) = T
      rw [Real.sq_sqrt (by linarith)]
      field_simp
      ring

/-- **The spectral form of the vacuum polarization**, as an integral over the squared mass `T` of a
photon. -/
theorem piHatTwo_eq_integral {s : ℝ} (hs : 0 ≤ s) :
    piHatTwo s = ∫ T in Ioi 4, massWeight T * massPhoton T s := by
  have hd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun v : ℝ => 4 / (1 - v ^ 2))
      (8 * v / (1 - v ^ 2) ^ 2) (Ioo 0 1) v := by
    intro v hv
    have h : 1 - v ^ 2 ≠ 0 := by nlinarith [hv.1, hv.2]
    have h1 := (((hasDerivAt_pow 2 v).const_sub 1).fun_inv h).const_mul 4
    refine (h1.congr_deriv ?_).hasDerivWithinAt.congr_of_mem (fun x _ => by
      rw [div_eq_mul_inv]) hv
    push_cast
    field_simp
    ring
  have hi : InjOn (fun v : ℝ => 4 / (1 - v ^ 2)) (Ioo 0 1) := by
    intro v hv w hw h
    have hv' : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hw' : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
    simp only at h
    rw [div_eq_div_iff hv'.ne' hw'.ne'] at h
    exact (pow_left_inj₀ hv.1.le hw.1.le two_ne_zero).1 (by linarith)
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi
    fun T => massWeight T * massPhoton T s
  rw [image_threshold] at h
  rw [h]
  change QED.Chain.piHat s = _
  rw [QED.Chain.piHat_eq_spectral (by linarith), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hv' : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have h0 := hv.1
  have e : √(1 - 4 / (4 / (1 - v ^ 2))) = v := by
    rw [div_div_cancel₀ (by norm_num), sub_sub_cancel, Real.sqrt_sq h0.le]
  simp only [smul_eq_mul, massWeight, massPhoton, e]
  rw [abs_of_nonneg (by positivity)]
  have hq : 0 < s + 4 / (1 - v ^ 2) := by positivity
  field_simp
  ring

end QED.FourLoop.LoopA
end
