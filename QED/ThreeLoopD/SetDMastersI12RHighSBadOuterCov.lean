/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKCov
public import QED.ThreeLoopD.SetDMastersI12RFirst
import QED.DimReg.BetaPrime
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (d), master I₁₂: transport of both outer integrals

The inverse square-root scale for the bulk and the beta-prime ratio
for the face each transport the positive ray to the unit interval.
The transports preserve absolute convergence.
-/

public section

open Set Real MeasureTheory Filter

namespace QED.ThreeLoopD

theorem i12HSBad_KScale_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < i12HSBadKScale x := by
  unfold i12HSBadKScale
  exact div_pos (by nlinarith [hx.1, hx.2]) (by positivity [hx.1])

private theorem hasDerivAt_i12HSBadKScale {x : ℝ} (hx : 0 < x) :
    HasDerivAt i12HSBadKScale (-(1 / (2 * x ^ 3))) x := by
  have he' : (fun y : ℝ => ((y ^ 2)⁻¹ - 1) / 4) =ᶠ[nhds x] i12HSBadKScale := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    unfold i12HSBadKScale
    field_simp [(mem_Ioi.mp hy).ne']
  refine ((((hasDerivAt_pow 2 x).inv (pow_ne_zero _ hx.ne')).sub_const 1).div_const 4
    |>.congr_of_eventuallyEq he'.symm).congr_deriv ?_
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hx.ne']
  norm_num

private theorem injOn_i12HSBadKScale : InjOn i12HSBadKScale (Ioo (0 : ℝ) 1) := by
  intro x hx y hy h
  unfold i12HSBadKScale at h
  field_simp [hx.1.ne', hy.1.ne'] at h
  have he : x ^ 2 = y ^ 2 := by linear_combination -h
  have hxy : (x - y) * (x + y) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_right (by positivity [hx.1, hy.1]))

private theorem image_i12HSBadKScale : i12HSBadKScale '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact i12HSBad_KScale_pos hx
  · intro hz
    let s := √(1 + 4 * z)
    have hZ : 0 < z := hz
    have hs : 1 < s := by
      unfold s
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
    have hs₀ := zero_lt_one.trans hs
    have hsq : s ^ 2 = 1 + 4 * z := Real.sq_sqrt (by linarith)
    refine ⟨s⁻¹, ⟨inv_pos.mpr hs₀, inv_lt_one_of_one_lt₀ hs⟩, ?_⟩
    unfold i12HSBadKScale
    rw [inv_pow]
    field_simp [(pow_ne_zero 2 hs₀.ne')]
    linarith

/-- The positive-scale integral in the inverse square-root variable. -/
theorem i12HSBad_KScale_cov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) :
    (IntegrableOn F (Ioi 0) ↔
      IntegrableOn (fun x => (1 / (2 * x ^ 3) : ℝ) • F (i12HSBadKScale x)) (Ioo 0 1)) ∧
    (∫ z in Ioi (0 : ℝ), F z) =
      ∫ x in Ioo (0 : ℝ) 1, (1 / (2 * x ^ 3) : ℝ) • F (i12HSBadKScale x) := by
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt i12HSBadKScale (-(1 / (2 * x ^ 3))) (Ioo 0 1) x :=
    fun x hx => (hasDerivAt_i12HSBadKScale hx.1).hasDerivWithinAt
  have he : EqOn (fun x => |-(1 / (2 * x ^ 3))| • F (i12HSBadKScale x))
      (fun x => (1 / (2 * x ^ 3) : ℝ) • F (i12HSBadKScale x))
      (Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [abs_neg, abs_of_nonneg (by positivity [hx.1])]
  constructor
  · rw [← image_i12HSBadKScale, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hd injOn_i12HSBadKScale]
    exact ⟨fun h => h.congr_fun he measurableSet_Ioo, fun h =>
      h.congr_fun he.symm measurableSet_Ioo⟩
  · rw [← image_i12HSBadKScale,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd injOn_i12HSBadKScale]
    exact setIntegral_congr_fun measurableSet_Ioo he

/-- The positive-ratio integral in the face variable. -/
theorem i12HSBad_FaceScale_cov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) :
    (IntegrableOn F (Ioi 0) ↔
      IntegrableOn (fun x => (2 / (1 - x) ^ 2 : ℝ) • F (i12Rk x)) (Ioo 0 1)) ∧
    (∫ r in Ioi (0 : ℝ), F r) =
      ∫ x in Ioo (0 : ℝ) 1, (2 / (1 - x) ^ 2 : ℝ) • F (i12Rk x) := by
  let c : ℝ := 1 / 2
  have hc : 0 < c := by norm_num [c]
  have hv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : DimReg.betaPrimeSubst c x = i12Rk x := by
    unfold c DimReg.betaPrimeSubst i12Rk
    field_simp [sub_ne_zero.mpr hx.2.ne']
  have hD (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      |DimReg.betaPrimeSubstDeriv c x| = 2 / (1 - x) ^ 2 := by
    unfold c DimReg.betaPrimeSubstDeriv
    rw [abs_of_nonneg (by positivity)]
    field_simp [sub_ne_zero.mpr hx.2.ne']
  have hd := fun x hx => DimReg.hasDerivWithinAt_betaPrimeSubst hc (u := x) hx
  have hi := DimReg.injOn_betaPrimeSubst hc
  have he : EqOn (fun x => |DimReg.betaPrimeSubstDeriv c x| • F (DimReg.betaPrimeSubst c x))
      (fun x => (2 / (1 - x) ^ 2 : ℝ) • F (i12Rk x)) (Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [hD x hx, hv x hx]
  constructor
  · rw [← DimReg.image_betaPrimeSubst hc,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi]
    exact ⟨fun h => h.congr_fun he measurableSet_Ioo, fun h =>
      h.congr_fun he.symm measurableSet_Ioo⟩
  · rw [← DimReg.image_betaPrimeSubst hc,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi]
    exact setIntegral_congr_fun measurableSet_Ioo he

end QED.ThreeLoopD
