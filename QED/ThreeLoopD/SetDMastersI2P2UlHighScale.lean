/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Scaling a high-branch slice

Multiplication by the positive simplex quadratic maps the normalized
photon ray onto the high branch. The scaling transports both the
signed integral and integrability of its absolute value.
-/

public section

open Set Real MeasureTheory

namespace QED.ThreeLoopD

private theorem i2P2Ul_scale_image {k : ℝ} (hk : 0 < k) :
    (fun ρ : ℝ => k*ρ) '' Ioi 1 = Ioi k := by
  ext q
  constructor
  · rintro ⟨ρ,hρ,rfl⟩
    exact show k < k*ρ by simpa only [mul_one] using mul_lt_mul_of_pos_left hρ hk
  · intro (hq : k < q)
    exact ⟨q/k,(one_lt_div hk).2 hq,mul_div_cancel₀ _ hk.ne'⟩

private theorem i2P2Ul_scale_deriv (k ρ : ℝ) :
    HasDerivWithinAt (fun x : ℝ => k*x) k (Ioi 1) ρ := by
  simpa only [mul_one] using ((hasDerivAt_id' ρ).const_mul k).hasDerivWithinAt (s := Ioi 1)

private theorem i2P2Ul_scale_inj {k : ℝ} (hk : 0 < k) :
    InjOn (fun ρ : ℝ => k*ρ) (Ioi 1) :=
  fun _ _ _ _ h => mul_left_cancel₀ hk.ne' h

theorem integrableOn_i2P2Ul_high_scale {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    IntegrableOn f (Ioi k) ↔ IntegrableOn (fun ρ => k*f (k*ρ)) (Ioi 1) := by
  conv_lhs => rw [← i2P2Ul_scale_image hk]
  simpa only [abs_of_pos hk, smul_eq_mul] using
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun ρ _ => i2P2Ul_scale_deriv k ρ) (i2P2Ul_scale_inj hk) f)

theorem integral_i2P2Ul_high_scale {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    (∫ q in Ioi k, f q) = ∫ ρ in Ioi 1, k*f (k*ρ) := by
  conv_lhs => rw [← i2P2Ul_scale_image hk]
  simpa only [abs_of_pos hk, smul_eq_mul] using
    (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun ρ _ => i2P2Ul_scale_deriv k ρ) (i2P2Ul_scale_inj hk) f)

end QED.ThreeLoopD
