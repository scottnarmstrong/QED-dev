/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3LogSqPrimitive
import QED.Polylog.ExtraIntegrals

/-!
# Endpoint identities for the real electron trilogarithm

The origin-normalized integral agrees with the power-series
trilogarithm on the unit interval. At large negative arguments an
inversion replaces it by a polynomial in the logarithm and a small argument.
-/

public section

open Real Set Filter Topology QED.Polylog QED.ThreeLoopD QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The real trilogarithm is zero at the origin. -/
theorem i3eRealTrilog_zero : i3eRealTrilog 0 = 0 := by
  simp only [i3eRealTrilog, intervalIntegral.integral_same]

/-- Agreement with the power-series trilogarithm. -/
theorem i3eRealTrilog_eq_Li₃ {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    i3eRealTrilog t = Li₃ t := by
  have hd (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun y => i3eRealTrilog y - Li₃ y) 0 u := by
    rcases eq_or_ne u 0 with rfl | hu₀
    · exact (hasDerivAt_i3eRealTrilog_zero.sub hasDerivAt_Li₃_zero).congr_deriv (sub_self _)
    · have h := hasDerivAt_i3eRealTrilog hu.2 hu₀
      rw [dilogI_eq_Li₂ hu] at h
      exact (h.sub (hasDerivAt_Li₃ (abs_lt.mpr hu) hu₀)).congr_deriv (sub_self _)
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
  simpa only [i3eRealTrilog_zero, Li₃_zero, sub_self, sub_eq_zero] using he

/-- The real trilogarithm tends to ζ(3) as its argument approaches one from below. -/
theorem tendsto_i3eRealTrilog_one_left : Tendsto i3eRealTrilog (𝓝[<] 1) (𝓝 zeta3) := by
  refine tendsto_Li₃_one_left.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with u hu
  exact (i3eRealTrilog_eq_Li₃ hu).symm

/-- The real dilogarithm tends to π²/6 as its argument approaches one from below. -/
theorem tendsto_i3eDilogI_one_left : Tendsto dilogI (𝓝[<] 1) (𝓝 (π ^ 2 / 6)) := by
  refine tendsto_Li₂_one_left.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with u hu
  exact (dilogI_eq_Li₂ hu).symm

/-- Inversion of the real trilogarithm on the negative axis. -/
theorem i3eRealTrilog_neg_inv {t : ℝ} (ht : 0 < t) :
    i3eRealTrilog (-t) - i3eRealTrilog (-t⁻¹) =
      -(π ^ 2 / 6) * log t - log t ^ 3 / 6 := by
  have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun y => i3eRealTrilog (-y) - i3eRealTrilog (-y⁻¹) +
        (π ^ 2 / 6) * log y + log y ^ 3 / 6) 0 u := by
    have hu₀ : 0 < u := hu
    have hi : 0 < u⁻¹ := inv_pos.mpr hu₀
    have h₁ := (hasDerivAt_i3eRealTrilog (show -u < 1 by linarith)
      (neg_ne_zero.mpr hu₀.ne')).comp u (hasDerivAt_id u).neg
    have h₂ := (hasDerivAt_i3eRealTrilog (show -u⁻¹ < 1 by linarith)
      (neg_ne_zero.mpr hi.ne')).comp u (hasDerivAt_inv hu₀.ne').neg
    have hl := hasDerivAt_log hu₀.ne'
    refine ((((h₁.sub h₂).add (hl.const_mul (π ^ 2 / 6))).add
      ((hl.pow 3).div_const 6))).congr_deriv ?_
    have he := i3E_dilogI_inv hu₀
    rw [one_div] at he
    simp only [Nat.reduceSub]
    field_simp [hu₀.ne']
    simp only [one_div]
    linarith only [he]
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) (show t ∈ Ioi 0 from ht) (show (1 : ℝ) ∈ Ioi 0 by norm_num)
  simp only [inv_one, sub_self, log_one, mul_zero, zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_div, add_zero] at h
  linarith only [h]

end QED.ThreeLoopE
