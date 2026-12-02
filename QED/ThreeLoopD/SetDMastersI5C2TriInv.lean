/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2TriLog
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Inversion of the continued negative polylogarithms

Inversion rewrites the triangle primitive's reciprocal arguments at the
lower endpoint of the outer integration. The real formulas follow by
differentiation and evaluation at one.
-/

public section

open Set Real QED.Polylog

namespace QED.ThreeLoopD

private theorem i5C2_log_one_add_inv {x : ℝ} (hx : 0 < x) :
    log (1 + x⁻¹) = log (1 + x) - log x := by
  rw [← log_div (by positivity) hx.ne']
  congr 1
  field_simp
  ring

theorem i5C2NegLi2_inv {x : ℝ} (hx : 0 < x) :
    i5C2NegLi2 x + i5C2NegLi2 x⁻¹ = -π ^ 2 / 6 - log x ^ 2 / 2 := by
  let F := fun t : ℝ => i5C2NegLi2 t + i5C2NegLi2 t⁻¹ + log t ^ 2 / 2
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F 0 t := by
    intro t ht
    have ht0 : 0 < t := ht
    have h1 := hasDerivAt_i5C2NegLi2 ht0
    have h2 := (hasDerivAt_i5C2NegLi2 (inv_pos.mpr ht0)).comp t (h := fun y : ℝ => y⁻¹)
      (hasDerivAt_inv ht0.ne')
    have h3 := ((hasDerivAt_log ht0.ne').fun_pow 2).div_const 2
    have h := (h1.add h2).add h3
    refine h.congr_deriv ?_
    rw [i5C2_log_one_add_inv ht0]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) (show x ∈ Ioi 0 from hx) (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
  change F x = F 1 at h
  have h1 : F 1 = -π ^ 2 / 6 := by
    simp only [F, inv_one, log_one, zero_pow two_ne_zero, zero_div, add_zero,
      i5C2NegLi2_eq (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩), Li₂_neg_one]
    ring
  rw [h1] at h
  unfold F at h
  linarith

theorem i5C2NegLi3_inv {x : ℝ} (hx : 0 < x) :
    i5C2NegLi3 x - i5C2NegLi3 x⁻¹ = -(π ^ 2 / 6) * log x - log x ^ 3 / 6 := by
  let F := fun t : ℝ => i5C2NegLi3 t - i5C2NegLi3 t⁻¹ + (π ^ 2 / 6) * log t + log t ^ 3 / 6
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F 0 t := by
    intro t ht
    have ht0 : 0 < t := ht
    have h1 := hasDerivAt_i5C2NegLi3 ht0
    have h2 := (hasDerivAt_i5C2NegLi3 (inv_pos.mpr ht0)).comp t (h := fun y : ℝ => y⁻¹)
      (hasDerivAt_inv ht0.ne')
    have h3 := (hasDerivAt_log ht0.ne').const_mul (π ^ 2 / 6)
    have h4 := ((hasDerivAt_log ht0.ne').fun_pow 3).div_const 6
    have h := ((h1.sub h2).add h3).add h4
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    have hi := i5C2NegLi2_inv ht0
    rw [← one_div t] at hi
    linear_combination 6 * hi
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) (show x ∈ Ioi 0 from hx) (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
  change F x = F 1 at h
  have h1 : F 1 = 0 := by simp [F]
  rw [h1] at h
  unfold F at h
  linarith

end QED.ThreeLoopD
