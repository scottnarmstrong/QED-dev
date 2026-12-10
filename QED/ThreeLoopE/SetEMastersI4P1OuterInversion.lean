/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterDilog
public import QED.ThreeLoopE.SetEMastersI4P2ScaleTrilog
import QED.ThreeLoopD.SetDMastersI3FValE3
import QED.TwoLoop.UnitXXiDilog
import QED.Polylog.Reflection

/-!
# Set (e), master I₄: inversion of dilogarithms and trilogarithms

Inversion turns the unbounded endpoint arguments into reciprocal
arguments tending to zero, plus explicit polynomials in a logarithm.
-/

public section

open Set Real QED.Polylog QED.ThreeLoopD QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

theorem i4_outer_dilog_inv_pos {x : ℝ} (hx : 1 < x) :
    i4RealDilog x + i4RealDilog (1 / x) = π ^ 2 / 3 - log x ^ 2 / 2 := by
  let u := 1 / x
  let v := 1 - u
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hu : u ∈ Ioo 0 1 := ⟨div_pos zero_lt_one hx0, (div_lt_one hx0).2 hx⟩
  have hv : v ∈ Ioo 0 1 := ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩
  have hvc : 1 - v = u := sub_sub_cancel 1 u
  have hq : 1 - x = -(v / (1 - v)) := by
    rw [hvc]
    dsimp [v, u]
    field_simp
    ring
  have hl : log u = -log x := by simp [u, one_div, log_inv]
  have hxe : 1 - x = -(x * v) := by
    dsimp [v, u]
    field_simp
    ring
  have hlx : log (1 - x) = log x + log v := by
    rw [hxe, log_neg_eq_log, log_mul hx0.ne' hv.1.ne']
  have hreflect := Li₂_add_Li₂_one_sub hv.1.le hv.2.le
  rw [hvc] at hreflect
  have hland := QED.TwoLoop.UnitXXi.dilogI_neg_div_one_sub hv
  rw [← hq, hvc, hl] at hland
  change i4RealDilog x + i4RealDilog u = _
  rw [i4RealDilog, ite_eq_right (not_lt.mpr hx.le), i4RealDilog, ite_eq_left hu.2,
    dilogI_eq_Li₂ ⟨by linarith [hu.1], hu.2⟩, hlx, hland]
  rw [hl] at hreflect
  linear_combination hreflect

theorem i4_outer_dilog_inv_neg {x : ℝ} (hx : 0 < x) :
    i4RealDilog (-x) + i4RealDilog (-(1 / x)) = -π ^ 2 / 6 - log x ^ 2 / 2 := by
  have h₁ : -x < 1 := by linarith
  have h₂ : -(1 / x) < 1 := by have := div_pos (by norm_num : (0 : ℝ) < 1) hx; linarith
  rw [i4RealDilog, ite_eq_left h₁, i4RealDilog, ite_eq_left h₂]
  exact i3E_dilogI_inv hx

theorem i4_outer_trilog_inv_neg {x : ℝ} (hx : 0 < x) :
    i4Trilog (-x) - i4Trilog (-(1 / x)) = -π ^ 2 * log x / 6 - log x ^ 3 / 6 := by
  let F : ℝ → ℝ := fun t =>
    i4Trilog (-t) - i4Trilog (-(1 / t)) + π ^ 2 * log t / 6 + log t ^ 3 / 6
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt F 0 t := by
    have ht0 : 0 < t := ht
    have h₁ : -t < 1 := by linarith
    have hpos : 0 < 1 / t := div_pos zero_lt_one ht0
    have h₂ : -(1 / t) < 1 := by linarith
    have ha := (i4_hasDerivAt_trilog_of_ne h₁ (neg_ne_zero.mpr ht0.ne')).comp t
      (hasDerivAt_id' t).neg
    have hb' := ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht0.ne').neg
    have hb := (i4_hasDerivAt_trilog_of_ne h₂ (neg_ne_zero.mpr hpos.ne')).comp t hb'
    have hL := hasDerivAt_log ht0.ne'
    refine ((((ha.sub hb).add ((hL.const_mul (π ^ 2)).div_const 6)).add
      ((hL.pow 3).div_const 6)).congr_deriv ?_)
    simp only [mul_one, Nat.cast_ofNat, Nat.reduceSub]
    have hi := i3E_dilogI_inv ht0
    field_simp [ht0.ne']
    linear_combination 6 * hi
  have he := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) (show x ∈ Ioi 0 from hx)
    (show (1 : ℝ) ∈ Ioi 0 by norm_num)
  have hF : F 1 = 0 := by simp [F]
  rw [hF] at he
  dsimp only [F] at he
  linarith

end QED.ThreeLoopE

end
