/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLogPair
import QED.ThreeLoopE.SetEMastersI4P2MElementary
import QED.Polylog.DilogPM
import QED.Polylog.Reflection
import QED.TwoLoop.UnitXXiDilog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Endpoint values for the high-branch angular integrals

The affine logarithms have roots at zero, at the ends of the interval,
or at the reciprocal of its lower end. Reflection, duplication and
Landen's identity reduce each endpoint dilogarithm to arguments
in the defining series range.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog QED.TwoLoop.UnitXClose
open scoped Interval

namespace QED.ThreeLoopD

/-- Antiderivative of the squared affine logarithm. -/
@[expose] noncomputable def i2P2Ul_logAffineSq (a x : ℝ) : ℝ :=
  (x-a) * (log (x-a)^2 - 2*log (x-a) + 2)

private theorem hasDerivAt_i2P2Ul_logAffineSq {a x : ℝ} (h : x ≠ a) :
    HasDerivAt (i2P2Ul_logAffineSq a) (log (x-a)^2) x := by
  have hh := (hasDerivAt_id' x).sub_const a
  have hl := hh.log (sub_ne_zero.mpr h)
  refine (hh.mul (((hl.pow 2).sub (hl.const_mul 2)).add_const 2)).congr_deriv ?_
  have h0 := sub_ne_zero.mpr h
  simp only [one_mul, Nat.cast_ofNat, Pi.pow_apply, Pi.sub_apply]
  field_simp [h0]
  ring

private theorem continuous_i2P2Ul_logAffineSq : Continuous (i2P2Ul_logAffineSq 0) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hr : Tendsto (i2P2Ul_logAffineSq 0) (𝓝[>] 0) (𝓝 0) := by
      refine QED.ThreeLoopE.tendsto_i4P2LogSqPrim_zero.congr (fun x => ?_)
      simp only [i2P2Ul_logAffineSq, QED.ThreeLoopE.i4P2LogSqPrim, sub_zero]
    have hl : Tendsto (i2P2Ul_logAffineSq 0) (𝓝[<] 0) (𝓝 0) := by
      have hn : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · simpa only [neg_zero] using
            (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
        · have h : ∀ᶠ x in 𝓝[<] (0 : ℝ), x ∈ Iio (0 : ℝ) := self_mem_nhdsWithin
          exact h.mono (fun x (hx : x < 0) => neg_pos.mpr hx)
      have h := (hr.comp hn).neg
      rw [neg_zero] at h
      refine h.congr (fun x => ?_)
      simp only [Function.comp_apply, i2P2Ul_logAffineSq, sub_zero, log_neg_eq_log, neg_mul,
        neg_neg]
    rw [ContinuousAt, ← nhdsNE_sup_pure (0 : ℝ), ← nhdsLT_sup_nhdsGT, tendsto_sup, tendsto_sup]
    have h0 : i2P2Ul_logAffineSq 0 0 = 0 := by simp [i2P2Ul_logAffineSq]
    rw [h0]
    refine ⟨⟨hl, hr⟩, ?_⟩
    simpa only [h0] using tendsto_pure_nhds (i2P2Ul_logAffineSq 0) 0
  · exact (hasDerivAt_i2P2Ul_logAffineSq hx).continuousAt

/-- Evaluate a single affine logarithm on an interval. -/
theorem integral_i2P2Ul_log_affine (a l r : ℝ) :
    (∫ x in l..r, log (x-a)) = i2P2Ul_logAffine a r - i2P2Ul_logAffine a l := by
  rw [intervalIntegral.integral_comp_sub_right, integral_log]
  unfold i2P2Ul_logAffine
  ring

/-- Evaluate the square of a single affine logarithm on an interval. -/
theorem integral_i2P2Ul_log_affine_sq {a l r : ℝ} (hlr : l < r) (ha : a ∉ Ioo l r) :
    (∫ x in l..r, log (x-a)^2) = i2P2Ul_logAffineSq a r - i2P2Ul_logAffineSq a l := by
  have hc : Continuous (i2P2Ul_logAffineSq a) := by
    have hs : Continuous (fun x : ℝ => x-a) := by fun_prop
    convert continuous_i2P2Ul_logAffineSq.comp hs using 1
    funext x
    simp only [i2P2Ul_logAffineSq, Function.comp_apply, sub_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr.le hc.continuousOn
    (fun x hx => hasDerivAt_i2P2Ul_logAffineSq (fun h => ha (h ▸ hx)))
    (intervalIntegrable_i2P2Ul_log_sq a l r)

theorem i2P2Ul_dilog_at_zero : i2P2Ul_dilog 0 = 0 := by simp [i2P2Ul_dilog]
theorem i2P2Ul_dilog_at_one : i2P2Ul_dilog 1 = π^2/6 := by simp [i2P2Ul_dilog]

theorem i2P2Ul_dilog_one_sub {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_dilog (1-t) = π^2/6 - log t*log (1-t) - Li₂ t := by
  rw [i2P2Ul_dilog_le_eq (by linarith [ht.2]) (by linarith [ht.1])]
  linarith [Li₂_add_Li₂_one_sub ht.1.le ht.2.le]

theorem i2P2Ul_dilog_one_sub_sq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_dilog (1-t^2) = π^2/6 - 2*log t*(log (1-t)+log (1+t)) - 2*(Li₂ t+Li₂ (-t)) := by
  have ht2 : t^2 ∈ Ioo (0 : ℝ) 1 := ⟨by have := ht.1; positivity, by nlinarith [ht.1, ht.2]⟩
  have h := Li₂_add_Li₂_neg (x := t) (by simpa only [abs_of_pos ht.1] using ht.2.le)
  rw [i2P2Ul_dilog_one_sub ht2, log_pow,
    show 1 - t^2 = (1-t)*(1+t) by ring,
    log_mul (sub_pos.mpr ht.2).ne' (by linarith [ht.1])]
  linarith

theorem i2P2Ul_dilog_neg_one_sub_div {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_dilog (-(1-t)/t) =
      -(π^2/6 - log t*log (1-t) - Li₂ t) - log t^2/2 := by
  have ht' : 1-t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := QED.TwoLoop.UnitXXi.dilogI_neg_div_one_sub ht'
  rw [sub_sub_cancel] at h
  have hn : -(1-t)/t < 1 := by
    have he : -(1-t)/t < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos ht'.1) ht.1
    linarith
  rw [i2P2Ul_dilog, ite_eq_right hn.ne, neg_div, h,
    ← i2P2Ul_dilog_le_eq (by linarith [ht.2]) ht'.2.le, i2P2Ul_dilog_one_sub ht]

theorem i2P2Ul_dilog_inv_one_add {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    i2P2Ul_dilog (1/(1+t)) = π^2/6 + log t*log (1+t) - log (1+t)^2/2 + Li₂ (-t) := by
  have hp : 0 < 1+t := by linarith [ht.1]
  rw [i2P2Ul_dilog_le_eq (by linarith [one_div_pos.mpr hp])
      (by rw [div_le_one hp]; linarith [ht.1]), ← Li_two]
  exact Li_two_inv_one_add ht

end QED.ThreeLoopD
