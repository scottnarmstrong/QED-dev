/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitXCloseDilog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (e), master I₄: a trilogarithmic primitive of a squared logarithm

The positive argument of the squared logarithm can lie on either side of the
pole. Reciprocal dilogarithm arguments let both formulas use real functions
on `(-∞,1)`, including arbitrarily negative arguments.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The derivative kernel of the real trilogarithm on `(-∞,1)`. -/
noncomputable def i4TrilogKernel (x : ℝ) : ℝ :=
  if x = 0 then 1 else dilogI x / x

/-- The real trilogarithm given by integrating the real dilogarithm. -/
noncomputable def i4Trilog (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, i4TrilogKernel t

theorem i4_continuousOn_trilog_kernel : ContinuousOn i4TrilogKernel (Iio 1) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    apply ContinuousAt.continuousWithinAt
    rw [continuousAt_iff_punctured_nhds]
    have hd := (hasDerivAt_dilogI (show (0 : ℝ) < 1 by norm_num)).tendsto_slope_zero
    have hh : Tendsto (fun t : ℝ => dilogI t / t) (𝓝[≠] 0) (𝓝 1) := by
      simpa [dilogKer, div_eq_mul_inv, mul_comm] using hd
    have hzero : i4TrilogKernel 0 = 1 := by simp [i4TrilogKernel]
    rw [hzero]
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [i4TrilogKernel, ht0]
  · have hd := (hasDerivAt_dilogI (mem_Iio.mp hx)).continuousAt.div continuousAt_id h
    apply ContinuousAt.continuousWithinAt
    refine hd.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with t ht
    exact (ite_eq_right ht).symm

theorem i4_hasDerivAt_trilog {x : ℝ} (hx : x < 1) :
    HasDerivAt i4Trilog (i4TrilogKernel x) x := by
  have hc : ContinuousAt i4TrilogKernel x :=
    i4_continuousOn_trilog_kernel.continuousAt (Iio_mem_nhds hx)
  have hi : IntervalIntegrable i4TrilogKernel volume 0 x := by
    refine ContinuousOn.intervalIntegrable (i4_continuousOn_trilog_kernel.mono ?_)
    intro t ht
    exact (mem_uIcc.mp ht).elim (fun h => h.2.trans_lt hx) (fun h => h.2.trans_lt zero_lt_one)
  exact intervalIntegral.integral_hasDerivAt_right hi
    (i4_continuousOn_trilog_kernel.stronglyMeasurableAtFilter isOpen_Iio x hx) hc

theorem i4_hasDerivAt_trilog_of_ne {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    HasDerivAt i4Trilog (dilogI x / x) x := by
  simpa only [i4TrilogKernel, ite_eq_right hx0] using i4_hasDerivAt_trilog hx

/-- A primitive of `log x ^ 2 / (x - a)` for positive `x ≠ a`. -/
noncomputable def i4LogSqPolePrim (a x : ℝ) : ℝ :=
  if a = 0 then log x ^ 3 / 3
  else if a < 0 ∨ x < a then
    log x ^ 2 * log (1 - x / a) + 2 * log x * dilogI (x / a) - 2 * i4Trilog (x / a)
  else
    log x ^ 3 / 3 + log x ^ 2 * log (1 - a / x) -
      2 * log x * dilogI (a / x) - 2 * i4Trilog (a / x)

private theorem i4_deriv_log_cube {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => log t ^ 3 / 3) (log x ^ 2 / x) x := by
  refine (((hasDerivAt_log hx.ne').pow 3).div_const 3).congr_deriv ?_
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

private theorem i4_hasDerivAt_log_sq_pole_small_ratio {a x : ℝ}
    (hx : 0 < x) (hax : x ≠ a) (ha : a ≠ 0) (h : a < 0 ∨ x < a) :
    HasDerivAt (i4LogSqPolePrim a) (log x ^ 2 / (x - a)) x := by
  have hu : x / a < 1 := by
    rcases h with ha' | h'
    · exact (div_neg_of_pos_of_neg hx ha').trans zero_lt_one
    · exact (div_lt_one (hx.trans h')).2 h'
  have hu0 : x / a ≠ 0 := div_ne_zero hx.ne' ha
  have hD := ((hasDerivAt_id' x).div_const a)
  have hdL := ((hD.const_sub 1).log (sub_pos.mpr hu).ne')
  have hdLi := (hasDerivAt_dilogI_of_ne hu hu0).comp x hD
  have hdT := (i4_hasDerivAt_trilog_of_ne hu hu0).comp x hD
  have hlog := hasDerivAt_log hx.ne'
  have hd := ((hlog.pow 2).mul hdL).add ((hlog.mul hdLi).const_mul 2) |>.sub
    (hdT.const_mul 2)
  have hd' := hd.congr_deriv (show _ = log x ^ 2 / (x - a) from by
    have hh : 1 - x / a ≠ 0 := (sub_pos.mpr hu).ne'
    have hXa : x - a ≠ 0 := sub_ne_zero.mpr hax
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one, Pi.pow_apply, Function.comp_apply]
    rw [show -(1 / a) / (1 - x / a) = 1 / (x - a) from by
      field_simp [hh, hXa]
      ring]
    field_simp [hXa]
    ring)
  refine hd'.congr_of_eventuallyEq ?_
  have hE : ∀ᶠ t in 𝓝 x, a < 0 ∨ t < a := by
    rcases h with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · filter_upwards [Iio_mem_nhds h] with t ht using Or.inr ht
  filter_upwards [hE] with t ht
  simp [i4LogSqPolePrim, ha, ht, Function.comp_def]
  ring

private theorem i4_hasDerivAt_log_sq_pole_large_ratio {a x : ℝ}
    (hx : 0 < x) (hax : x ≠ a) (ha : a ≠ 0) (h : ¬(a < 0 ∨ x < a)) :
    HasDerivAt (i4LogSqPolePrim a) (log x ^ 2 / (x - a)) x := by
  have hlt : a < x := lt_of_le_of_ne (le_of_not_gt fun h' => h (Or.inr h')) (Ne.symm hax)
  have hu : a / x < 1 := (div_lt_one hx).2 hlt
  have hu0 : a / x ≠ 0 := div_ne_zero ha hx.ne'
  have hD : HasDerivAt (fun t => a / t) (-a / x ^ 2) x := by
    simpa [div_eq_mul_inv, mul_comm, neg_mul] using
      (((hasDerivAt_id' x).inv hx.ne').const_mul a)
  have hdL := ((hD.const_sub 1).log (sub_pos.mpr hu).ne')
  have hdLi := (hasDerivAt_dilogI_of_ne hu hu0).comp x hD
  have hdT := (i4_hasDerivAt_trilog_of_ne hu hu0).comp x hD
  have hlog := hasDerivAt_log hx.ne'
  have hd := ((i4_deriv_log_cube hx).add ((hlog.pow 2).mul hdL)).sub
    ((hlog.mul hdLi).const_mul 2) |>.sub (hdT.const_mul 2)
  have hd' := hd.congr_deriv (show _ = log x ^ 2 / (x - a) from by
    have hh : 1 - a / x ≠ 0 := (sub_pos.mpr hu).ne'
    have hXa : x - a ≠ 0 := sub_ne_zero.mpr hax
    simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one, Pi.pow_apply, Function.comp_apply]
    have hR : -(-a / x ^ 2) / (1 - a / x) = 1 / (x - a) - 1 / x := by
      field_simp [hh, hXa]
      ring
    rw [hR]
    field_simp [hXa]
    ring)
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hlt] with t ht
  have hn : ¬(a < 0 ∨ t < a) := fun hs =>
    hs.elim (fun h' => h (Or.inl h')) (fun h' => ht.not_gt h')
  simp [i4LogSqPolePrim, ha, hn, Function.comp_def]
  ring

theorem i4_hasDerivAt_log_sq_pole_prim {a x : ℝ} (hx : 0 < x) (hax : x ≠ a) :
    HasDerivAt (i4LogSqPolePrim a) (log x ^ 2 / (x - a)) x := by
  by_cases ha : a = 0
  · subst a
    have h : i4LogSqPolePrim 0 = fun t => log t ^ 3 / 3 := by
      funext t
      simp [i4LogSqPolePrim]
    simpa only [h, sub_zero] using i4_deriv_log_cube hx
  by_cases h : a < 0 ∨ x < a
  · exact i4_hasDerivAt_log_sq_pole_small_ratio hx hax ha h
  · exact i4_hasDerivAt_log_sq_pole_large_ratio hx hax ha h

end QED.ThreeLoopE

end
