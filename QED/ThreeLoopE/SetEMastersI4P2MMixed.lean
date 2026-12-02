/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.LiCalculus
import QED.Polylog.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Set (e), master I₄: mixed logarithmic photon moment

A dilogarithm primitive evaluates the product of `log x` and the affine log.
The dilogarithm argument stays in `[0, r]`, with `0 < r < 1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real QED.Polylog

namespace QED.ThreeLoopE

private def g (r x : ℝ) : ℝ := 1 - r + r * x

private noncomputable def h (r x : ℝ) : ℝ := log (g r x) - log (1 - r)

private noncomputable def y (r x : ℝ) : ℝ := r * x / g r x

private theorem g_pos {r x : ℝ} (hr : 0 < r) (hr1 : r < 1) (hx : 0 ≤ x) :
    0 < g r x := add_pos_of_pos_of_nonneg (sub_pos.mpr hr1) (mul_nonneg hr.le hx)

private theorem hasDerivAt_g (r x : ℝ) : HasDerivAt (g r) r x := by
  unfold g
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul r).const_add (1 - r)

private theorem hasDerivAt_h {r x : ℝ} (hg : 0 < g r x) :
    HasDerivAt (h r) (r / g r x) x :=
  ((hasDerivAt_g r x).log hg.ne').sub_const (log (1 - r))

private theorem hasDerivAt_dilog_part {r x : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hx : 0 < x) :
    HasDerivAt (fun x => Li₂ (y r x) + h r x ^ 2 / 2) (h r x / x) x := by
  have hg := g_pos hr hr1 hx.le
  have hy0 : 0 < y r x := div_pos (mul_pos hr hx) hg
  have hy1 : y r x < 1 := (div_lt_one hg).2 (lt_add_of_pos_left _ (sub_pos.mpr hr1))
  have hd := ((hasDerivAt_id' x).const_mul r).div (hasDerivAt_g r x) hg.ne'
  have hd' : HasDerivAt (y r) (r * (1 - r) / g r x ^ 2) x := hd.congr_deriv (by
    congr 1
    unfold g
    ring)
  have e : 1 - y r x = (1 - r) / g r x := by
    unfold y
    rw [sub_div' hg.ne']
    congr 1
    unfold g
    ring
  have hLi := (hasDerivAt_Li₂ (by rwa [abs_of_pos hy0]) hy0.ne').comp x hd'
  refine (hLi.add (((hasDerivAt_h hg).pow 2).div_const 2)).congr_deriv ?_
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [e, log_div (sub_pos.mpr hr1).ne' hg.ne']
  have hneg : -(log (1 - r) - log (g r x)) = h r x := by unfold h; ring
  rw [hneg]
  unfold y
  field_simp
  unfold g
  ring

/-- A primitive of the mixed log on the open unit interval. -/
private noncomputable def i4P2MixedPrim (r x : ℝ) : ℝ :=
  x * (log x - 1) * log (g r x) - x * (log x - 2) +
    (1 - r) / r * ((log x - 1) * h r x - (Li₂ (y r x) + h r x ^ 2 / 2))

private theorem hasDerivAt_i4P2MixedPrim {r x : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hx : 0 < x) :
    HasDerivAt (i4P2MixedPrim r) (log x * log (1 - r + r * x)) x := by
  have hg := g_pos hr hr1 hx.le
  have hl := hasDerivAt_log hx.ne'
  have hid := hasDerivAt_id' x
  have ha := (hid.mul (hl.sub_const 1)).mul ((hasDerivAt_g r x).log hg.ne')
  have hb := hid.mul (hl.sub_const 2)
  have hc := ((hl.sub_const 1).mul (hasDerivAt_h hg)).sub (hasDerivAt_dilog_part hr hr1 hx)
  refine ((ha.sub hb).add (hc.const_mul ((1 - r) / r))).congr_deriv ?_
  change _ = log x * log (g r x)
  simp only [Pi.mul_apply]
  field_simp
  generalize h r x = H
  generalize log (g r x) = L
  unfold g
  ring

private theorem tendsto_h_mul_log {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun x => h r x * log x) (𝓝[>] 0) (𝓝 0) := by
  have hd := sub_pos.mpr hr1
  have ht := (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_mul] at ht
  refine squeeze_zero_norm' (a := fun x => r / (1 - r) * ‖x * log x‖) ?_
    (by simpa only [norm_zero, mul_zero] using ht.norm.const_mul (r / (1 - r)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx
  have hg := g_pos hr hr1 hx0.le
  have h0 : 0 ≤ h r x := sub_nonneg.mpr (log_le_log hd
    (le_add_of_nonneg_right (mul_nonneg hr.le hx0.le)))
  have h1 : h r x ≤ r / (1 - r) * x := by
    have e : h r x = log (g r x / (1 - r)) := (log_div hg.ne' hd.ne').symm
    rw [e]
    have hv := log_le_sub_one_of_pos (div_pos hg hd)
    have he : g r x / (1 - r) - 1 = r / (1 - r) * x := by
      unfold g
      field_simp
      ring
    rwa [he] at hv
  simp only [norm_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg hx0.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private theorem tendsto_i4P2MixedPrim_zero {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (i4P2MixedPrim r) (𝓝[>] 0) (𝓝 0) := by
  have hg := g_pos hr hr1 (x := 0) le_rfl
  have hL := ((hasDerivAt_g r 0).log hg.ne').continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hH := (hasDerivAt_h (r := r) (x := 0) hg).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [h, g, mul_zero, add_zero, sub_self] at hH
  have hY : ContinuousAt (y r) 0 := by
    unfold y
    exact (continuousAt_const.mul continuousAt_id).div (hasDerivAt_g r 0).continuousAt hg.ne'
  have hY0 : y r 0 = 0 := by simp [y]
  have hYt := hY.tendsto
  rw [hY0] at hYt
  have hLi' : Tendsto (fun x => Li₂ (y r x)) (𝓝 0) (𝓝 (Li₂ 0)) :=
    hasDerivAt_Li₂_zero.continuousAt.tendsto.comp hYt
  have hLi := hLi'.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hx (C : ℝ) : Tendsto (fun x => x * (log x - C)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hv := ht.sub (hi.mul_const C)
    rw [zero_mul, sub_zero] at hv
    exact hv.congr (fun x => by ring)
  have hm : Tendsto (fun x => (log x - 1) * h r x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_mul, one_mul, mul_comm (log _), sub_zero] using
      (tendsto_h_mul_log hr hr1).sub hH
  unfold i4P2MixedPrim
  simpa only [Li₂_zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_sub, zero_add, add_zero, mul_zero, zero_mul, neg_zero] using
    (((hx 1).mul hL).sub (hx 2)).add
      ((hm.sub (hLi.add ((hH.pow 2).div_const 2))).const_mul ((1 - r) / r))

/-- The mixed logarithmic integral in the photon parameter. -/
theorem i4P2_integral_mixed {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun x => log x * log (1 - r + r * x)) (Ioo 0 1) ∧
    ∫ x in Ioo (0 : ℝ) 1, log x * log (1 - r + r * x) =
      2 + (1 - r) / r * (log (1 - r) - Li₂ r - log (1 - r) ^ 2 / 2) := by
  have v := intervalIntegrable_and_integral_eq_of_nonneg' (F := i4P2MixedPrim r)
    (f := fun x => log x * log (1 - r + r * x)) zero_lt_one
    (fun _ hx => hasDerivAt_i4P2MixedPrim hr hr1 hx.1) (fun x hx => by
      refine mul_nonneg_of_nonpos_of_nonpos (log_nonpos hx.1.le hx.2.le) ?_
      exact log_nonpos (g_pos hr hr1 hx.1.le).le
        (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hx.2.le)]))
    (tendsto_i4P2MixedPrim_zero hr hr1)
    ((hasDerivAt_i4P2MixedPrim hr hr1 zero_lt_one).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at v
  refine ⟨v.1, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, v.2]
  have eg : g r 1 = 1 := by unfold g; ring
  unfold i4P2MixedPrim h y
  rw [eg]
  simp only [log_one, mul_one, div_one, zero_sub, sub_zero]
  ring

end QED.ThreeLoopE

end
