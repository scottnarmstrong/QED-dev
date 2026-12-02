/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.ParamHPLLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Set (e), master I₄: elementary logarithmic moments on the unit interval

The photon integral uses the first and second moments of `log x` and of
`log (1 - r + r * x)`. These follow from the same two primitives.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

/-- A primitive of `log x` on the positive half-line. -/
noncomputable def i4P2LogPrim (x : ℝ) : ℝ := x * (log x - 1)

/-- A primitive of `(log x)^2` on the positive half-line. -/
noncomputable def i4P2LogSqPrim (x : ℝ) : ℝ := x * (log x ^ 2 - 2 * log x + 2)

theorem hasDerivAt_i4P2LogPrim {x : ℝ} (hx : 0 < x) :
    HasDerivAt i4P2LogPrim (log x) x := by
  have h := (hasDerivAt_id' x).mul ((hasDerivAt_log hx.ne').sub_const 1)
  refine h.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_i4P2LogSqPrim {x : ℝ} (hx : 0 < x) :
    HasDerivAt i4P2LogSqPrim (log x ^ 2) x := by
  have hlog := hasDerivAt_log hx.ne'
  have h := (hasDerivAt_id' x).mul (((hlog.pow 2).sub (hlog.const_mul 2)).add_const 2)
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.pow_apply]
  field_simp
  ring

theorem tendsto_i4P2LogPrim_zero :
    Tendsto i4P2LogPrim (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hv : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := h.sub hv
  rw [sub_zero] at ht
  exact ht.congr (fun x => by unfold i4P2LogPrim; ring)

theorem tendsto_i4P2LogSqPrim_zero :
    Tendsto i4P2LogSqPrim (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_mul_of_abs_le_logs (f := fun x => log x ^ 2)
    (C := 0) (D := 1) (by norm_num) (by norm_num) 2 (fun x _ => by
      simp only [abs_pow, zero_add, one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 2)
  have h' := (Real.continuous_mul_log.tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h'' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : Tendsto (fun x : ℝ => x * log x ^ 2 - 2 * (x * log x) + 2 * x)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, mul_zero, sub_zero, add_zero] using
      h.sub (h'.const_mul 2) |>.add (h''.const_mul 2)
  exact hv.congr (fun x => by unfold i4P2LogSqPrim; ring)

private theorem integral_log_primitive {f F : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hd : ∀ x, 0 < x → HasDerivAt F (f x) x)
    (hf : IntegrableOn f (Ioo 0 1))
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0))) :
    ∫ x in Ioo a b, f x = F b - F a := by
  refine setIntegral_Ioo_deriv hab (fun x hx => hd x (ha.trans_lt hx.1))
    (hf.mono_set (Ioo_subset_Ioo ha hb)) ?_
    ((hd b (ha.trans_lt hab)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rcases ha.eq_or_lt with rfl | ha
  · exact h0
  · exact (hd a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem i4P2_integral_log_subinterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, log x = i4P2LogPrim b - i4P2LogPrim a := by
  have hi : IntegrableOn log (Ioo 0 1) := by
    change Integrable log (volume.restrict (Ioo 0 1))
    rw [← integrable_norm_iff measurable_log.aestronglyMeasurable]
    simpa only [pow_one, Real.norm_eq_abs, IntegrableOn] using integrableOn_abs_log_pow_Ioo 1
  exact integral_log_primitive ha hab hb (fun _ => hasDerivAt_i4P2LogPrim) hi
    (by simpa [i4P2LogPrim] using tendsto_i4P2LogPrim_zero)

theorem i4P2_integral_log_sq_subinterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, log x ^ 2 = i4P2LogSqPrim b - i4P2LogSqPrim a := by
  have hi : IntegrableOn (fun x => log x ^ 2) (Ioo 0 1) := by
    simpa only [sq_abs] using integrableOn_abs_log_pow_Ioo 2
  exact integral_log_primitive ha hab hb (fun _ => hasDerivAt_i4P2LogSqPrim) hi
    (by simpa [i4P2LogSqPrim] using tendsto_i4P2LogSqPrim_zero)

theorem i4P2_integral_log_unit : ∫ x in Ioo (0 : ℝ) 1, log x = -1 := by
  simpa [i4P2LogPrim] using i4P2_integral_log_subinterval le_rfl zero_lt_one le_rfl

theorem i4P2_integral_log_sq_unit : ∫ x in Ioo (0 : ℝ) 1, log x ^ 2 = 2 := by
  simpa [i4P2LogSqPrim] using i4P2_integral_log_sq_subinterval le_rfl zero_lt_one le_rfl

private theorem integral_reflect (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    ∫ x in Ioo a b, f (1 - x) = ∫ x in Ioo (1 - b) (1 - a), f x := by
  have hba : 1 - b ≤ 1 - a := sub_le_sub_left hab.le 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_of_le hba,
    integral_Ioc_eq_integral_Ioo]

theorem i4P2_integral_log_reflect {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, log (1 - x) = i4P2LogPrim (1 - a) - i4P2LogPrim (1 - b) := by
  rw [integral_reflect log hab]
  exact i4P2_integral_log_subinterval (sub_nonneg.mpr hb) (sub_lt_sub_left hab 1)
    (sub_le_self 1 ha)

theorem i4P2_integral_log_sq_reflect {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, log (1 - x) ^ 2 = i4P2LogSqPrim (1 - a) - i4P2LogSqPrim (1 - b) := by
  rw [integral_reflect (fun x => log x ^ 2) hab]
  exact i4P2_integral_log_sq_subinterval (sub_nonneg.mpr hb) (sub_lt_sub_left hab 1)
    (sub_le_self 1 ha)

private theorem integral_affine_primitive {f F : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hF : ∀ x, 0 < x → HasDerivAt F (f x) x)
    (hf : ContinuousOn f (Ioi 0)) :
    ∫ x in Ioo (0 : ℝ) 1, f (1 - r + r * x) = (F 1 - F (1 - r)) / r := by
  let g (x : ℝ) := 1 - r + r * x
  have hg (x : ℝ) : HasDerivAt g r x := by
    simpa [g] using ((hasDerivAt_id' x).const_mul r).const_add (1 - r)
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < g x :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hr1) (mul_nonneg hr.le hx)
  have hc : ContinuousOn (fun x => f (g x)) (Icc 0 1) :=
    hf.comp (fun x hx => (hg x).continuousAt.continuousWithinAt) (fun x hx => hp x hx.1)
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => F (g x) / r) (f (g x)) x := by
    intro x hx
    exact (((hF _ (hp x hx.1)).comp x (hg x)).div_const r).congr_deriv
      (mul_div_cancel_right₀ _ hr.ne')
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx))
      (ContinuousOn.intervalIntegrable (by simpa [uIcc_of_le zero_le_one] using hc))]
  simp only [g, mul_one, mul_zero, add_zero, sub_add_cancel, sub_div]

theorem i4P2_integral_log_affine {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∫ x in Ioo (0 : ℝ) 1, log (1 - r + r * x) = -1 - (1 - r) / r * log (1 - r) := by
  rw [integral_affine_primitive hr hr1 (fun _ => hasDerivAt_i4P2LogPrim)
    (continuousOn_log.mono fun x hx => Set.mem_compl_singleton_iff.mpr (show 0 < x from hx).ne')]
  unfold i4P2LogPrim
  rw [log_one]
  field_simp
  ring

theorem i4P2_integral_log_sq_affine {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∫ x in Ioo (0 : ℝ) 1, log (1 - r + r * x) ^ 2 =
      2 - (1 - r) / r * (log (1 - r) ^ 2 - 2 * log (1 - r)) := by
  rw [integral_affine_primitive hr hr1 (fun _ => hasDerivAt_i4P2LogSqPrim)
    ((continuousOn_log.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (show 0 < x from hx).ne').pow 2)]
  unfold i4P2LogSqPrim
  rw [log_one]
  field_simp
  ring

end QED.ThreeLoopE

end
