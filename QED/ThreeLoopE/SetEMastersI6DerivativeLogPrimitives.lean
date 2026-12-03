/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.UnitXCloseDilog
import QED.ThreeLoopD.SetDMastersI3FValXClean
import QED.Polylog.DilogPM
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic primitives for the affine-chart fiber

The linear factor can have a zero at the lower endpoint. The primitives
and their limits include that case. The real dilogarithm extension is used
for arguments below minus one.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog QED.TwoLoop.UnitXClose
  QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- Primitive of the logarithm on the positive half-line. -/
@[expose] noncomputable def i6LinearLogPrim (x : ℝ) : ℝ := x * (log x - 1)

/-- Primitive of the square of the logarithm on the positive half-line. -/
@[expose] noncomputable def i6LinearLogSqPrim (x : ℝ) : ℝ := x * (log x ^ 2 - 2 * log x + 2)

/-- Primitive for the product of two logarithms whose linear arguments differ by d. -/
@[expose] noncomputable def i6LinearLogPairPrim (d x : ℝ) : ℝ :=
  x * log x * log (x + d) - i6LinearLogPrim (x + d) - i6LinearLogPrim x +
    d * (log x * log (1 + x / d) + dilogI (-x / d))

/-- Primitive for one logarithm divided by a shifted linear argument. -/
@[expose] noncomputable def i6LinearLogDivPrim (a b x : ℝ) : ℝ :=
  log (x + b) ^ 2 / 2 + dilogI ((b - a) / (x + b))

/-- The derivative of the elementary logarithm primitive. -/
theorem i6_linearLogPrim_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt i6LinearLogPrim (log x) x := by
  refine ((hasDerivAt_id' x).fun_mul ((hasDerivAt_log hx.ne').sub_const 1)).congr_deriv ?_
  field_simp
  ring

private theorem i6_linearLogPrim_continuous : Continuous i6LinearLogPrim := by
  have he : i6LinearLogPrim = fun x => x * log x - x := by funext x; unfold i6LinearLogPrim; ring
  exact he ▸ continuous_mul_log.sub continuous_id

private theorem i6_linearLogSqPrim_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt i6LinearLogSqPrim (log x ^ 2) x := by
  have hl := hasDerivAt_log hx.ne'
  have hp : HasDerivAt (fun t => log t ^ 2) (x⁻¹ * log x + log x * x⁻¹) x :=
    (hl.fun_mul hl).congr_of_eventuallyEq (Eventually.of_forall fun t => pow_two (log t))
  refine ((hasDerivAt_id' x).fun_mul
    (((hp.fun_sub (hl.const_mul 2)).add_const 2))).congr_deriv ?_
  field_simp
  ring

private theorem i6_linearLogSqPrim_continuousOn : ContinuousOn i6LinearLogSqPrim (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousWithinAt.tendsto
    have hh := (tendsto_mul_log_sq_zero.sub (tendsto_mul_log_zero.const_mul 2)).add
      (hId.const_mul 2)
    have hc : i6LinearLogSqPrim 0 = 0 := by simp [i6LinearLogSqPrim]
    rw [hc]
    apply (show Tendsto (fun t : ℝ => t * log t ^ 2 - 2 * (t * log t) + 2 * t)
      (𝓝[>] 0) (𝓝 0) by simpa only [zero_mul, mul_zero, sub_zero, add_zero] using hh).congr
    intro t
    unfold i6LinearLogSqPrim
    ring
  · exact (i6_linearLogSqPrim_hasDerivAt h).continuousAt.continuousWithinAt

private theorem i6_linearLogSq_integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => log x ^ 2) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  apply intervalIntegral.integrableOn_deriv_of_nonneg
    (g := i6LinearLogSqPrim) (i6_linearLogSqPrim_continuousOn.mono (fun _ hx => ha.trans hx.1))
  · exact fun x hx => i6_linearLogSqPrim_hasDerivAt (ha.trans_lt hx.1)
  · exact fun x _ => sq_nonneg (log x)

/-- A shifted logarithm is integrable on a bounded positive interval. -/
theorem i6_linearLog_integrable (a h : ℝ) :
    IntervalIntegrable (fun x => log (x + a)) volume 0 h := by
  simpa only [sub_self, add_sub_cancel_right] using
    (intervalIntegral.intervalIntegrable_log' (a := a) (b := h + a)).comp_add_right a

/-- The elementary moment of a shifted logarithm, including zero shift. -/
theorem i6_integral_linearLog {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) :
    (∫ x in Ioo (0 : ℝ) h, log (x + a)) = i6LinearLogPrim (h + a) - i6LinearLogPrim a := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) h) :
      HasDerivAt (fun x => i6LinearLogPrim (x + a)) (log (x + a)) x := by
    simpa only [Function.comp_def, mul_one] using
      (i6_linearLogPrim_hasDerivAt (add_pos_of_pos_of_nonneg hx.1 ha)).comp
      x ((hasDerivAt_id' x).add_const a)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le
      (i6_linearLogPrim_continuous.comp (by fun_prop)).continuousOn hd
      (i6_linearLog_integrable a h)]
  simp only [Function.comp_apply, zero_add]

/-- The product of two shifted logarithms is integrable on the bounded fiber. -/
theorem i6_linearLogPair_integrable {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    IntervalIntegrable (fun x => log (x + a) * log (x + b)) volume 0 h := by
  have hi (c : ℝ) (hc : 0 ≤ c) :
      IntervalIntegrable (fun x => log (x + c) ^ 2) volume 0 h := by
    simpa only [sub_self, add_sub_cancel_right] using
      (i6_linearLogSq_integrable hc (by linarith : c ≤ h + c)).comp_add_right c
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
  refine (((hi a ha).add (hi b hb)).div_const 2).1.mono' (by fun_prop) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro x hx
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith only [sq_nonneg (log (x + a) - log (x + b)),
    sq_nonneg (log (x + a) + log (x + b))]

private theorem i6_linearLogPairPrim_hasDerivAt {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    HasDerivAt (i6LinearLogPairPrim d) (log x * log (x + d)) x := by
  have hxd : 0 < x + d := by positivity
  have hl := hasDerivAt_log hx.ne'
  have hl' : HasDerivAt (fun x => log (x + d)) (x + d)⁻¹ x := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_log hxd.ne').comp x ((hasDerivAt_id' x).add_const d)
  have he : 0 < 1 + x / d := by positivity
  have hin := ((hasDerivAt_id' x).div_const d).const_add 1
  have hlog := hin.log he.ne'
  have hneg : -x / d < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hx) hd
  have hh : HasDerivAt (fun x => dilogI (-x / d)) (-log (1 + x / d) / x) x := by
    refine ((hasDerivAt_dilogI_of_ne (hneg.trans one_pos) hneg.ne).comp x
      ((hasDerivAt_id' x).neg.div_const d)).congr_deriv ?_
    simp only [neg_div, sub_neg_eq_add]
    field_simp
  have hP := i6_linearLogPrim_hasDerivAt hx
  have hP' : HasDerivAt (fun x => i6LinearLogPrim (x + d)) (log (x + d)) x := by
    simpa only [Function.comp_def, mul_one] using (i6_linearLogPrim_hasDerivAt hxd).comp x
      ((hasDerivAt_id' x).add_const d)
  refine (((((hasDerivAt_id' x).fun_mul hl).fun_mul hl').fun_sub hP').fun_sub hP |>.fun_add
    (((hl.fun_mul hlog).fun_add hh).const_mul d)).congr_deriv ?_
  field_simp
  ring

private theorem i6_linearLogPairPrim_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (i6LinearLogPairPrim d) (𝓝[>] 0) (𝓝 (i6LinearLogPairPrim d 0)) := by
  have hC (f : ℝ → ℝ) {v : ℝ} (hf : ContinuousAt f 0) (hv : f 0 = v) :
      Tendsto f (𝓝[>] 0) (𝓝 v) := by rw [← hv]; exact hf.tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun x => log (x + d)) (𝓝[>] 0) (𝓝 (log d)) :=
    hC _ ((continuousAt_id.add continuousAt_const).log (by simpa using hd.ne')) (by simp)
  have h1 := tendsto_mul_log_zero.mul hl
  have hp0 := hC i6LinearLogPrim i6_linearLogPrim_continuous.continuousAt rfl
  have hp1 : Tendsto (fun x => i6LinearLogPrim (x + d)) (𝓝[>] 0) (𝓝 (i6LinearLogPrim d)) :=
    hC _ (i6_linearLogPrim_continuous.continuousAt.comp (by fun_prop)) (by simp)
  have hdg : Tendsto (fun x => dilogI (-x / d)) (𝓝[>] 0) (𝓝 0) :=
    hC _ ((hasDerivAt_dilogI (x := 0) zero_lt_one).continuousAt.comp_of_eq
      (by fun_prop) (by simp)) (by simp)
  have ht : Tendsto (fun x => log x * log (1 + x / d)) (𝓝[>] 0) (𝓝 0) := by
    have hk : Tendsto (fun x : ℝ => x / d) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hC _ (by fun_prop) (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx using div_pos hx hd
    have t1 := QED.Polylog.tendsto_log_mul_log_one_add_zero.comp hk
    have tl : Tendsto (fun x : ℝ => log (1 + x / d)) (𝓝[>] 0) (𝓝 0) :=
      hC _ (by
        apply ContinuousAt.log (by fun_prop)
        simp) (by simp)
    have t3 : Tendsto (fun x => log (x / d) * log (1 + x / d) + log d * log (1 + x / d))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using t1.add (tl.const_mul (log d))
    refine t3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [log_div hx.ne' hd.ne']
    ring
  have H := ((h1.sub hp1).sub hp0).add ((ht.add hdg).const_mul d)
  have he : i6LinearLogPairPrim d 0 = 0 - i6LinearLogPrim d - i6LinearLogPrim 0 := by
    simp [i6LinearLogPairPrim]
  rw [he]
  unfold i6LinearLogPairPrim
  simpa only [mul_zero, zero_mul, add_zero] using H

/-- For distinct shifts, use the product primitive based at the smaller shift. -/
theorem i6_integral_linearLogPair_of_lt {a b h : ℝ} (hb : 0 ≤ b) (hba : b < a) (hh : 0 < h) :
    (∫ x in Ioo (0 : ℝ) h, log (x + a) * log (x + b)) =
      i6LinearLogPairPrim (a - b) (h + b) - i6LinearLogPairPrim (a - b) b := by
  have hd := sub_pos.mpr hba
  let F (x : ℝ) := i6LinearLogPairPrim (a - b) (x + b)
  have hder (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) h) :
      HasDerivAt F (log (x + a) * log (x + b)) x := by
    have e : x + b + (a - b) = x + a := by ring
    simpa only [F, Function.comp_def, e, one_mul, mul_comm] using
      (i6_linearLogPairPrim_hasDerivAt hd (add_pos_of_pos_of_nonneg hx.1 hb)).comp
        x ((hasDerivAt_id' x).add_const b)
  have hl : Tendsto F (𝓝[>] 0) (𝓝 (i6LinearLogPairPrim (a - b) b)) := by
    rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa only [F, add_zero] using i6_linearLogPairPrim_zero hd
    · have hB : ContinuousAt (fun x : ℝ => x + b) 0 := by fun_prop
      have hC := (i6_linearLogPairPrim_hasDerivAt hd hb').continuousAt.comp_of_eq hB (zero_add b)
      simpa only [F, Function.comp_def, zero_add] using
        hC.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hr : Tendsto F (𝓝[<] h) (𝓝 (F h)) := by
    have hh' : 0 < h + b := add_pos_of_pos_of_nonneg hh hb
    have hB : ContinuousAt (fun x : ℝ => x + b) h := by fun_prop
    have hc : ContinuousAt F h :=
      (i6_linearLogPairPrim_hasDerivAt hd hh').continuousAt.comp' (x := h) hB
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hh hder
      (i6_linearLogPair_integrable (hb.trans hba.le) hb hh) hl hr]

/-- For equal shifts, use the logarithm-square primitive. -/
theorem i6_integral_linearLogPair_same {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) :
    (∫ x in Ioo (0 : ℝ) h, log (x + a) * log (x + a)) =
      i6LinearLogSqPrim (h + a) - i6LinearLogSqPrim a := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) h) :
      HasDerivAt (fun x => i6LinearLogSqPrim (x + a)) (log (x + a) * log (x + a)) x := by
    simpa only [Function.comp_def, pow_two, mul_one] using
      (i6_linearLogSqPrim_hasDerivAt (add_pos_of_pos_of_nonneg hx.1 ha)).comp
        x ((hasDerivAt_id' x).add_const a)
  have hc : ContinuousOn (fun x => i6LinearLogSqPrim (x + a)) (Icc 0 h) :=
    i6_linearLogSqPrim_continuousOn.comp (by fun_prop) (fun x hx => add_nonneg hx.1 ha)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hc hd
      (i6_linearLogPair_integrable ha ha hh), zero_add]

private theorem i6_linearLogDivPrim_hasDerivAt {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hx : 0 < x) :
    HasDerivAt (i6LinearLogDivPrim a b) (log (x + a) / (x + b)) x := by
  have hb' : 0 < x + b := by positivity
  have ha' : 0 < x + a := by positivity
  have hl : HasDerivAt (fun x => log (x + b)) (x + b)⁻¹ x := by
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_log hb'.ne').comp x ((hasDerivAt_id' x).add_const b)
  have hl2 : HasDerivAt (fun x => log (x + b) ^ 2) _ x :=
    (hl.fun_mul hl).congr_of_eventuallyEq (Eventually.of_forall fun t => pow_two (log (t + b)))
  rcases eq_or_ne b a with rfl | hab
  · have ee : i6LinearLogDivPrim b b = fun x => log (x + b) ^ 2 / 2 := by
      funext t
      simp only [i6LinearLogDivPrim, sub_self, zero_div, dilogI_zero, add_zero]
    rw [ee]
    refine (hl2.div_const 2).congr_deriv ?_
    ring
  have h1 : (b - a) / (x + b) < 1 := (div_lt_one hb').2 (by linarith)
  have h0 : (b - a) / (x + b) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) hb'.ne'
  have hg := (hasDerivAt_const x (b - a)).fun_div ((hasDerivAt_id' x).add_const b) hb'.ne'
  have hh := (hasDerivAt_dilogI_of_ne h1 h0).comp x hg
  have hup : 1 - (b - a) / (x + b) = (x + a) / (x + b) := by
    field_simp
    ring
  have hh' := hh.congr_of_eventuallyEq (f₁ := fun y => dilogI ((b - a) / (y + b)))
    (Eventually.of_forall fun _ => rfl)
  unfold i6LinearLogDivPrim
  refine ((hl2.div_const 2).fun_add hh').congr_deriv ?_
  rw [hup, log_div ha'.ne' hb'.ne']
  field_simp [sub_ne_zero.mpr hab]
  ring

private theorem i6_logPrims_dilogI_one : dilogI 1 = Li₂ 1 := by
  rw [Li₂_one, dilogI]
  have e : (∫ x in (0 : ℝ)..1, dilogKer x) = ∫ x in (0 : ℝ)..1, log (1 - x) / x := by
    refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
    rw [uIoo_of_le zero_le_one] at hx
    rw [dilogKer, ite_eq_right hx.1.ne']
  rw [e, intervalIntegrable_and_integral_log_one_sub_div.2]
  ring

/-- The shifted-logarithm moment against a positive reciprocal. -/
theorem i6_integral_linearLogDiv {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hh : 0 < h) :
    IntervalIntegrable (fun x => log (x + a) / (x + b)) volume 0 h ∧
      (∫ x in Ioo (0 : ℝ) h, log (x + a) / (x + b)) =
        i6LinearLogDivPrim a b h - i6LinearLogDivPrim a b 0 := by
  have hi : IntervalIntegrable (fun x => log (x + a) / (x + b)) volume 0 h := by
    simp_rw [div_eq_mul_inv]
    apply IntervalIntegrable.mul_continuousOn (i6_linearLog_integrable a h)
    rw [uIcc_of_le hh.le]
    refine (by fun_prop : ContinuousOn (fun x : ℝ => x + b) (Icc 0 h)).inv₀ ?_
    exact fun x hx => (add_pos_of_nonneg_of_pos hx.1 hb).ne'
  have hr : Tendsto (i6LinearLogDivPrim a b) (𝓝[<] h) (𝓝 (i6LinearLogDivPrim a b h)) :=
    (i6_linearLogDivPrim_hasDerivAt ha hb hh).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (i6LinearLogDivPrim a b) (𝓝[>] 0) (𝓝 (i6LinearLogDivPrim a b 0)) := by
    let f (x : ℝ) := (b - a) / (x + b)
    have hc : ContinuousAt f 0 := by unfold f; fun_prop (disch := simpa using hb.ne')
    have hlc : ContinuousAt (fun x => log (x + b) ^ 2 / 2) 0 :=
      (((continuousAt_id.add continuousAt_const).log (by simpa using hb.ne')).pow 2).div_const 2
    have H : Tendsto (fun x => dilogI (f x)) (𝓝[>] 0) (𝓝 (dilogI (f 0))) := by
      rcases eq_or_lt_of_le ha with he | hpos
      · have fe : f 0 = 1 := by unfold f; rw [← he, sub_zero, zero_add, div_self hb.ne']
        rw [fe, i6_logPrims_dilogI_one]
        apply i3X_tendsto_dilogI_one
        · rw [← fe]
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          dsimp only [f]
          rw [← he, sub_zero]
          exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
      · have hf : f 0 < 1 := by
          unfold f
          rw [zero_add, div_lt_one hb]
          linarith
        exact ((hasDerivAt_dilogI hf).continuousAt.comp' (x := 0) hc).tendsto.mono_left
          nhdsWithin_le_nhds
    unfold i6LinearLogDivPrim
    exact (hlc.tendsto.mono_left nhdsWithin_le_nhds).add H
  refine ⟨hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hh
    (fun x hx => i6_linearLogDivPrim_hasDerivAt ha hb hx.1) hi hl hr

end QED.ThreeLoopE
