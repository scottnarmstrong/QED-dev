/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeCompact
public import QED.ThreeLoopE.SetEMastersI6DerivativeAffineMoments
import QED.Polylog.ParamHPL

/-!
# Scale words for shifted logarithms

A logarithm splits into one term at the lower scale endpoint and a
difference of one-letter words. A reciprocal moment prefixes that
difference to the logarithm.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog.ParamHPL QED.Polylog.HPL

namespace QED.ThreeLoopE

open I6MovingLetter (zero one negShare negInvShare)
open I6PeriodExpr

/-- The four shifts in the scale logarithms. -/
@[expose] def i6ScaleShift (w : ℝ) : I6MovingLetter → ℝ
  | zero => 0
  | one => 1
  | negShare => w
  | negInvShare => 1 - w

/-- The word for a logarithm evaluated at the lower endpoint. -/
@[expose] def i6ScaleLog0 : I6MovingLetter → I6PeriodExpr
  | zero | one => []
  | negShare => [{shareWord := [zero]}, {coefficient := -1, shareWord := [negShare]}]
  | negInvShare => [{coefficient := -1, shareWord := [negShare]}]

/-- Word expression for the shifted logarithm. -/
@[expose] def i6ScaleLog (a : I6MovingLetter) : I6PeriodExpr :=
  i6ScaleLog0 a ++ (if a = one then [] else [{scaleWord := [a]}]) ++
    [{coefficient := -1, scaleWord := [one]}]

/-- Prefix the logarithmic differential of a positive shift. -/
@[expose] def i6ScalePrefix (a : I6MovingLetter) (P : I6PeriodExpr) : I6PeriodExpr :=
  (if a = one then [] else prefixScale a P) ++ scale (-1) (prefixScale one P)

private theorem i6_scaleLog_empty (s t : ℝ) : i6MovingHPL s [] t = 1 := rfl

private theorem i6_scaleLog_negShare_fixed {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    i6MovingHPL 1 [negShare] s = log (1 + s) := by
  simpa only [div_one] using i6_movingHPL_negShare_log ⟨one_pos,le_rfl⟩ hs

theorem i6_value_scaleLog0 {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) :
    value (i6ShareOfOdds s) s t (i6ScaleLog0 a) = log (i6ScaleShift (i6ShareOfOdds s) a) := by
  have hs0 := hs.1
  have hp : 0 < 1 + s := by positivity
  have he : 1 - i6ShareOfOdds s = (1 + s)⁻¹ := by
    unfold i6ShareOfOdds
    field_simp
    ring
  cases a <;> simp [value, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient,
    i6ScaleLog0, i6ScaleShift, i6_scaleLog_empty, i6_movingHPL_zero_log]
  · change log s + -(i6MovingHPL 1 [negShare] s) = _
    rw [i6_scaleLog_negShare_fixed hs, ← sub_eq_add_neg]
    exact (log_div hs0.ne' hp.ne').symm
  · change -i6MovingHPL 1 [negShare] s = _
    rw [i6_scaleLog_negShare_fixed hs, he, log_inv]

theorem i6_value_scaleLog {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a : I6MovingLetter) :
    value (i6ShareOfOdds s) s t (i6ScaleLog a) =
      log (i6ScaleOfUnit t + i6ScaleShift (i6ShareOfOdds s) a) := by
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hW := i6_shareOfOdds_mem hs
  have he : 0 < 1 - i6ShareOfOdds s := by linarith [hW.2]
  have hT := sub_pos.mpr ht.2
  have hs0 := hs.1
  have ht0 := ht.1
  have hp : 0 < 1 + s := by positivity
  have e0 : i6ScaleOfUnit t + 0 = t / (1 - t) := add_zero _
  have e1 : i6ScaleOfUnit t + 1 = (1 - t)⁻¹ := by
    unfold i6ScaleOfUnit
    field_simp
    ring
  have ew : i6ScaleOfUnit t + i6ShareOfOdds s =
      (i6ShareOfOdds s * (1 + t / s)) / (1 - t) := by
    unfold i6ScaleOfUnit i6ShareOfOdds
    field_simp
    ring
  have ee : i6ScaleOfUnit t + (1 - i6ShareOfOdds s) =
      ((1 - i6ShareOfOdds s) * (1 + t * s)) / (1 - t) := by
    unfold i6ScaleOfUnit i6ShareOfOdds
    field_simp
    ring
  unfold i6ScaleLog
  rw [value_append, value_append, i6_value_scaleLog0 hs]
  simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient, Rat.cast_neg, Rat.cast_one, pow_zero,
    List.prod_nil, i6_scaleLog_empty, mul_one, neg_one_mul, add_zero]
  change log (i6ScaleShift (i6ShareOfOdds s) a) +
    value (i6ShareOfOdds s) s t (if a = one then [] else [{scaleWord := [a]}]) +
    -(i6MovingHPL s [one] t) = _
  rw [i6_movingHPL_one_log hs' ht]
  cases a <;> simp only [i6ScaleShift]
  · rw [e0, log_div ht.1.ne' hT.ne']
    simp [value, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient, i6_movingHPL_zero_log,
      i6_scaleLog_empty, sub_eq_add_neg]
  · rw [e1, log_inv]
    simp [value]
  · have hh : 0 < 1 + t / s := by positivity
    rw [ew, log_div (mul_pos hW.1 hh).ne' hT.ne', log_mul hW.1.ne' hh.ne']
    simp [value, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient,
      i6_movingHPL_negShare_log hs' ht, i6_scaleLog_empty, sub_eq_add_neg]
  · have hh : 0 < 1 + t * s := by positivity
    rw [ee, log_div (mul_pos he hh).ne' hT.ne', log_mul he.ne' hh.ne']
    simp [value, I6PeriodTerm.value, I6PeriodTerm.scaleCoefficient,
      i6_movingHPL_negInvShare_log hs' ht, i6_scaleLog_empty, sub_eq_add_neg]

theorem i6_value_prefixScale_zero {r s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {a : I6MovingLetter} (ha : a.fixed ≠ Letter.zero) (P : I6PeriodExpr) :
    Tendsto (fun t => value r s t (prefixScale a P)) (𝓝[>] 0) (𝓝 0) := by
  induction P with
  | nil => simp [prefixScale, value]
  | cons p P ih =>
    have h := (i6_movingHPL_tendsto_argument_zero hs (a :: p.scaleWord)
      (by simp only [List.map_cons]; intro hh; exact ha (hh _ (List.mem_cons_self ..)))).const_mul
      (p.scaleCoefficient r s)
    simpa only [value, prefixScale, List.map_cons, List.sum_cons, I6PeriodTerm.value,
      I6PeriodTerm.prefixScale, I6PeriodTerm.scaleCoefficient, mul_zero, zero_add] using h.add ih

theorem i6_scaleShift_nonneg {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (a : I6MovingLetter) :
    0 ≤ i6ScaleShift w a := by
  cases a <;> simp [i6ScaleShift] <;> linarith [hw.1,hw.2]

theorem i6_scaleShift_pos {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) {a : I6MovingLetter}
    (ha : a ≠ zero) : 0 < i6ScaleShift w a := by
  have he : w < 1 := by linarith [hw.2]
  cases a <;> simp_all [i6ScaleShift]

theorem i6_scalePrefix_deriv {r s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    {a : I6MovingLetter} (ha : a ≠ zero) (P : I6PeriodExpr) :
    HasDerivAt (fun t => value r s t (i6ScalePrefix a P))
      (((1 - t) ^ 2)⁻¹ / (i6ScaleOfUnit t + i6ScaleShift (i6ShareOfOdds s) a) *
        value r s t P) t := by
  have hp := sub_pos.mpr ht.2
  have hs0 := hs.1
  have ht0 := ht.1
  have hS : 0 < 1 + s := by positivity
  have hw := i6_shareOfOdds_mem hs
  have hh := i6_scaleOfUnit_pos ht
  have hA := add_pos hh (i6_scaleShift_pos hw ha)
  have hN := add_pos ht0 hs0
  have hM := add_pos ht0 (inv_pos.mpr hs0)
  have hST : 0 < 1 + s * t := by positivity
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
  have h (b : I6MovingLetter) := hasDerivAt_prefixScale (r := r) ⟨hs.1,hs.2.le⟩ ht b P
  cases a with
  | zero => exact (ha rfl).elim
  | one =>
    simp only [i6ScalePrefix, ite_true, List.nil_append, value_scale, Rat.cast_neg, Rat.cast_one]
    refine ((h one).const_mul (-1)).congr_deriv ?_
    unfold I6MovingLetter.kernel I6MovingLetter.location i6ScaleShift i6ScaleOfUnit
    field_simp
    ring
  | negShare | negInvShare =>
    simp only [i6ScalePrefix, reduceCtorEq, ite_false, value_append, value_scale,
      Rat.cast_neg, Rat.cast_one]
    refine ((h _).fun_add ((h one).const_mul (-1))).congr_deriv ?_
    have hB := hA.ne'
    unfold i6ScaleShift i6ScaleOfUnit i6ShareOfOdds at hB
    unfold I6MovingLetter.kernel I6MovingLetter.location i6ScaleShift i6ScaleOfUnit
      i6ShareOfOdds
    rw [sub_neg_eq_add]
    field_simp [hST.ne']
    ring_nf
    all_goals field_simp [hST.ne']
    all_goals ring

theorem i6_scalePrefix_zero {r s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {a : I6MovingLetter} (ha : a ≠ zero) (P : I6PeriodExpr) :
    Tendsto (fun t => value r s t (i6ScalePrefix a P)) (𝓝[>] 0) (𝓝 0) := by
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have ha' : a.fixed ≠ Letter.zero := by cases a <;> simp_all [I6MovingLetter.fixed]
  have h := (i6_value_prefixScale_zero hs' (r := r) (a := one) (by decide) P).const_mul (-1)
  by_cases he : a = one
  · simpa [i6ScalePrefix, he, value_scale] using h
  · simpa [i6ScalePrefix, he, value_append, value_scale] using
      (i6_value_prefixScale_zero hs' ha' P).add h

/-- The reciprocal moment is the prefixed logarithmic word. -/
theorem i6_value_scaleLogDiv {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a : I6MovingLetter) {b : I6MovingLetter} (hb : b ≠ zero) :
    value (i6ShareOfOdds s) s t (i6ScalePrefix b (i6ScaleLog a)) =
      ∫ z in Ioo (0 : ℝ) (i6ScaleOfUnit t),
        log (z + i6ScaleShift (i6ShareOfOdds s) a) / (z + i6ScaleShift (i6ShareOfOdds s) b) := by
  let w := i6ShareOfOdds s
  let A := i6ScaleShift w a
  let B := i6ScaleShift w b
  let f (z : ℝ) := log (z + A) / (z + B)
  let F (z : ℝ) := ∫ x in (0 : ℝ)..z, f x
  have hw := i6_shareOfOdds_mem hs
  have hA : 0 ≤ A := i6_scaleShift_nonneg hw a
  have hB : 0 < B := i6_scaleShift_pos hw hb
  have hi {h : ℝ} (hh : 0 < h) : IntervalIntegrable f volume 0 h :=
    (i6_integral_linearLogDiv hA hB hh).1
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (f (i6ScaleOfUnit x)) (i6ScaleOfUnit x) := by
    have hh := i6_scaleOfUnit_pos hx
    have H (c : ℝ) : ContinuousAt (fun z : ℝ => z + c) (i6ScaleOfUnit x) :=
      continuousAt_id.add continuousAt_const
    have hc : ContinuousAt f (i6ScaleOfUnit x) :=
      ((H A).log (add_pos_of_pos_of_nonneg hh hA).ne').div (H B) (add_pos hh hB).ne'
    exact intervalIntegral.integral_hasDerivAt_right (hi hh)
      ((measurable_log.comp (measurable_id.add_const A)).div
        (measurable_id.add_const B)).stronglyMeasurable.stronglyMeasurableAtFilter hc
  have hF (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => F (i6ScaleOfUnit x))
        (((1 - x) ^ 2)⁻¹ / (i6ScaleOfUnit x + B) * log (i6ScaleOfUnit x + A)) x := by
    refine ((hd x hx).comp x (i6_scaleOfUnit_hasDerivAt hx)).congr_deriv ?_
    unfold f
    ring
  have hG (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => value w s x (i6ScalePrefix b (i6ScaleLog a)))
        (((1 - x) ^ 2)⁻¹ / (i6ScaleOfUnit x + B) * log (i6ScaleOfUnit x + A)) x := by
    have h := i6_scalePrefix_deriv (r := w) hs hx hb (i6ScaleLog a)
    rwa [i6_value_scaleLog hs hx] at h
  have hlim : Tendsto (fun x => F (i6ScaleOfUnit x)) (𝓝[>] 0) (𝓝 0) := by
    have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 (hi zero_lt_one)
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    rw [uIcc_of_le zero_le_one] at hc
    have H : Tendsto i6ScaleOfUnit (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      have hh : ContinuousAt i6ScaleOfUnit 0 := by
        unfold i6ScaleOfUnit
        exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa [i6ScaleOfUnit] using hh.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hm : ∀ᶠ x in 𝓝[>] (0 : ℝ), i6ScaleOfUnit x ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < (1 / 2))] with x hx
      have hp : 0 < 1 - x := by linarith [hx.2]
      exact ⟨(div_pos hx.1 hp).le, (div_le_one hp).2 (by linarith [hx.2])⟩
    have h := (hc 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨H, hm⟩)
    simpa [F, Function.comp_def] using h
  have ee := eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one hG hF
    (i6_scalePrefix_zero (r := w) hs hb _) hlim ht
  change value w s t (i6ScalePrefix b (i6ScaleLog a)) = _
  have ee' : value w s t (i6ScalePrefix b (i6ScaleLog a)) = F (i6ScaleOfUnit t) := ee
  rw [ee']
  unfold F f A B w
  rw [intervalIntegral.integral_of_le (i6_scaleOfUnit_pos ht).le, integral_Ioc_eq_integral_Ioo]

end QED.ThreeLoopE
