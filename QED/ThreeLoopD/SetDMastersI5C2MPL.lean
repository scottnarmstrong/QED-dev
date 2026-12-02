/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Poles
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterated integrals of the outer triangle poles

The remaining outer integral uses logarithmic kernels with moving poles.
We define their iterated integrals using the all-zero word convention of
`QED/Polylog/HPLBasic.lean` and compare them to real HPLs on the open unit interval.
-/

public section

open Set Filter Topology MeasureTheory
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- An iterated integral with the leftmost letter as the outermost integration. -/
@[expose] noncomputable def iterated (s : ℝ) : List I5C2Pole → ℝ → ℂ
  | [], _ => 1
  | a :: w, x =>
    if AllZero ((a :: w).map shadow) then
      (hpl ((a :: w).map shadow) x : ℂ)
    else ∫ v in (0 : ℝ)..x, kernel s a v * iterated s w v

@[simp] theorem iterated_nil (s x : ℝ) : iterated s [] x = 1 := rfl

theorem iterated_of_allZero {w : List I5C2Pole} (hw : AllZero (w.map shadow))
    (s x : ℝ) : iterated s w x = (hpl (w.map shadow) x : ℂ) := by
  cases w with
  | nil => simp
  | cons a w => simp only [iterated, hw, ↓reduceIte]

theorem iterated_cons_of_not_allZero {a : I5C2Pole} {w : List I5C2Pole}
    (hw : ¬AllZero ((a :: w).map shadow)) (s : ℝ) :
    iterated s (a :: w) = fun x => ∫ v in (0 : ℝ)..x, kernel s a v * iterated s w v := by
  funext x
  simp only [iterated, hw, ↓reduceIte]

private theorem shadow_kernel_nonneg (a : QED.Polylog.HPL.Letter) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : 0 ≤ a.kernel x := by
  have hx0 := hx.1.le
  have hx1 := hx.2.le
  cases a <;> simp only [Letter.kernel_zero, Letter.kernel_one, Letter.kernel_negOne] <;> positivity

private theorem abs_hpl_signed (w : List QED.Polylog.HPL.Letter) :
    ∃ c : ℝ, |c| = 1 ∧ ∀ x ∈ Ioo (0 : ℝ) 1, |hpl w x| = c * hpl w x := by
  induction w with
  | nil => exact ⟨1, abs_one, fun x _ => by simp⟩
  | cons a w ih =>
    by_cases hw : AllZero (a :: w)
    · refine ⟨(-1) ^ (a :: w).length, by simp [abs_pow], fun x hx => ?_⟩
      rw [hpl_of_allZero hw, abs_div, abs_pow, Nat.abs_cast,
        abs_of_nonpos (Real.log_nonpos hx.1.le hx.2.le), ← neg_one_mul (Real.log x), mul_pow,
        mul_div_assoc]
    · obtain ⟨c, hc, hsign⟩ := ih
      refine ⟨c, hc, fun x hx => ?_⟩
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, c * (a.kernel t * hpl w t) := by
        apply intervalIntegral.integral_nonneg_of_ae_restrict hx.1.le
        rw [← restrict_Ioo_eq_restrict_Icc]
        apply (ae_restrict_iff' measurableSet_Ioo).2
        exact ae_of_all _ fun t ht => by
          change 0 ≤ c * (a.kernel t * hpl w t)
          have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
          rw [mul_left_comm, ← hsign t ht']
          exact mul_nonneg (shadow_kernel_nonneg a ht') (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul, ← congrFun (hpl_cons_of_not_allZero hw) x] at hnonneg
      exact (by rw [abs_mul, hc, one_mul] : |c * hpl (a :: w) x| = |hpl (a :: w) x|).symm.trans
        (abs_of_nonneg hnonneg)

/-- Integrating the absolute HPL integrand preserves its absolute value. -/
theorem intervalIntegral_shadow_abs {a : QED.Polylog.HPL.Letter}
    {w : List QED.Polylog.HPL.Letter} (hw : ¬AllZero (a :: w))
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (∫ t in (0 : ℝ)..x, a.kernel t * |hpl w t|) = |hpl (a :: w) x| := by
  obtain ⟨c, hc, hsign⟩ := abs_hpl_signed w
  have he : (∫ t in (0 : ℝ)..x, a.kernel t * |hpl w t|) =
      ∫ t in (0 : ℝ)..x, c * (a.kernel t * hpl w t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hx.1.le
    intro t ht
    change a.kernel t * |hpl w t| = c * (a.kernel t * hpl w t)
    rw [hsign t ⟨ht.1, ht.2.trans hx.2⟩, mul_left_comm]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, a.kernel t * |hpl w t| := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hx.1.le
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht =>
      mul_nonneg (shadow_kernel_nonneg a ⟨ht.1, ht.2.trans hx.2⟩) (abs_nonneg _))
  rw [he, intervalIntegral.integral_const_mul,
    ← congrFun (hpl_cons_of_not_allZero hw) x] at hnonneg ⊢
  rw [← abs_of_nonneg hnonneg, abs_mul, hc, one_mul]

private theorem iterated_integrand_bound {s : ℝ} (hs : s ∈ Ioo 0 1)
    {w : List I5C2Pole}
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖iterated s w t‖ ≤ normFactor s ^ w.length * |hpl (w.map shadow) t|)
    (a : I5C2Pole) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ‖kernel s a t * iterated s w t‖ ≤
      normFactor s ^ (a :: w).length * (a.shadow.kernel t * |hpl (w.map shadow) t|) := by
  rw [norm_mul]
  have hF : 0 ≤ normFactor s := (by norm_num : (0 : ℝ) ≤ 2).trans (normFactor_ge_two hs)
  have hk : 0 ≤ a.shadow.kernel t := shadow_kernel_nonneg _ ht
  calc _ ≤ (normFactor s * a.shadow.kernel t) *
      (normFactor s ^ w.length * |hpl (w.map shadow) t|) :=
      mul_le_mul (norm_kernel_le hs ht a) (hbound t ht) (norm_nonneg _) (mul_nonneg hF hk)
    _ = _ := by rw [List.length_cons, pow_succ]; ring

/-- The majorant for the integrand of a nonzero word on `[0,x]`. -/
theorem intervalIntegrable_shadow_abs {x : ℝ} (hx : x ∈ Ioo 0 1)
    {a : I5C2Pole} {w : List I5C2Pole} (haw : ¬AllZero ((a :: w).map shadow)) (c : ℝ) :
    IntervalIntegrable (fun t => c * (a.shadow.kernel t * |hpl (w.map shadow) t|)) volume 0 x := by
  have h := (intervalIntegrable_kernel_mul_hpl haw hx.1.le hx.2).norm.const_mul c
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
  apply h.1.congr
  apply (ae_restrict_iff' measurableSet_Ioc).2
  exact ae_of_all _ fun t ht => by
    change c * ‖a.shadow.kernel t * hpl (w.map shadow) t‖ = _
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (shadow_kernel_nonneg _ ⟨ht.1, ht.2.trans_lt hx.2⟩)]

private theorem intervalIntegrable_iterated_of_bound {s x : ℝ} (hs : s ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) {a : I5C2Pole} {w : List I5C2Pole}
    (haw : ¬AllZero ((a :: w).map shadow)) (hc : ContinuousOn (iterated s w) (Ioo 0 1))
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖iterated s w t‖ ≤ normFactor s ^ w.length * |hpl (w.map shadow) t|) :
    IntervalIntegrable (fun t => kernel s a t * iterated s w t) volume 0 x := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).2
  refine (intervalIntegrable_shadow_abs hx haw (normFactor s ^ (a :: w).length)).1.mono' ?_ ?_
  · exact (((continuousOn_kernel hs a).mul hc).mono
      (fun _ ht => ⟨ht.1, ht.2.trans_lt hx.2⟩)).aestronglyMeasurable measurableSet_Ioc
  · exact (ae_restrict_iff' measurableSet_Ioc).2 <| ae_of_all _ fun t ht =>
      iterated_integrand_bound hs hb a ⟨ht.1, ht.2.trans_lt hx.2⟩

private theorem iterated_continuousOn_and_bound {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) :
    ContinuousOn (iterated s w) (Ioo 0 1) ∧ ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖iterated s w x‖ ≤ normFactor s ^ w.length * |hpl (w.map shadow) x| := by
  have hF : 1 ≤ normFactor s := (by norm_num : (1 : ℝ) ≤ 2).trans (normFactor_ge_two hs)
  induction w with
  | nil => exact ⟨continuousOn_const, fun x _ => by simp⟩
  | cons a w ih =>
    by_cases haw : AllZero ((a :: w).map shadow)
    · refine ⟨?_, fun x _ => ?_⟩
      · rw [show iterated s (a :: w) = _ from funext (iterated_of_allZero haw s)]
        exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_hpl _)
      · rw [iterated_of_allZero haw, Complex.norm_real, Real.norm_eq_abs]
        exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hF)
    · rw [iterated_cons_of_not_allZero haw]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hc := (continuousOn_kernel hs a).mul ih.1
        exact (intervalIntegral.integral_hasDerivAt_right
          (intervalIntegrable_iterated_of_bound hs hx haw ih.1 ih.2)
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
          (hc.continuousAt (isOpen_Ioo.mem_nhds hx))).continuousAt.continuousWithinAt
      · have hb := intervalIntegral.norm_integral_le_of_norm_le hx.1.le
          (ae_of_all _ fun t ht => iterated_integrand_bound hs ih.2 a ⟨ht.1, ht.2.trans_lt hx.2⟩)
          (intervalIntegrable_shadow_abs hx haw (normFactor s ^ (a :: w).length))
        rw [intervalIntegral.integral_const_mul, intervalIntegral_shadow_abs haw hx] at hb
        exact hb

theorem continuousOn_iterated {s : ℝ} (hs : s ∈ Ioo 0 1) (w : List I5C2Pole) :
    ContinuousOn (iterated s w) (Ioo 0 1) :=
  (iterated_continuousOn_and_bound hs w).1

theorem norm_iterated_le {s x : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (w : List I5C2Pole) :
    ‖iterated s w x‖ ≤ normFactor s ^ w.length * |hpl (w.map shadow) x| :=
  (iterated_continuousOn_and_bound hs w).2 x hx

theorem intervalIntegrable_iterated_cons {s x : ℝ} (hs : s ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) {a : I5C2Pole} {w : List I5C2Pole}
    (haw : ¬AllZero ((a :: w).map shadow)) :
    IntervalIntegrable (fun t => kernel s a t * iterated s w t) volume 0 x :=
  intervalIntegrable_iterated_of_bound hs hx haw (continuousOn_iterated hs w)
    (fun _ ht => norm_iterated_le hs ht w)

theorem hasDerivAt_iterated_cons {s x : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (a : I5C2Pole) (w : List I5C2Pole) :
    HasDerivAt (iterated s (a :: w)) (kernel s a x * iterated s w x) x := by
  by_cases haw : AllZero ((a :: w).map shadow)
  · obtain ⟨ha, hw⟩ := allZero_cons.1 haw
    have hzero := (shadow_eq_zero_iff a).1 ha
    subst a
    rw [show iterated s (.zero :: w) = _ from funext (iterated_of_allZero haw s),
      iterated_of_allZero hw]
    rw [kernel, position, sub_zero, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact (hasDerivAt_hpl_cons Letter.zero (w.map shadow) hx).ofReal_comp
  · rw [iterated_cons_of_not_allZero haw]
    have hc := (continuousOn_kernel hs a).mul (continuousOn_iterated hs w)
    exact intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_iterated_cons hs hx haw)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc x hx)
      (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem tendsto_iterated_zero {s : ℝ} (hs : s ∈ Ioo 0 1) {w : List I5C2Pole}
    (hw : ¬AllZero (w.map shadow)) : Tendsto (iterated s w) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x => normFactor s ^ w.length * |hpl (w.map shadow) x|) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx using norm_iterated_le hs hx w
  · simpa using (tendsto_hpl_zero hw).abs.const_mul (normFactor s ^ w.length)

end QED.ThreeLoopD.I5C2Pole
