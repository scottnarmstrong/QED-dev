/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLBasic
import QED.Polylog.HPLCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moving letters in the logarithmic period

In the compact scale coordinate the iterated integrals have poles at
0, 1, −s and −1/s. The trailing-zero convention agrees with the fixed
harmonic polylogarithms. Fixed harmonic polylogarithms also give a
pointwise integrable majorant on compact parameter intervals.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Poles of the compact scale iterated integrals. -/
inductive I6MovingLetter
  | zero
  | one
  | negShare
  | negInvShare
  deriving DecidableEq, Repr

namespace I6MovingLetter

/-- Position of the pole for the parameter s. -/
@[expose] noncomputable def location (s : ℝ) : I6MovingLetter → ℝ
  | zero => 0
  | one => 1
  | negShare => -s
  | negInvShare => -s⁻¹

/-- The signed kernel, in the convention d t / (t − location). -/
@[expose] noncomputable def kernel (s : ℝ) (a : I6MovingLetter) (t : ℝ) : ℝ :=
  (t - a.location s)⁻¹

/-- The fixed comparison letter, also the collision letter at s = 1. -/
@[expose] def fixed : I6MovingLetter → Letter
  | zero => Letter.zero
  | one => Letter.one
  | _ => Letter.negOne

/-- The orientation of the fixed kernel relative to the signed convention. -/
@[expose] def orientation : I6MovingLetter → ℝ
  | one => -1
  | _ => 1

end I6MovingLetter

/-- The two-variable iterated integral with the signed kernels. -/
@[expose] noncomputable def i6MovingHPL (s : ℝ) : List I6MovingLetter → ℝ → ℝ
  | [], _ => 1
  | a :: w, x =>
    if AllZero ((a :: w).map I6MovingLetter.fixed) then
      log x ^ (w.length + 1) / ((w.length + 1).factorial : ℝ)
    else ∫ t in (0 : ℝ)..x, a.kernel s t * i6MovingHPL s w t

/-- The integral recursion for a word that contains a nonzero letter. -/
theorem i6_movingHPL_cons {s : ℝ} {a : I6MovingLetter} {w : List I6MovingLetter}
    (hw : ¬AllZero ((a :: w).map I6MovingLetter.fixed)) :
    i6MovingHPL s (a :: w) = fun x => ∫ t in (0 : ℝ)..x, a.kernel s t * i6MovingHPL s w t := by
  funext x
  rw [i6MovingHPL, ite_eq_right hw]

/-- At the collision parameter the word evaluates to an ordinary HPL with orientation signs. -/
theorem i6_movingHPL_at_one (w : List I6MovingLetter) (x : ℝ) :
    i6MovingHPL 1 w x = (w.map I6MovingLetter.orientation).prod * hpl (w.map I6MovingLetter.fixed) x
      := by
  induction w generalizing x with
  | nil => simp [i6MovingHPL]
  | cons a w ih =>
    by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
    · have hfixed : ∀ b ∈ a :: w, b = I6MovingLetter.zero := by
        intro b hb
        have h := hw b.fixed (List.mem_map_of_mem hb)
        cases b <;> simp_all [I6MovingLetter.fixed]
      have hp : ((a :: w).map I6MovingLetter.orientation).prod = 1 := by
        apply List.prod_eq_one
        intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        rw [hfixed c hc]
        rfl
      rw [hp, one_mul, hpl_of_allZero hw]
      simp only [i6MovingHPL, hw, ↓reduceIte, List.length_map, List.length_cons]
    · have he (t : ℝ) : a.kernel 1 t = a.orientation * a.fixed.kernel t := by
        cases a <;> simp [I6MovingLetter.kernel, I6MovingLetter.location,
          I6MovingLetter.fixed, I6MovingLetter.orientation]
        · rw [← neg_sub, inv_neg]
        · rw [add_comm]
        · rw [add_comm]
      rw [i6_movingHPL_cons hw]
      simp only [List.map_cons, List.prod_cons]
      rw [hpl_cons_of_not_allZero (show ¬AllZero (a.fixed :: w.map I6MovingLetter.fixed) from hw),
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [he, ih]
      ring

/-- Each moving kernel is dominated by its fixed comparison kernel. -/
theorem i6_kernel_majorant {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) :
    |a.kernel s t| ≤ s⁻¹ * a.fixed.kernel t := by
  have hs0 := hs.1
  have ht0 := ht.1
  have h1t := sub_pos.mpr ht.2
  have hinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).2 hs.2
  cases a with
  | zero =>
    simp only [I6MovingLetter.kernel, I6MovingLetter.location, I6MovingLetter.fixed, sub_zero,
      Letter.kernel_zero, abs_of_pos (inv_pos.mpr ht0)]
    exact le_mul_of_one_le_left (inv_nonneg.mpr ht0.le) hinv
  | one =>
    simp only [I6MovingLetter.kernel, I6MovingLetter.location, I6MovingLetter.fixed,
      Letter.kernel_one, abs_inv, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr h1t.le)
  | negShare =>
    simp only [I6MovingLetter.kernel, I6MovingLetter.location, I6MovingLetter.fixed,
      Letter.kernel_negOne, sub_neg_eq_add, abs_of_pos (by positivity : 0 < (t + s)⁻¹)]
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    have h := mul_nonneg ht0.le (sub_nonneg.mpr hs.2)
    nlinarith only [h]
  | negInvShare =>
    simp only [I6MovingLetter.kernel, I6MovingLetter.location, I6MovingLetter.fixed,
      Letter.kernel_negOne, sub_neg_eq_add, abs_of_pos (by positivity : 0 < (t + s⁻¹)⁻¹)]
    exact (inv_anti₀ (by positivity : 0 < 1 + t) (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) hinv)

/-- A moving kernel is continuous away from the integration endpoints. -/
theorem i6_movingKernel_cont {s : ℝ} (hs : 0 < s) (a : I6MovingLetter) :
    ContinuousOn (a.kernel s) (Ioo 0 1) := by
  unfold I6MovingLetter.kernel
  apply ContinuousOn.inv₀ (by fun_prop)
  intro x hx
  have hx0 := hx.1
  have hx1 := hx.2
  cases a <;> simp only [I6MovingLetter.location, sub_zero, sub_neg_eq_add]
  · exact hx0.ne'
  · exact sub_ne_zero.mpr hx1.ne
  · positivity
  · positivity

/-- The fixed comparison kernels are nonnegative in the integration interval. -/
theorem i6_fixedKernel_nonneg (a : Letter) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 ≤ a.kernel t := by
  have hp := sub_pos.mpr ht.2
  have ht0 := ht.1
  cases a <;> simp only [Letter.kernel_zero, Letter.kernel_one, Letter.kernel_negOne] <;> positivity

private noncomputable def i6FixedSign : List Letter → ℝ
  | [] => 1
  | a :: w => if AllZero (a :: w) then (-1) ^ (w.length + 1) else i6FixedSign w

private theorem i6_fixedSign_abs (w : List Letter) : |i6FixedSign w| = 1 := by
  induction w with
  | nil => norm_num [i6FixedSign]
  | cons a w ih =>
    by_cases h : AllZero (a :: w)
    · norm_num [i6FixedSign, h, abs_pow]
    · simpa only [i6FixedSign, ite_eq_right h] using ih

private theorem i6_fixedSign_hpl (w : List Letter) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    i6FixedSign w * hpl w t = |hpl w t| := by
  induction w generalizing t with
  | nil => simp [i6FixedSign]
  | cons a w ih =>
    by_cases h : AllZero (a :: w)
    · rw [i6FixedSign, ite_eq_left h, hpl_of_allZero h, abs_div, abs_pow]
      have hp : (0 : ℝ) ≤ ((a :: w).length.factorial : ℝ) := by positivity
      rw [abs_of_nonneg hp, abs_of_nonpos (log_nonpos ht.1.le ht.2.le), ← mul_div_assoc]
      conv_rhs => rw [← neg_one_mul (log t), mul_pow]
      rfl
    · have hn : 0 ≤ i6FixedSign (a :: w) * hpl (a :: w) t := by
        rw [i6FixedSign, ite_eq_right h, hpl_cons_of_not_allZero h,
          ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1.le,
          integral_Ioc_eq_integral_Ioo]
        apply integral_nonneg_of_ae
        exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
          change 0 ≤ i6FixedSign w * (a.kernel u * hpl w u)
          rw [mul_left_comm, ih ⟨hu.1, hu.2.trans ht.2⟩]
          exact mul_nonneg (i6_fixedKernel_nonneg a ⟨hu.1, hu.2.trans ht.2⟩) (abs_nonneg _)
      rw [← abs_of_nonneg hn, abs_mul, i6_fixedSign_abs, one_mul]


/-- All-zero words agree with the fixed logarithm convention. -/
theorem i6_movingHPL_allZero {s : ℝ} {w : List I6MovingLetter}
    (hw : AllZero (w.map I6MovingLetter.fixed)) :
    i6MovingHPL s w = hpl (w.map I6MovingLetter.fixed) := by
  funext t
  cases w with
  | nil => rfl
  | cons a w =>
    rw [hpl_of_allZero hw]
    simp only [i6MovingHPL, List.map_cons, List.length_cons, List.length_map,
      ite_eq_left (show AllZero (a.fixed :: w.map I6MovingLetter.fixed) from hw)]

/-- A fixed HPL fiber controls the absolute value of a comparison integral. -/
theorem i6_hpl_majorant_integral {f : ℝ → ℝ} {a : Letter} {w : List Letter} {x C : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hC : 0 ≤ C) (hcont : ContinuousOn f (Ioo 0 x))
    (hf : ∀ t ∈ Ioo (0 : ℝ) x, |f t| ≤ C * (a.kernel t * |hpl w t|))
    (href : IntervalIntegrable (fun t => a.kernel t * hpl w t) volume 0 x) :
    IntervalIntegrable f volume 0 x ∧
      (∫ t in (0 : ℝ)..x, |f t|) ≤ C * |∫ t in (0 : ℝ)..x, a.kernel t * hpl w t| := by
  let r (t : ℝ) := a.kernel t * hpl w t
  let c := i6FixedSign w
  have hc : |c| = 1 := i6_fixedSign_abs _
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) : |f t| ≤ C * (c * r t) := by
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
    unfold r
    rw [mul_left_comm c, i6_fixedSign_hpl _ ht']
    exact hf t ht
  have hri : IntervalIntegrable (fun t => C * (c * r t)) volume 0 x :=
    (href.const_mul c).const_mul C
  have hi : IntervalIntegrable f volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
    refine (hri.1.mono_set Ioo_subset_Ioc_self).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    exact (Real.norm_eq_abs _).trans_le (he t ht)
  refine ⟨hi, ?_⟩
  change (∫ t in (0 : ℝ)..x, |f t|) ≤ C * |∫ t in (0 : ℝ)..x, r t|
  calc
    _ ≤ ∫ t in (0 : ℝ)..x, C * (c * r t) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hx.1.le hi.abs hri he
    _ = C * (c * ∫ t in (0 : ℝ)..x, r t) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      simpa only [abs_mul, hc, one_mul] using le_abs_self (c * ∫ t in (0 : ℝ)..x, r t)

/-- The absolute fixed HPL fiber is integrable whenever the fixed fiber is. -/
theorem i6_hpl_abs_fiber_integrable (a : Letter) (w : List Letter) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1)
    (hi : IntervalIntegrable (fun t => a.kernel t * hpl w t) volume 0 x) :
    IntervalIntegrable (fun t => a.kernel t * |hpl w t|) volume 0 x := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp hi.abs).congr_fun
  · intro t ht
    dsimp only
    rw [abs_mul, abs_of_nonneg (i6_fixedKernel_nonneg a ⟨ht.1, ht.2.trans_le hx.2⟩)]
  · exact measurableSet_Ioo

private theorem i6_moving_integrand {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {a : I6MovingLetter} {w : List I6MovingLetter}
    (hcont : ContinuousOn (i6MovingHPL s w) (Ioo 0 1))
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      |i6MovingHPL s w t| ≤ s⁻¹ ^ w.length * |hpl (w.map I6MovingLetter.fixed) t|)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (href : IntervalIntegrable (fun t => a.fixed.kernel t * hpl (w.map I6MovingLetter.fixed) t)
      volume 0 x) :
    IntervalIntegrable (fun t => a.kernel s t * i6MovingHPL s w t) volume 0 x ∧
      (∫ t in (0 : ℝ)..x, |a.kernel s t * i6MovingHPL s w t|) ≤
        s⁻¹ ^ (w.length + 1) * |∫ t in (0 : ℝ)..x,
          a.fixed.kernel t * hpl (w.map I6MovingLetter.fixed) t| := by
  have hs0 := hs.1
  apply i6_hpl_majorant_integral hx (by positivity)
    (((i6_movingKernel_cont hs0 a).mul hcont).mono fun _ ht => ⟨ht.1, ht.2.trans_le hx.2⟩)
    _ href
  intro t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
  simp only [Pi.mul_apply, abs_mul]
  refine (mul_le_mul (i6_kernel_majorant hs ht' a) (hbound t ht') (abs_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hs0.le) (i6_fixedKernel_nonneg _ ht'))).trans_eq ?_
  rw [pow_succ]
  ring

/-- Continuity and comparison to the fixed HPL for a positive share at most one. -/
theorem i6_movingHPL_control {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (w : List I6MovingLetter) :
    ContinuousOn (i6MovingHPL s w) (Ioo 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1,
        |i6MovingHPL s w x| ≤ s⁻¹ ^ w.length * |hpl (w.map I6MovingLetter.fixed) x| := by
  have hn : 1 ≤ s⁻¹ := (one_le_inv₀ hs.1).2 hs.2
  induction w with
  | nil => exact ⟨continuousOn_const, by simp [i6MovingHPL]⟩
  | cons a w ih =>
    by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
    · rw [i6_movingHPL_allZero hw]
      refine ⟨continuousOn_hpl _, fun x hx => ?_⟩
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hn)
    · have hctrl (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :=
        i6_moving_integrand hs ih.1 ih.2 ⟨hx.1, hx.2.le⟩
          (intervalIntegrable_kernel_mul_hpl hw hx.1.le hx.2)
      rw [i6_movingHPL_cons hw]
      refine ⟨?_, fun x hx => ?_⟩
      · intro x hx
        have hc := (i6_movingKernel_cont hs.1 a).mul ih.1
        exact (intervalIntegral.integral_hasDerivAt_right (hctrl x hx).1
          (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (hc.continuousAt (isOpen_Ioo.mem_nhds hx))).continuousAt.continuousWithinAt
      · rw [List.length_cons, List.map_cons, hpl_cons_of_not_allZero hw]
        exact (intervalIntegral.abs_integral_le_integral_abs hx.1.le).trans (hctrl x hx).2

/-- Integrability of a word fiber with a regular leading letter at the right endpoint. -/
theorem i6_movingHPL_integrand_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {a : I6MovingLetter} {w : List I6MovingLetter} (ha : a ≠ I6MovingLetter.one)
    (hz : ¬AllZero ((a :: w).map I6MovingLetter.fixed)) :
    IntervalIntegrable (fun t => a.kernel s t * i6MovingHPL s w t) volume 0 1 := by
  have f : a.fixed ≠ Letter.one := by cases a <;> simp_all [I6MovingLetter.fixed]
  obtain ⟨hc, hb⟩ := i6_movingHPL_control hs w
  exact (i6_moving_integrand hs hc hb ⟨zero_lt_one, le_rfl⟩
    (intervalIntegrable_kernel_mul_hpl_one f hz)).1

end QED.ThreeLoopE
