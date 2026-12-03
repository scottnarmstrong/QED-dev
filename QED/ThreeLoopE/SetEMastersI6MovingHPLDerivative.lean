/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MovingHPL
public import Mathlib.Analysis.Calculus.Deriv.Basic
import QED.Polylog.ParamHPL
import QED.Polylog.HPLCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Differentiating moving-letter integrals

The two moving kernels and their share derivatives are bounded by the
fixed negative-letter kernel on each closed share interval away from
zero. This allows differentiation under the integral for each word,
including the value at the right endpoint when its first pole is regular.
-/

public section

open Set Real MeasureTheory Filter Topology QED.Polylog.HPL QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

namespace I6MovingLetter

/-- The derivative of the kernel with respect to the share. -/
@[expose] noncomputable def shareDerivative (s : ℝ) (a : I6MovingLetter) (t : ℝ) : ℝ :=
  match a with
  | negShare => -((t + s) ^ 2)⁻¹
  | negInvShare => ((1 + s * t) ^ 2)⁻¹
  | _ => 0

/-- The kernel's derivative with respect to the share. -/
theorem hasDerivAt_share_kernel {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (0 : ℝ) 1)
    (a : I6MovingLetter) :
    HasDerivAt (fun s => a.kernel s t) (a.shareDerivative s t) s := by
  have ht0 := ht.1
  cases a with
  | zero =>
    change HasDerivAt (fun _ : ℝ => (t - 0)⁻¹) 0 s
    exact hasDerivAt_const s _
  | one =>
    change HasDerivAt (fun _ : ℝ => (t - 1)⁻¹) 0 s
    exact hasDerivAt_const s _
  | negShare =>
    unfold kernel location shareDerivative
    simp only [sub_neg_eq_add]
    simpa only [mul_one, Function.comp_def] using
      (hasDerivAt_inv (show t + s ≠ 0 by positivity)).comp s
        ((hasDerivAt_id' s).const_add t)
  | negInvShare =>
    unfold kernel location shareDerivative
    simp only [sub_neg_eq_add]
    have h := (hasDerivAt_inv (show t + s⁻¹ ≠ 0 by positivity)).comp s
      ((hasDerivAt_inv hs.ne').const_add t)
    refine h.congr_deriv ?_
    have he : 0 < 1 + s * t := by positivity
    field_simp
    ring

/-- The share derivative of a kernel is continuous in the integration coordinate. -/
theorem continuousOn_shareDerivative {s : ℝ} (hs : 0 < s) (a : I6MovingLetter) :
    ContinuousOn (a.shareDerivative s) (Ioo 0 1) := by
  cases a with
  | zero => exact continuousOn_const
  | one => exact continuousOn_const
  | negShare =>
    unfold shareDerivative
    refine ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
    have := ht.1
    positivity
  | negInvShare =>
    unfold shareDerivative
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    have := ht.1
    positivity

end I6MovingLetter

/-- Differentiate the kernel one factor at a time in the word recursion. -/
@[expose] noncomputable def i6MovingHPLD (s : ℝ) : List I6MovingLetter → ℝ → ℝ
  | [], _ => 0
  | a :: w, x =>
    if AllZero ((a :: w).map I6MovingLetter.fixed) then 0
    else ∫ t in (0 : ℝ)..x, a.shareDerivative s t * i6MovingHPL s w t +
      a.kernel s t * i6MovingHPLD s w t

/-- The differentiated integral recursion for a word that is not all zeros. -/
theorem i6_movingHPLD_cons {s : ℝ} {a : I6MovingLetter} {w : List I6MovingLetter}
    (hw : ¬AllZero ((a :: w).map I6MovingLetter.fixed)) :
    i6MovingHPLD s (a :: w) = fun x => ∫ t in (0 : ℝ)..x,
      a.shareDerivative s t * i6MovingHPL s w t + a.kernel s t * i6MovingHPLD s w t := by
  funext x
  rw [i6MovingHPLD, ite_eq_right hw]

private theorem i6_share_uniform_bound {d s t : ℝ} (hd : 0 < d) (hs : s ∈ Icc d 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) :
    |a.kernel s t| ≤ (2 / d ^ 2) * a.fixed.kernel t ∧
      |a.shareDerivative s t| ≤ (2 / d ^ 2) * a.fixed.kernel t := by
  have hd1 := hs.1.trans hs.2
  have hs0 := hd.trans_le hs.1
  have ht0 := ht.1
  have hn : 0 < 2 / d ^ 2 := by positivity
  have d₂ : 0 < d ^ 2 := by positivity
  have hinv : s⁻¹ ≤ 2 / d ^ 2 := by
    refine (inv_anti₀ hd hs.1).trans ?_
    apply (le_div_iff₀ d₂).2
    field_simp
    linarith
  refine ⟨(i6_kernel_majorant ⟨hs0, hs.2⟩ ht a).trans
    (mul_le_mul_of_nonneg_right hinv (i6_fixedKernel_nonneg _ ht)), ?_⟩
  have h1t : 0 < 1 + t := by positivity
  have hcommon : (d ^ 2)⁻¹ ≤ (2 / d ^ 2) * (1 + t)⁻¹ := by
    apply (le_div_iff₀ h1t).2
    change (d ^ 2)⁻¹ * (1 + t) ≤ 2 / d ^ 2
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [ht.2]) d₂.le
  cases a with
  | zero =>
    simp only [I6MovingLetter.shareDerivative, abs_zero]
    exact mul_nonneg hn.le (i6_fixedKernel_nonneg _ ht)
  | one =>
    simp only [I6MovingLetter.shareDerivative, abs_zero]
    exact mul_nonneg hn.le (i6_fixedKernel_nonneg _ ht)
  | negShare =>
    simp only [I6MovingLetter.shareDerivative, I6MovingLetter.fixed, Letter.kernel_negOne,
      abs_neg, abs_of_nonneg (by positivity : 0 ≤ ((t + s) ^ 2)⁻¹)]
    exact (inv_anti₀ d₂ (pow_le_pow_left₀ hd.le (by linarith [hs.1]) 2)).trans hcommon
  | negInvShare =>
    simp only [I6MovingLetter.shareDerivative, I6MovingLetter.fixed, Letter.kernel_negOne,
      abs_of_nonneg (by positivity : 0 ≤ ((1 + s * t) ^ 2)⁻¹)]
    apply le_trans _ hcommon
    exact inv_anti₀ d₂ (pow_le_pow_left₀ hd.le (by linarith [mul_pos hs0 ht0]) 2)

private theorem i6_share_uniform_HPL {d s : ℝ} (hd : 0 < d) (hs : s ∈ Icc d 1)
    (w : List I6MovingLetter) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |i6MovingHPL s w t| ≤ (2 / d ^ 2) ^ w.length * |hpl (w.map I6MovingLetter.fixed) t| := by
  have hs0 := hd.trans_le hs.1
  have hinv : s⁻¹ ≤ 2 / d ^ 2 := by
    refine (inv_anti₀ hd hs.1).trans ?_
    apply (le_div_iff₀ (by positivity : 0 < d ^ 2)).2
    field_simp
    linarith [hs.1.trans hs.2]
  exact ((i6_movingHPL_control ⟨hs0, hs.2⟩ w).2 t ht).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) hinv _) (abs_nonneg _))

private theorem i6_share_integrand_bound {d s : ℝ} (hd : 0 < d) (hs : s ∈ Icc d 1)
    (a : I6MovingLetter) (w : List I6MovingLetter)
    (hw : ∀ t ∈ Ioo (0 : ℝ) 1,
      |i6MovingHPLD s w t| ≤ (w.length : ℝ) * (2 / d ^ 2) ^ w.length *
        |hpl (w.map I6MovingLetter.fixed) t|)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |a.shareDerivative s t * i6MovingHPL s w t + a.kernel s t * i6MovingHPLD s w t| ≤
      ((w.length : ℝ) + 1) * (2 / d ^ 2) ^ (w.length + 1) *
        (a.fixed.kernel t * |hpl (w.map I6MovingLetter.fixed) t|) := by
  let B := 2 / d ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have ha := i6_share_uniform_bound hd hs ht a
  have h₁ := mul_le_mul ha.2 (i6_share_uniform_HPL hd hs w ht) (abs_nonneg _)
    (mul_nonneg hB (i6_fixedKernel_nonneg _ ht))
  have h₂ := mul_le_mul ha.1 (hw t ht) (abs_nonneg _)
    (mul_nonneg hB (i6_fixedKernel_nonneg _ ht))
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [pow_succ]
  ring

/-- The share derivative has the integrable fixed-letter majorant, uniformly in the share. -/
theorem i6_movingHPLD_control {d s : ℝ} (hd : 0 < d) (hs : s ∈ Icc d 1)
    (w : List I6MovingLetter) :
    ContinuousOn (i6MovingHPLD s w) (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        |i6MovingHPLD s w t| ≤ (w.length : ℝ) * (2 / d ^ 2) ^ w.length *
          |hpl (w.map I6MovingLetter.fixed) t| := by
  have hs0 := hd.trans_le hs.1
  induction w with
  | nil => exact ⟨continuousOn_const, by simp [i6MovingHPLD]⟩
  | cons a w ih =>
    by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
    · have he : i6MovingHPLD s (a :: w) = fun _ => 0 := by
        funext x
        rw [i6MovingHPLD, ite_eq_left hw]
      rw [he]
      exact ⟨continuousOn_const, fun t _ => by rw [abs_zero]; positivity⟩
    let f (t : ℝ) := a.shareDerivative s t * i6MovingHPL s w t +
      a.kernel s t * i6MovingHPLD s w t
    have hc : ContinuousOn f (Ioo 0 1) :=
      ((a.continuousOn_shareDerivative hs0).mul (i6_movingHPL_control ⟨hs0, hs.2⟩ w).1).add
        ((i6_movingKernel_cont hs0 a).mul ih.1)
    have hi (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :=
      i6_hpl_majorant_integral (C := ((w.length : ℝ) + 1) * (2 / d ^ 2) ^ (w.length + 1))
        ⟨hx.1, hx.2.le⟩ (by positivity) (hc.mono fun _ ht => ⟨ht.1, ht.2.trans hx.2⟩)
        (fun _ ht => i6_share_integrand_bound hd hs a w ih.2 ⟨ht.1, ht.2.trans hx.2⟩)
        (intervalIntegrable_kernel_mul_hpl hw hx.1.le hx.2)
    rw [i6_movingHPLD_cons hw]
    refine ⟨?_, fun x hx => ?_⟩
    · intro x hx
      exact (intervalIntegral.integral_hasDerivAt_right (hi x hx).1
        (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hc.continuousAt (isOpen_Ioo.mem_nhds hx))).continuousAt.continuousWithinAt
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons]
      rw [hpl_cons_of_not_allZero hw]
      exact (intervalIntegral.abs_integral_le_integral_abs hx.1.le).trans (hi x hx).2


private theorem i6_share_ref_integrable {a : I6MovingLetter} {w : List I6MovingLetter}
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hr : x = 1 → a ≠ I6MovingLetter.one)
    (hw : ¬AllZero ((a :: w).map I6MovingLetter.fixed)) :
    IntervalIntegrable (fun t => a.fixed.kernel t * hpl (w.map I6MovingLetter.fixed) t)
      volume 0 x := by
  rcases eq_or_lt_of_le hx.2 with he | hlt
  · have h := hr he
    subst x
    exact intervalIntegrable_kernel_mul_hpl_one
      (by cases a <;> simp_all [I6MovingLetter.fixed]) hw
  · exact intervalIntegrable_kernel_mul_hpl hw hx.1.le hlt

private theorem i6_movingHPL_allZeroD {s : ℝ} {w : List I6MovingLetter}
    (hw : AllZero (w.map I6MovingLetter.fixed)) : i6MovingHPLD s w = fun _ => 0 := by
  funext t
  cases w with
  | nil => rfl
  | cons a w => rw [i6MovingHPLD, ite_eq_left hw]

/-- Derivative of the moving-letter integral in its upper endpoint. -/
theorem i6_movingHPL_hasDerivAt_argument {s x : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) (w : List I6MovingLetter) :
    HasDerivAt (i6MovingHPL s (a :: w)) (a.kernel s x * i6MovingHPL s w x) x := by
  by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
  · have e := allZero_cons.mp (show AllZero (a.fixed :: w.map I6MovingLetter.fixed) from hw)
    have ha : a = I6MovingLetter.zero := by cases a <;> simp_all [I6MovingLetter.fixed]
    subst a
    rw [i6_movingHPL_allZero hw, i6_movingHPL_allZero e.2]
    simpa only [List.map_cons, I6MovingLetter.kernel, I6MovingLetter.location,
      I6MovingLetter.fixed, Letter.kernel_zero, sub_zero] using
      hasDerivAt_hpl_cons Letter.zero (w.map I6MovingLetter.fixed) hx
  let f (t : ℝ) := a.kernel s t * i6MovingHPL s w t
  have hc : ContinuousOn f (Ioo 0 1) :=
    (i6_movingKernel_cont hs.1 a).mul (i6_movingHPL_control hs w).1
  have hi := i6_hpl_majorant_integral (C := s⁻¹ ^ (w.length + 1))
    ⟨hx.1, hx.2.le⟩ (by have := hs.1; positivity)
    (hc.mono fun _ ht => ⟨ht.1, ht.2.trans hx.2⟩) ?_
    (intervalIntegrable_kernel_mul_hpl hw hx.1.le hx.2)
  · rw [i6_movingHPL_cons hw]
    exact intervalIntegral.integral_hasDerivAt_right hi.1
      (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
  · intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    unfold f
    rw [abs_mul]
    refine (mul_le_mul (i6_kernel_majorant hs ht' a) ((i6_movingHPL_control hs w).2 t ht')
      (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hs.1.le)
        (i6_fixedKernel_nonneg _ ht'))).trans_eq ?_
    rw [pow_succ]
    ring

/-- Derivative of the differentiated word in its upper endpoint. -/
theorem i6_movingHPLD_hasDerivAt_argument {s x : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (a : I6MovingLetter) (w : List I6MovingLetter) :
    HasDerivAt (i6MovingHPLD s (a :: w)) (a.shareDerivative s x * i6MovingHPL s w x +
      a.kernel s x * i6MovingHPLD s w x) x := by
  by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
  · have e := allZero_cons.mp (show AllZero (a.fixed :: w.map I6MovingLetter.fixed) from hw)
    have ha : a = I6MovingLetter.zero := by cases a <;> simp_all [I6MovingLetter.fixed]
    subst a
    rw [i6_movingHPL_allZeroD hw, i6_movingHPL_allZeroD e.2]
    simpa only [I6MovingLetter.shareDerivative, zero_mul, mul_zero, add_zero] using
      hasDerivAt_const x (0 : ℝ)
  let f (t : ℝ) := a.shareDerivative s t * i6MovingHPL s w t +
    a.kernel s t * i6MovingHPLD s w t
  have hs' : s ∈ Icc s 1 := ⟨le_rfl, hs.2⟩
  have hc : ContinuousOn f (Ioo 0 1) :=
    ((a.continuousOn_shareDerivative hs.1).mul (i6_movingHPL_control hs w).1).add
      ((i6_movingKernel_cont hs.1 a).mul (i6_movingHPLD_control hs.1 hs' w).1)
  have hi := i6_hpl_majorant_integral (C := ((w.length : ℝ) + 1) * (2 / s ^ 2) ^ (w.length + 1))
    ⟨hx.1, hx.2.le⟩ (by positivity) (hc.mono fun _ ht => ⟨ht.1, ht.2.trans hx.2⟩)
    (fun _ ht => i6_share_integrand_bound hs.1 hs' a w (i6_movingHPLD_control hs.1 hs' w).2
      ⟨ht.1, ht.2.trans hx.2⟩)
    (intervalIntegrable_kernel_mul_hpl hw hx.1.le hx.2)
  rw [i6_movingHPLD_cons hw]
  exact intervalIntegral.integral_hasDerivAt_right hi.1
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

/-- Differentiate the word with respect to the share, also at a regular upper endpoint. -/
theorem i6_movingHPL_hasDerivAt_share (w : List I6MovingLetter) {s x : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioc (0 : ℝ) 1)
    (hr : x = 1 → w.head? ≠ some I6MovingLetter.one) :
    HasDerivAt (fun y => i6MovingHPL y w x) (i6MovingHPLD s w x) s := by
  induction w generalizing s x with
  | nil => exact hasDerivAt_const _ _
  | cons a w ih =>
    by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
    · rw [i6_movingHPL_allZeroD hw]
      have e : (fun y => i6MovingHPL y (a :: w) x) =
          fun _ => hpl ((a :: w).map I6MovingLetter.fixed) x := by
        funext y
        rw [i6_movingHPL_allZero hw]
      rw [e]
      exact hasDerivAt_const _ _
    let d := s / 2
    have hd : 0 < d := half_pos hs.1
    have hsd : s ∈ Ioo d 1 := ⟨half_lt_self hs.1, hs.2⟩
    have hypos (y : ℝ) (hy : y ∈ Ioo d 1) : 0 < y := hd.trans hy.1
    have hys (y : ℝ) (hy : y ∈ Ioo d 1) : y ∈ Ioc (0 : ℝ) 1 := ⟨hypos y hy, hy.2.le⟩
    have hsubset (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1, ht.2.trans_le hx.2⟩
    let F (t y : ℝ) := a.kernel y t * i6MovingHPL y w t
    let F' (t y : ℝ) := a.shareDerivative y t * i6MovingHPL y w t +
      a.kernel y t * i6MovingHPLD y w t
    have ref := i6_share_ref_integrable hx (fun eq hn => hr eq (by simp [hn])) hw
    have hc (y : ℝ) (hy : y ∈ Ioo d 1) : ContinuousOn (fun t => F t y) (Ioo 0 x) :=
      ((i6_movingKernel_cont (hypos y hy) a).mul (i6_movingHPL_control (hys y hy) w).1).mono hsubset
    have hc' (y : ℝ) (hy : y ∈ Ioo d 1) : ContinuousOn (fun t => F' t y) (Ioo 0 x) :=
      (((a.continuousOn_shareDerivative (hypos y hy)).mul (i6_movingHPL_control (hys y hy) w).1).add
        ((i6_movingKernel_cont (hypos y hy) a).mul
          (i6_movingHPLD_control hd ⟨hy.1.le, hy.2.le⟩ w).1)).mono hsubset
    have hf (y : ℝ) (hy : y ∈ Ioo d 1) :
        AEStronglyMeasurable (fun t => F t y) (volume.restrict (Ioo 0 x)) :=
      (hc y hy).aestronglyMeasurable measurableSet_Ioo
    have hint : IntegrableOn (fun t => F t s) (Ioo 0 x) := by
      have hi := i6_hpl_majorant_integral (C := s⁻¹ ^ (w.length + 1)) hx
        (by have := hs.1; positivity) (hc s hsd) ?_ ref
      · exact hi.1.1.mono_set Ioo_subset_Ioc_self
      · intro t ht
        have ht' := hsubset t ht
        unfold F
        rw [abs_mul]
        refine (mul_le_mul (i6_kernel_majorant (hys s hsd) ht' a)
          ((i6_movingHPL_control (hys s hsd) w).2 t ht') (abs_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hs.1.le) (i6_fixedKernel_nonneg _ ht'))).trans_eq ?_
        rw [pow_succ]
        ring
    let B (t : ℝ) := ((w.length : ℝ) + 1) * (2 / d ^ 2) ^ (w.length + 1) *
      (a.fixed.kernel t * |hpl (w.map I6MovingLetter.fixed) t|)
    have hB : IntegrableOn B (Ioo 0 x) :=
      ((i6_hpl_abs_fiber_integrable _ _ hx ref).const_mul _).1.mono_set Ioo_subset_Ioc_self
    have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) (y : ℝ) (hy : y ∈ Ioo d 1)
        (_ : |y - s| < 1) : |F' t y| ≤ B t :=
      i6_share_integrand_bound hd ⟨hy.1.le, hy.2.le⟩ a w
        (i6_movingHPLD_control hd ⟨hy.1.le, hy.2.le⟩ w).2 (hsubset t ht)
    have hDer (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) (y : ℝ) (hy : y ∈ Ioo d 1) :
        HasDerivAt (F t) (F' t y) y := by
      have ht' := hsubset t ht
      have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨hypos y hy, hy.2⟩
      exact (a.hasDerivAt_share_kernel hy'.1 ht').fun_mul
        (ih hy' ⟨ht'.1, ht'.2.le⟩ (fun e => False.elim (ht'.2.ne e)))
    have hd' := (hasDerivAt_setIntegral_param measurableSet_Ioo hsd hf hint
      ((hc' s hsd).aestronglyMeasurable measurableSet_Ioo) one_pos hB hb hDer).2
    have e : (fun y => i6MovingHPL y (a :: w) x) = fun y => ∫ t in Ioo (0 : ℝ) x, F t y := by
      funext y
      rw [i6_movingHPL_cons hw]
      dsimp only
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    rw [e, i6_movingHPLD_cons hw]
    dsimp only
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    exact hd'


/-- The parameter derivative of every word tends to zero at the lower argument endpoint. -/
theorem i6_movingHPLD_tendsto_argument_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) : Tendsto (i6MovingHPLD s w) (𝓝[>] 0) (𝓝 0) := by
  by_cases hw : AllZero (w.map I6MovingLetter.fixed)
  · rw [i6_movingHPL_allZeroD hw]
    exact tendsto_const_nhds
  let C := (w.length : ℝ) * (2 / s ^ 2) ^ w.length
  have hc : 0 ≤ C := by unfold C; positivity
  have hbound := (i6_movingHPLD_control hs.1 ⟨le_rfl, hs.2⟩ w).2
  have hh : Tendsto (fun t => C * |hpl (w.map I6MovingLetter.fixed) t|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using ((tendsto_hpl_zero hw).abs).const_mul C
  apply squeeze_zero_norm' ?_ hh
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [Real.norm_eq_abs]
  exact hbound t ht

/-- At the collision share, every word with regular upper endpoint has the fixed-letter limit. -/
theorem i6_movingHPL_tendsto_share_one (w : List I6MovingLetter) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hr : x = 1 → w.head? ≠ some I6MovingLetter.one) :
    Tendsto (fun y => i6MovingHPL y w x) (𝓝[<] 1) (𝓝 (i6MovingHPL 1 w x)) := by
  induction w generalizing x with
  | nil => exact tendsto_const_nhds
  | cons a w ih =>
    by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
    · have he : (fun y => i6MovingHPL y (a :: w) x) =
          fun _ => hpl ((a :: w).map I6MovingLetter.fixed) x := by
        funext y
        rw [i6_movingHPL_allZero hw]
      rw [he, i6_movingHPL_allZero hw]
      exact tendsto_const_nhds
    let d : ℝ := 1 / 2
    have hd : 0 < d := by norm_num [d]
    let B (t : ℝ) := (2 / d ^ 2) ^ (w.length + 1) *
      (a.fixed.kernel t * |hpl (w.map I6MovingLetter.fixed) t|)
    let F (t y : ℝ) := a.kernel y t * i6MovingHPL y w t
    have hsubset (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1, ht.2.trans_le hx.2⟩
    have ref := i6_share_ref_integrable hx (fun e h => hr e (by simp [h])) hw
    have hB : IntegrableOn B (Ioo 0 x) :=
      ((i6_hpl_abs_fiber_integrable _ _ hx ref).const_mul _).1.mono_set Ioo_subset_Ioc_self
    have hd1 : d < 1 := by norm_num [d]
    have hnear : Ioo d 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hd1
    have hm : ∀ᶠ y in 𝓝[<] (1 : ℝ),
        AEStronglyMeasurable (fun t => F t y) (volume.restrict (Ioo 0 x)) := by
      filter_upwards [hnear] with y hy
      have hy' : y ∈ Ioc (0 : ℝ) 1 := ⟨hd.trans hy.1, hy.2.le⟩
      exact (((i6_movingKernel_cont hy'.1 a).mul
        (i6_movingHPL_control hy' w).1).mono hsubset).aestronglyMeasurable measurableSet_Ioo
    have hb : ∀ᶠ y in 𝓝[<] (1 : ℝ), ∀ t ∈ Ioo (0 : ℝ) x, |F t y| ≤ B t := by
      filter_upwards [hnear] with y hy t ht
      have ht' := hsubset t ht
      have hd' : y ∈ Icc d 1 := ⟨hy.1.le, hy.2.le⟩
      have hB0 : 0 ≤ 2 / d ^ 2 := by positivity
      unfold F
      rw [abs_mul]
      refine (mul_le_mul (i6_share_uniform_bound hd hd' ht' a).1
        (i6_share_uniform_HPL hd hd' w ht') (abs_nonneg _)
        (mul_nonneg hB0 (i6_fixedKernel_nonneg _ ht'))).trans_eq ?_
      unfold B
      rw [pow_succ]
      ring
    have hl (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) :
        Tendsto (F t) (𝓝[<] 1) (𝓝 (F t 1)) := by
      have ht' := hsubset t ht
      exact ((a.hasDerivAt_share_kernel one_pos ht').continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mul
        (ih ⟨ht'.1, ht'.2.le⟩ (fun e => False.elim (ht'.2.ne e)))
    have he (y : ℝ) : i6MovingHPL y (a :: w) x = ∫ t in Ioo (0 : ℝ) x, F t y := by
      rw [i6_movingHPL_cons hw]
      dsimp only
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    simp_rw [he]
    exact tendsto_setIntegral_param measurableSet_Ioo hm hb hB hl


/-- The parameter derivative is continuous up to a regular right argument endpoint. -/
theorem i6_movingHPLD_tendsto_argument_one {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (a : I6MovingLetter) (w : List I6MovingLetter) (ha : a ≠ I6MovingLetter.one) :
    Tendsto (i6MovingHPLD s (a :: w)) (𝓝[<] 1) (𝓝 (i6MovingHPLD s (a :: w) 1)) := by
  by_cases hw : AllZero ((a :: w).map I6MovingLetter.fixed)
  · rw [i6_movingHPL_allZeroD hw]
    exact tendsto_const_nhds
  let f (t : ℝ) := a.shareDerivative s t * i6MovingHPL s w t +
    a.kernel s t * i6MovingHPLD s w t
  have hs' : s ∈ Icc s 1 := ⟨le_rfl, hs.2⟩
  have hc : ContinuousOn f (Ioo 0 1) :=
    ((a.continuousOn_shareDerivative hs.1).mul (i6_movingHPL_control hs w).1).add
      ((i6_movingKernel_cont hs.1 a).mul (i6_movingHPLD_control hs.1 hs' w).1)
  have hi := (i6_hpl_majorant_integral (C := ((w.length : ℝ) + 1) *
      (2 / s ^ 2) ^ (w.length + 1)) ⟨zero_lt_one, le_rfl⟩ (by positivity) hc
    (fun _ ht => i6_share_integrand_bound hs.1 hs' a w (i6_movingHPLD_control hs.1 hs' w).2 ht)
    (i6_share_ref_integrable ⟨zero_lt_one, le_rfl⟩ (fun _ => ha) hw)).1
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hi
  have H := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
    (by rwa [uIcc_of_le zero_le_one] : IntegrableOn f (uIcc 0 1))
  rw [uIcc_of_le zero_le_one] at H
  rw [i6_movingHPLD_cons hw]
  exact (H 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT zero_lt_one)

end QED.ThreeLoopE
