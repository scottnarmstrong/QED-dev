/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Photon
import QED.ThreeLoopD.SetDMastersI3FValCoV
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Changes of variables for the dotted I7 at zero

With C = 1 + n, put z = a/l, w = C*a*l/(a+l), s = w + b*n and u = w*z.
The interval 0 < w < s parameterizes n at fixed s. The remaining w integral
is rational and its endpoints produce two logarithms.
-/

public section

open MeasureTheory Set Real Filter
open scoped ENNReal

namespace QED.ThreeLoopE

private noncomputable def i7BubbleLog (b s u : ℝ) : ℝ :=
  log (1 + s ^ 2 / ((s + b * (1 - b)) * (1 + u))) / s ^ 2

private theorem i7BubbleLog_nonneg {b s u : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    (hu : 0 < u) : 0 ≤ i7BubbleLog b s u := by
  have hb₀ : 0 < b := hb.1
  have hb₁ : 0 < 1 - b := sub_pos.mpr hb.2
  unfold i7BubbleLog
  exact div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)

private theorem measurable_i7BubbleLog : Measurable (fun p : ℝ × ℝ × ℝ =>
    i7BubbleLog p.1 p.2.1 p.2.2) := by
  unfold i7BubbleLog
  fun_prop

private theorem i7PhotonMoment_zero_eq {a b n l : ℝ} (ha : 0 < a) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hn : 0 < n) (hl : 0 < l) :
    let r := a + l
    let C := 1 + n
    let w := C * (a * l / r)
    let s := w + b * n
    i7PhotonMoment 0 a b n l = a / r ^ 2 * i7BubbleLog b s (C * (a ^ 2 / r)) := by
  dsimp only
  unfold i7PhotonMoment i7BubbleLog
  dsimp only
  let r := a + l
  let C := 1 + n
  let s := C * (a * l / r) + b * n
  let D := (1 + C * (a ^ 2 / r)) * (s + b * (1 - b))
  have hb₀ : 0 < b := hb.1
  have hb₁ : 0 < 1 - b := sub_pos.mpr hb.2
  have hr : 0 < r := by dsimp [r]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hlog : -log (1 - s ^ 2 / (D + s ^ 2)) = log (1 + s ^ 2 / D) := by
    rw [← log_inv]
    congr 1
    field_simp [hD.ne']
    ring
  simp only [ite_true, eq_self]
  change a / (r ^ 2 * s ^ 2) * -log (1 - s ^ 2 / (D + s ^ 2)) =
    a / r ^ 2 * (log (1 + s ^ 2 / ((s + b * (1 - b)) * (1 + C * (a ^ 2 / r)))) / s ^ 2)
  rw [hlog, mul_comm (s + b * (1 - b))]
  change a / (r ^ 2 * s ^ 2) * log (1 + s ^ 2 / D) =
    a / r ^ 2 * (log (1 + s ^ 2 / D) / s ^ 2)
  rw [div_mul_eq_mul_div, div_mul_div_comm]

theorem i7Bubble_integral_rational {b s u : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hu : 0 < u) :
    (∫ w in Ioo 0 s, 1 / ((b + s - w) * (w + u))) =
      (log (1 + s / b) + log (1 + s / u)) / (b + s + u) := by
  have hcont : ContinuousOn (fun w : ℝ => 1 / ((b + s - w) * (w + u))) (uIcc 0 s) := by
    apply continuousOn_const.div (by fun_prop)
    rw [uIcc_of_le hs.le]
    intro w hw
    exact (mul_pos (by linarith [hw.2]) (by linarith [hw.1])).ne'
  let P (w : ℝ) := (log (w + u) - log (b + s - w)) / (b + s + u)
  have hP (w : ℝ) (hw : w ∈ uIcc 0 s) :
      HasDerivAt P (1 / ((b + s - w) * (w + u))) w := by
    rw [uIcc_of_le hs.le] at hw
    have hu' : 0 < w + u := by linarith [hw.1]
    have hb' : 0 < b + s - w := by linarith [hw.2]
    have h₁ := ((hasDerivAt_id w).add_const u).log hu'.ne'
    have h₂ := ((hasDerivAt_const w (b + s)).sub (hasDerivAt_id w)).log hb'.ne'
    refine ((h₁.sub h₂).div_const (b + s + u)).congr_deriv ?_
    simp only [id_eq, zero_sub, Pi.sub_apply]
    field_simp
    ring
  have hbLog : log (1 + s / b) = log (b + s) - log b := by
    rw [show 1 + s / b = (b + s) / b by field_simp, log_div (by positivity) hb.ne']
  have huLog : log (1 + s / u) = log (s + u) - log u := by
    rw [show 1 + s / u = (s + u) / u by field_simp; ring, log_div (by positivity) hu.ne']
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) s =ᵐ[volume] Ioc 0 s),
    ← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hP hcont.intervalIntegrable, hbLog, huLog]
  dsimp only [P]
  rw [add_sub_cancel_right, zero_add, sub_zero]
  ring

theorem i7_lintegral_scale_Ioi {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi 0, g x) = ∫⁻ x in Ioi 0, ENNReal.ofReal k * g (k * x) := by
  have hd (x : ℝ) (hx : x ∈ Ioi 0) :
      HasDerivWithinAt (fun x => k * x) k (Ioi 0) x := by
    exact (((hasDerivAt_id x).const_mul k).congr_deriv (mul_one k)).hasDerivWithinAt
  have hinj : InjOn (fun x => k * x) (Ioi 0) := fun x _ y _ h => mul_left_cancel₀ hk.ne' h
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj g
  rwa [image_mul_left_Ioi hk, mul_zero, abs_of_pos hk] at he

theorem i7_lintegral_bubble_ratio {w : ℝ} (hw : 0 < w) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo 0 1, g x) = ∫⁻ u in Ioi 0, ENNReal.ofReal (w / (w + u) ^ 2) * g (u / (w + u)) := by
  have hd (u : ℝ) (hu : u ∈ Ioi 0) :
      HasDerivWithinAt (fun u => u / (w + u)) (w / (w + u) ^ 2) (Ioi 0) u := by
    have hu₀ : 0 < u := hu
    have hwu : 0 < w + u := by positivity
    apply HasDerivAt.hasDerivWithinAt
    refine ((hasDerivAt_id u).div ((hasDerivAt_id u).const_add w) hwu.ne').congr_deriv ?_
    simp only [id_eq, one_mul, mul_one]
    rw [add_sub_cancel_right]
  have hinj : InjOn (fun u => u / (w + u)) (Ioi 0) := by
    intro u hu v hv h
    have hu₀ : 0 < u := hu
    have hv₀ : 0 < v := hv
    have h' := (div_eq_div_iff (by positivity) (by positivity)).mp h
    have h'' : w * u = w * v := by linear_combination h'
    exact mul_left_cancel₀ hw.ne' h''
  have himg : (fun u => u / (w + u)) '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu₀ : 0 < u := hu
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    · rintro ⟨hx₀, hx₁⟩
      have hx : 0 < 1 - x := sub_pos.mpr hx₁
      refine ⟨w * x / (1 - x), show 0 < _ by positivity, ?_⟩
      dsimp only
      rw [div_eq_iff (by positivity)]
      field_simp
      ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu₀ : 0 < u := hu
  rw [abs_of_pos (by positivity)]

private noncomputable def i7BubblePolar (b n : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := (1 + n) * p.1 * (p.2 * (1 - p.2))
  p.2 * i7BubbleLog b (w + b * n) ((1 + n) * (p.1 * p.2 ^ 2))

private theorem measurable_i7BubblePolar (b n : ℝ) : Measurable (i7BubblePolar b n) := by
  unfold i7BubblePolar i7BubbleLog
  fun_prop

private theorem i7Bubble_lintegral_polar {b n : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hn : 0 < n) :
    (∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0, ENNReal.ofReal (i7PhotonMoment 0 a b n l)) =
      ∫⁻ r in Ioi 0, ∫⁻ x in Ioo 0 1, ENNReal.ofReal (i7BubblePolar b n (r, x)) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (i7PhotonMoment 0 p.1 b n p.2)) := by
    unfold i7PhotonMoment
    simp only [ite_true, eq_self]
    fun_prop
  rw [QED.ThreeLoopD.i3V_lintegral_polar hm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr₀ : 0 < r := hr
  have hrne : r ≠ 0 := hr₀.ne'
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hx₀ : 0 < x := hx.1
  have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
  dsimp only
  rw [i7PhotonMoment_zero_eq (mul_pos hr₀ hx₀) hb hn (mul_pos hr₀ hx₁),
    ← ENNReal.ofReal_mul hr₀.le]
  congr 1
  unfold i7BubblePolar
  rw [show r * x + r * (1 - x) = r by ring]
  dsimp only
  rw [show r * x * (r * (1 - x)) / r = r * (x * (1 - x)) by field_simp,
    show (r * x) ^ 2 / r = r * x ^ 2 by field_simp]
  field_simp

private theorem i7Bubble_lintegral_for_fixed_b_n {b n : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hn : 0 < n) :
    (∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0, ENNReal.ofReal (i7PhotonMoment 0 a b n l)) =
      ∫⁻ w in Ioi 0, ∫⁻ u in Ioi 0,
        ENNReal.ofReal (i7BubbleLog b (w + b * n) u / ((1 + n) * (w + u))) := by
  rw [i7Bubble_lintegral_polar hb hn,
    lintegral_lintegral_swap (f := fun r x => ENNReal.ofReal (i7BubblePolar b n (r, x)))
      (ENNReal.measurable_ofReal.comp (measurable_i7BubblePolar b n)).aemeasurable]
  have hC : 0 < 1 + n := by positivity
  have e : (∫⁻ x in Ioo 0 1, ∫⁻ r in Ioi 0, ENNReal.ofReal (i7BubblePolar b n (r, x))) =
      ∫⁻ x in Ioo 0 1, ∫⁻ w in Ioi 0,
        ENNReal.ofReal (i7BubbleLog b (w + b * n) (w * x / (1 - x)) /
          ((1 + n) * (1 - x))) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx₀ : 0 < x := hx.1
    have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
    have hk : 0 < ((1 + n) * (x * (1 - x)))⁻¹ := by positivity
    dsimp only
    rw [i7_lintegral_scale_Ioi hk]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro w _
    dsimp only
    rw [← ENNReal.ofReal_mul hk.le]
    congr 1
    unfold i7BubblePolar
    dsimp only
    rw [show (1 + n) * (((1 + n) * (x * (1 - x)))⁻¹ * w) * (x * (1 - x)) = w by
        field_simp,
      show (1 + n) * (((1 + n) * (x * (1 - x)))⁻¹ * w * x ^ 2) =
          w * x / (1 - x) by field_simp]
    field_simp
  rw [e, lintegral_lintegral_swap]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro w hw
    have hw₀ : 0 < w := hw
    dsimp only
    rw [i7_lintegral_bubble_ratio hw₀]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu₀ : 0 < u := hu
    have hwu : 0 < w + u := by positivity
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 1 - u / (w + u) = w / (w + u) by field_simp; ring,
      show w * (u / (w + u)) / (w / (w + u)) = u by field_simp]
    field_simp
  · apply Measurable.aemeasurable
    unfold Function.uncurry i7BubbleLog
    fun_prop

private theorem i7Bubble_lintegral_n {b s u : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    (hu : 0 < u) :
    (∫⁻ n in Ioo 0 (s / b), ENNReal.ofReal (i7BubbleLog b s u / ((1 + n) * (s - b * n + u)))) =
      ENNReal.ofReal (i7BubbleLog b s u * ((log (1 + s / b) + log (1 + s / u)) / (b + s + u))) := by
  let d := i7BubbleLog b s u
  have hd : 0 ≤ d := i7BubbleLog_nonneg hb hs hu
  have hb₀ : 0 < b := hb.1
  let Y (w : ℝ) := (s - w) / b
  have himg : Y '' Ioo 0 s = Ioo 0 (s / b) := by
    ext n
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨div_pos (sub_pos.mpr hw.2) hb₀, div_lt_div_of_pos_right (by linarith [hw.1]) hb₀⟩
    · rintro ⟨hn₀, hn₁⟩
      refine ⟨s - b * n, ⟨?_, by linarith [mul_pos hb₀ hn₀]⟩, ?_⟩
      · have := (lt_div_iff₀ hb₀).mp hn₁
        linarith
      · dsimp [Y]; field_simp; ring
  have hinj : InjOn Y (Ioo 0 s) := by
    intro w _ w' _ he
    dsimp [Y] at he
    have := (div_left_inj' hb₀.ne').mp he
    linarith
  have hderiv (w : ℝ) (_hw : w ∈ Ioo 0 s) :
      HasDerivWithinAt Y (-(1 / b)) (Ioo 0 s) w := by
    unfold Y
    simpa only [zero_sub, neg_div, Pi.sub_apply, id_eq] using
      (((hasDerivAt_const w s).sub (hasDerivAt_id w)).div_const b).hasDerivWithinAt
  have hfcont : ContinuousOn (fun w : ℝ => d * (1 / ((b + s - w) * (w + u)))) (uIcc 0 s) := by
    apply continuousOn_const.mul
    apply continuousOn_const.div (by fun_prop)
    rw [uIcc_of_le hs.le]
    intro w hw
    exact (mul_pos (by linarith [hw.2]) (by linarith [hw.1])).ne'
  have hfint : IntegrableOn (fun w : ℝ => d * (1 / ((b + s - w) * (w + u)))) (Ioo 0 s) :=
    hfcont.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  calc
    _ = ∫⁻ w in Ioo 0 s, ENNReal.ofReal (d * (1 / ((b + s - w) * (w + u)))) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro w hw
      have hw₀ : 0 < w := hw.1
      have hsw : 0 < s - w := sub_pos.mpr hw.2
      have hy : 0 < Y w := div_pos hsw hb₀
      dsimp only
      rw [abs_neg, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change 1 / b * (d / ((1 + Y w) * (s - b * Y w + u))) = _
      rw [show s - b * Y w = w by dsimp [Y]; field_simp; ring]
      have hden : 0 < b + s - w := by linarith
      dsimp [Y]
      field_simp [hden.ne']
      ring
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hfint, integral_const_mul,
        i7Bubble_integral_rational hb₀ hs hu]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => by
        have h₁ : 0 < b + s - w := by linarith [hw.2]
        have h₂ : 0 < w + u := by linarith [hw.1]
        positivity

/-- The remaining integrand after eliminating the bubble variables at order zero. -/
@[expose] noncomputable def i7BubbleMoment (b s u : ℝ) : ℝ :=
  log (1 + s ^ 2 / ((s + b * (1 - b)) * (1 + u))) / s ^ 2 *
    ((log (1 + s / b) + log (1 + s / u)) / (b + s + u))

theorem i7_lintegral_band {b : ℝ} (hb₀ : 0 < b) (g : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ n in Ioi 0, ∫⁻ s in Ioi (b * n), g n s) =
      ∫⁻ s in Ioi 0, ∫⁻ n in Ioo 0 (s / b), g n s := by
  have hswap : Measurable (Function.uncurry (fun n s =>
      (Ioi (b * n)).indicator (g n) s)) := by
    change Measurable (({z : ℝ × ℝ | b * z.1 < z.2}).indicator (Function.uncurry g))
    exact hg.indicator (measurableSet_lt (by fun_prop) measurable_snd)
  calc
    _ = ∫⁻ n in Ioi 0, ∫⁻ s in Ioi 0,
        (Ioi (b * n)).indicator (g n) s := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro n hn
      dsimp only
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (by
          have hn₀ : 0 < n := hn
          positivity))]
    _ = ∫⁻ s in Ioi 0, ∫⁻ n in Ioi 0,
        (Ioi (b * n)).indicator (g n) s :=
      lintegral_lintegral_swap hswap.aemeasurable
    _ = ∫⁻ s in Ioi 0, ∫⁻ n in Ioo 0 (s / b), g n s := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s _
      dsimp only
      have hind (n : ℝ) : (Ioi (b * n)).indicator (g n) s =
          (Iio (s / b)).indicator (fun n => g n s) n := by
        have h : b * n < s ↔ n < s / b := by rw [lt_div_iff₀ hb₀, mul_comm]
        simp only [indicator, mem_Ioi, mem_Iio, h]
      simp_rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict
        measurableSet_Iio, Iio_inter_Ioi]

private noncomputable def i7BubbleSlice (b n s u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (i7BubbleLog b s u / ((1 + n) * (s - b * n + u)))

private theorem measurable_i7BubbleSlice (b : ℝ) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => i7BubbleSlice b z.1.1 z.1.2 z.2) := by
  unfold i7BubbleSlice i7BubbleLog
  fun_prop

private theorem i7Bubble_shift_b_n {b n : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hn : 0 < n) :
    (∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0, ENNReal.ofReal (i7PhotonMoment 0 a b n l)) =
      ∫⁻ s in Ioi (b * n), ∫⁻ u in Ioi 0, i7BubbleSlice b n s u := by
  rw [i7Bubble_lintegral_for_fixed_b_n hb hn]
  have shift := QED.ThreeLoopD.i3V_lintegral_shift (b * n) (fun w =>
    ∫⁻ u in Ioi 0, ENNReal.ofReal (i7BubbleLog b (w + b * n) u / ((1 + n) * (w + u))))
  refine shift.trans (setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_)
  dsimp only [i7BubbleSlice]
  rw [sub_add_cancel]

private theorem i7Bubble_close_b_s {b s : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) :
    (∫⁻ n in Ioo 0 (s / b), ∫⁻ u in Ioi 0, i7BubbleSlice b n s u) =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (i7BubbleMoment b s u) := by
  have hm : Measurable (Function.uncurry (fun n u => i7BubbleSlice b n s u)) := by
    unfold Function.uncurry i7BubbleSlice i7BubbleLog
    fun_prop
  have he : (∫⁻ n in Ioo 0 (s / b), ∫⁻ u in Ioi 0, i7BubbleSlice b n s u) =
      ∫⁻ u in Ioi 0, ∫⁻ n in Ioo 0 (s / b), i7BubbleSlice b n s u :=
    lintegral_lintegral_swap hm.aemeasurable
  refine he.trans (setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_)
  simpa only [i7BubbleSlice, i7BubbleMoment, i7BubbleLog] using i7Bubble_lintegral_n hb hs hu

private theorem i7Bubble_for_fixed_b {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    (∫⁻ n in Ioi 0, ∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0, ENNReal.ofReal (i7PhotonMoment 0 a b n l)) =
      ∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0, ENNReal.ofReal (i7BubbleMoment b s u) := by
  have hm : Measurable (Function.uncurry (fun n s => ∫⁻ u in Ioi 0, i7BubbleSlice b n s u)) :=
    (measurable_i7BubbleSlice b).lintegral_prod_right'
  calc
    _ = ∫⁻ n in Ioi 0, ∫⁻ s in Ioi (b * n), ∫⁻ u in Ioi 0, i7BubbleSlice b n s u :=
      setLIntegral_congr_fun measurableSet_Ioi fun _ hn => i7Bubble_shift_b_n hb hn
    _ = ∫⁻ s in Ioi 0, ∫⁻ n in Ioo 0 (s / b), ∫⁻ u in Ioi 0, i7BubbleSlice b n s u :=
      i7_lintegral_band hb.1 _ hm
    _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun _ hs => i7Bubble_close_b_s hb hs

private noncomputable def i7PhotonLower (x : I7PhotonCoords) : ℝ≥0∞ :=
  ENNReal.ofReal (i7PhotonMoment 0 x.1 x.2.1 x.2.2.1 x.2.2.2)

private theorem measurable_i7PhotonLower : Measurable i7PhotonLower := by
  unfold i7PhotonLower i7PhotonMoment
  simp only [eq_self, ite_true]
  fun_prop

private theorem i7PhotonLower_prod :
    (∫⁻ x in i7PhotonDom, i7PhotonLower x) =
      ∫⁻ a in Ioi 0, ∫⁻ b in Ioo 0 1, ∫⁻ n in Ioi 0, ∫⁻ l in Ioi 0,
        ENNReal.ofReal (i7PhotonMoment 0 a b n l) := by
  unfold i7PhotonDom
  rw [Measure.volume_eq_prod, setLIntegral_prod _ measurable_i7PhotonLower.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  have h (a : ℝ) : Measurable (fun z : ℝ × ℝ × ℝ => i7PhotonLower (a, z)) :=
    measurable_i7PhotonLower.comp (by fun_prop)
  change (∫⁻ x : ℝ × ℝ × ℝ in Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioi 0), i7PhotonLower (a, x)) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod (fun p => i7PhotonLower (a, p)) (h a).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
  have hm : Measurable (fun z : ℝ × ℝ => i7PhotonLower (a, b, z)) :=
    measurable_i7PhotonLower.comp (by fun_prop)
  change (∫⁻ z : ℝ × ℝ in Ioi 0 ×ˢ Ioi 0, i7PhotonLower (a, b, z)) = _
  rw [Measure.volume_eq_prod, setLIntegral_prod (fun p => i7PhotonLower (a, b, p)) hm.aemeasurable]
  rfl

private theorem i7PhotonLower_swap :
    (∫⁻ a in Ioi 0, ∫⁻ b in Ioo 0 1, ∫⁻ n in Ioi 0, ∫⁻ l in Ioi 0,
        ENNReal.ofReal (i7PhotonMoment 0 a b n l)) =
      ∫⁻ b in Ioo 0 1, ∫⁻ n in Ioi 0, ∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0,
        ENNReal.ofReal (i7PhotonMoment 0 a b n l) := by
  have hm₁ : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      i7PhotonLower (p.1.1.1, p.1.1.2, p.1.2, p.2)) :=
    measurable_i7PhotonLower.comp (by fun_prop)
  have hm₂ : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ∫⁻ l in Ioi 0, i7PhotonLower (p.1.1, p.1.2, p.2, l)) :=
    hm₁.lintegral_prod_right'
  have hb : Measurable (Function.uncurry (fun a b =>
      ∫⁻ n in Ioi 0, ∫⁻ l in Ioi 0, i7PhotonLower (a, b, n, l))) :=
    hm₂.lintegral_prod_right'
  calc
    _ = ∫⁻ b in Ioo 0 1, ∫⁻ a in Ioi 0, ∫⁻ n in Ioi 0, ∫⁻ l in Ioi 0,
        ENNReal.ofReal (i7PhotonMoment 0 a b n l) :=
      lintegral_lintegral_swap hb.aemeasurable
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
      have hc : Measurable (Function.uncurry (fun a n =>
          ∫⁻ l in Ioi 0, i7PhotonLower (a, b, n, l))) :=
        hm₂.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd :
          Measurable (fun p : ℝ × ℝ => ((p.1, b), p.2)))
      exact lintegral_lintegral_swap hc.aemeasurable

/-- At zero regulator only a three-dimensional, nonnegative logarithmic integral remains. -/
theorem setEI7F_at_zero_eq_bubble :
    setEI7F 0 = ((∫⁻ b in Ioo 0 1, ∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0,
      ENNReal.ofReal (i7BubbleMoment b s u)).toReal : ℝ) := by
  rw [setEI7F_at_zero_eq_integral]
  have h0 := iteratedDeriv_i7DotInt (k := 0) (by decide)
  rw [iteratedDeriv_zero, integral_i7_moment_photon (by decide : 0 ≤ 1)] at h0
  rw [h0]
  have hi := integrableOn_i7_moment_photon (by decide : 0 ≤ 1)
  have hm : MeasurableSet i7PhotonDom :=
    measurableSet_Ioi.prod (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioi))
  have hnn : 0 ≤ᵐ[volume.restrict i7PhotonDom]
      (fun x => i7PhotonMoment 0 x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    refine ae_restrict_of_forall_mem hm fun x hx => ?_
    rcases hx with ⟨ha, hb, hn, hl⟩
    change 0 ≤ i7PhotonMoment 0 x.1 x.2.1 x.2.2.1 x.2.2.2
    rw [i7PhotonMoment_zero_eq ha hb hn hl]
    have ha₀ : 0 < x.1 := ha
    have hl₀ : 0 < x.2.2.2 := hl
    have hn₀ : 0 < x.2.2.1 := hn
    have hb₀ : 0 < x.2.1 := hb.1
    exact mul_nonneg (by positivity) (i7BubbleLog_nonneg hb (by positivity) (by positivity))
  have hreal := (ofReal_integral_eq_lintegral_ofReal hi hnn)
  change ENNReal.ofReal _ = ∫⁻ x in i7PhotonDom, i7PhotonLower x at hreal
  rw [i7PhotonLower_prod, i7PhotonLower_swap] at hreal
  have htriple : (∫⁻ b in Ioo 0 1, ∫⁻ n in Ioi 0, ∫⁻ a in Ioi 0, ∫⁻ l in Ioi 0,
      ENNReal.ofReal (i7PhotonMoment 0 a b n l)) =
       ∫⁻ b in Ioo 0 1, ∫⁻ s in Ioi 0, ∫⁻ u in Ioi 0,
         ENNReal.ofReal (i7BubbleMoment b s u) :=
    setLIntegral_congr_fun measurableSet_Ioo fun _ hb => i7Bubble_for_fixed_b hb
  rw [htriple] at hreal
  congr 1
  rw [← hreal, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

end QED.ThreeLoopE
