/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7Bubble
import QED.Polylog.ExtraIntegrals
import QED.Polylog.Reflection

/-!
# Logarithmic bubble fiber of the dotted I7

After the photon integration and the bubble changes of variables, the
logarithmic moment depends on the inner variable w through the polynomial
(b+s-w)(w+u). Both fiber integrals are finite at their endpoints.
-/

public section

open MeasureTheory Set Real QED.Polylog
open scoped Interval

namespace QED.ThreeLoopE

/-- The antiderivative of log(v(1-v))/(v(1-v)) on the open unit interval. -/
@[expose] noncomputable def i7BubbleJ (v : ℝ) : ℝ :=
  (log v ^ 2 - log (1 - v) ^ 2) / 2 - Li₂ v + Li₂ (1 - v)

private theorem hasDerivAt_i7BubbleJ {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i7BubbleJ (log (v * (1 - v)) / (v * (1 - v))) v := by
  have hv0 := hv.1
  have hv1 := sub_pos.mpr hv.2
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) v :=
    (hasDerivAt_id' v).const_sub 1
  have hlog := hasDerivAt_log hv0.ne'
  have hlog₁ := hsub.log hv1.ne'
  have hLi := hasDerivAt_Li₂' hv
  have hLi₁ := (hasDerivAt_Li₂' (show 1 - v ∈ Ioo (0 : ℝ) 1 from
    ⟨hv1, by linarith⟩)).comp v hsub
  have hh := ((((hlog.pow 2).sub (hlog₁.pow 2)).div_const 2).sub hLi).add hLi₁
  refine hh.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_sub_cancel]
  rw [log_mul hv0.ne' hv1.ne']
  field_simp [hv0.ne', hv1.ne']
  ring

private theorem i7_logFiber_pos {b s u w : ℝ} (hb : 0 < b) (hu : 0 < u) (hw : w ∈ Icc 0 s) :
    0 < b + s - w ∧ 0 < w + u :=
  ⟨by linarith [hw.2], by linarith [hw.1]⟩

/-- Exact logarithmic integral in the final bubble variable. -/
theorem integral_i7Bubble_logFiber {b s u : ℝ} (hb : 0 < b) (hs : 0 < s) (hu : 0 < u) :
    let D := b + s + u
    let P (w : ℝ) := (b + s - w) * (w + u)
    (∫ w in Ioo 0 s, log (P w) / P w) =
      2 * log D * ((log (1 + s / b) + log (1 + s / u)) / D) +
        (i7BubbleJ ((s + u) / D) - i7BubbleJ (u / D)) / D := by
  dsimp only
  let D := b + s + u
  let P (w : ℝ) := (b + s - w) * (w + u)
  let v (w : ℝ) := (w + u) / D
  have hD : 0 < D := by dsimp only [D]; positivity
  have hv (w : ℝ) (hw : w ∈ uIcc 0 s) : v w ∈ Ioo (0 : ℝ) 1 := by
    rw [uIcc_of_le hs.le] at hw
    obtain ⟨hb', hu'⟩ := i7_logFiber_pos hb hu hw
    exact ⟨div_pos hu' hD, (div_lt_one hD).mpr (by dsimp only [D]; linarith [hw.2])⟩
  have hpos (w : ℝ) (hw : w ∈ uIcc 0 s) : 0 < P w := by
    rw [uIcc_of_le hs.le] at hw
    obtain ⟨hb', hu'⟩ := i7_logFiber_pos hb hu hw
    exact mul_pos hb' hu'
  let g (w : ℝ) := log (v w * (1 - v w)) / P w
  have hg : ContinuousOn g (uIcc 0 s) := by
    have hvC : Continuous v := by unfold v; fun_prop
    have hP : Continuous P := by unfold P; fun_prop
    refine (((hvC.mul (continuous_const.sub hvC)).continuousOn.log ?_).div hP.continuousOn ?_)
    · exact fun w hw => (mul_pos (hv w hw).1 (sub_pos.mpr (hv w hw).2)).ne'
    · exact fun w hw => (hpos w hw).ne'
  have hgd (w : ℝ) (hw : w ∈ uIcc 0 s) :
      HasDerivAt (fun w => i7BubbleJ (v w) / D) (g w) w := by
    have hvd : HasDerivAt v (1 / D) w :=
      ((hasDerivAt_id' w).add_const u).div_const D
    refine (((hasDerivAt_i7BubbleJ (hv w hw)).comp w hvd).div_const D).congr_deriv ?_
    have he : v w * (1 - v w) = P w / D ^ 2 := by
      unfold v P D
      field_simp
      ring
    simp only [g, he]
    field_simp [(hpos w hw).ne']
  have hgint : IntegrableOn g (Ioo 0 s) := hg.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  have hconst : ContinuousOn (fun w : ℝ => 2 * log D * (1 / P w)) (uIcc 0 s) := by
    have hP : Continuous P := by unfold P; fun_prop
    exact continuousOn_const.mul (continuousOn_const.div hP.continuousOn
      fun w hw => (hpos w hw).ne')
  have hci : IntegrableOn (fun w : ℝ => 2 * log D * (1 / P w)) (Ioo 0 s) :=
    hconst.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  have hLog (w : ℝ) (hw : w ∈ Ioo 0 s) :
      log (P w) / P w = 2 * log D * (1 / P w) + g w := by
    have hw' : w ∈ uIcc 0 s := uIcc_of_le hs.le ▸ Ioo_subset_Icc_self hw
    have he : P w = D ^ 2 * (v w * (1 - v w)) := by
      unfold P v D
      field_simp
      ring
    have he' : log (P w) = 2 * log D + log (v w * (1 - v w)) := by
      conv_lhs => rw [he]
      rw [log_mul (by positivity) (mul_pos (hv w hw').1 (sub_pos.mpr (hv w hw').2)).ne',
        log_pow]
      norm_num
    rw [he']
    unfold g
    ring
  change (∫ w in Ioo 0 s, log (P w) / P w) = _
  rw [setIntegral_congr_fun measurableSet_Ioo hLog, integral_add hci hgint, integral_const_mul]
  have hvintegral : (∫ w in Ioo 0 s, g w) = (i7BubbleJ (v s) - i7BubbleJ (v 0)) / D := by
    rw [setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) s =ᵐ[volume] Ioc 0 s),
      ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hgd hg.intervalIntegrable, sub_div]
  unfold P v D at *
  rw [i7Bubble_integral_rational hb hs hu, hvintegral, zero_add]

/-- The regulator logarithm in the reduced bubble variables. -/
@[expose] noncomputable def i7BubbleH (b s u w : ℝ) : ℝ :=
  2 * log s - 2 * log b - log u - 4 * log (1 + u) +
    2 * log ((b + s - w) * (w + u))

/-- The derivative density with the reciprocal fiber factor removed. -/
@[expose] noncomputable def i7BubbleNumerator (b s u w : ℝ) : ℝ :=
  let q := s ^ 2 / ((s + b * (1 - b)) * (1 + u) + s ^ 2)
  (-(i7BubbleH b s u w * log (1 - q)) + Li₂ q + log q * log (1 - q) -
    2 * log (1 - q) ^ 2) / s ^ 2

/-- The inhomogeneous first moment in three variables. -/
@[expose] noncomputable def i7BubbleFirstMoment (b s u : ℝ) : ℝ :=
  let q := s ^ 2 / ((s + b * (1 - b)) * (1 + u) + s ^ 2)
  let L := -log (1 - q)
  let H₀ := 2 * log s - 2 * log b - log u - 4 * log (1 + u)
  let D := b + s + u
  let I₀ := (log (1 + s / b) + log (1 + s / u)) / D
  let Ilog := 2 * log D * I₀ + (i7BubbleJ ((s + u) / D) - i7BubbleJ (u / D)) / D
  ((H₀ * L + Li₂ q + log q * log (1 - q) - 2 * L ^ 2) * I₀ + 2 * L * Ilog) / s ^ 2

/-- The first moment's bubble fiber is integrable and has the displayed closed form. -/
theorem integral_i7BubbleFirstMoment {b s u : ℝ} (hb : 0 < b) (hs : 0 < s) (hu : 0 < u) :
    IntegrableOn (fun w => i7BubbleNumerator b s u w / ((b + s - w) * (w + u))) (Ioo 0 s) ∧
      (∫ w in Ioo 0 s, i7BubbleNumerator b s u w / ((b + s - w) * (w + u))) =
        i7BubbleFirstMoment b s u := by
  let q := s ^ 2 / ((s + b * (1 - b)) * (1 + u) + s ^ 2)
  let L := -log (1 - q)
  let H₀ := 2 * log s - 2 * log b - log u - 4 * log (1 + u)
  let A := H₀ * L + Li₂ q + log q * log (1 - q) - 2 * L ^ 2
  let P (w : ℝ) := (b + s - w) * (w + u)
  have hc : Continuous P := by unfold P; fun_prop
  have hp (w : ℝ) (hw : w ∈ uIcc 0 s) : 0 < P w := by
    rw [uIcc_of_le hs.le] at hw
    obtain ⟨hb', hu'⟩ := i7_logFiber_pos hb hu hw
    exact mul_pos hb' hu'
  have hc₀ : ContinuousOn (fun w : ℝ => 1 / P w) (uIcc 0 s) :=
    continuousOn_const.div hc.continuousOn (fun w hw => (hp w hw).ne')
  have hc₁ : ContinuousOn (fun w : ℝ => log (P w) / P w) (uIcc 0 s) :=
    (hc.continuousOn.log (fun w hw => (hp w hw).ne')).div hc.continuousOn
      (fun w hw => (hp w hw).ne')
  have hi₀ : IntegrableOn (fun w : ℝ => 1 / P w) (Ioo 0 s) :=
    hc₀.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  have hi₁ : IntegrableOn (fun w : ℝ => log (P w) / P w) (Ioo 0 s) :=
    hc₁.intervalIntegrable.1.mono_set Ioo_subset_Ioc_self
  have he (w : ℝ) : i7BubbleNumerator b s u w / P w =
      (A * (1 / P w) + 2 * L * (log (P w) / P w)) / s ^ 2 := by
    unfold i7BubbleNumerator i7BubbleH A H₀ L q P
    dsimp only
    ring
  change IntegrableOn (fun w => i7BubbleNumerator b s u w / P w) _ ∧
    (∫ w in Ioo 0 s, i7BubbleNumerator b s u w / P w) = _
  simp_rw [he]
  refine ⟨((hi₀.const_mul A).add (hi₁.const_mul (2 * L))).div_const _, ?_⟩
  rw [integral_div, integral_add (hi₀.const_mul A) (hi₁.const_mul (2 * L)),
    integral_const_mul, integral_const_mul]
  unfold P
  rw [i7Bubble_integral_rational hb hs hu, integral_i7Bubble_logFiber hb hs hu]
  rfl

/-- Algebraic relation between the photon derivative and its bubble coordinates. -/
theorem i7PhotonMoment_one_eq_bubble {a b n l : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hl : 0 < l) :
    let r := a + l
    let C := 1 + n
    let w := C * (a * l / r)
    let u := C * (a ^ 2 / r)
    let s := w + b * n
    i7PhotonMoment 1 a b n l = (a / r ^ 2) * i7BubbleNumerator b s u w := by
  dsimp only
  let r := a + l
  let C := 1 + n
  let w := C * (a * l / r)
  let u := C * (a ^ 2 / r)
  let s := w + b * n
  have hr : 0 < r := by dsimp only [r]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hw : 0 < w := by dsimp only [w]; positivity
  have hu : 0 < u := by dsimp only [u]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  have hbC : b + s - w = b * C := by unfold s C; ring
  have hW : (w + u) ^ 2 = r * C * u := by
    unfold w u r
    field_simp
    ring
  have hlog : 2 * log (w + u) = log r + log C + log u := by
    have hh := congrArg log hW
    rw [log_pow, log_mul (by positivity) hu.ne', log_mul hr.ne' hC.ne'] at hh
    exact_mod_cast hh
  have hH : i7BubbleH b s u w = log r + 3 * log C + log (s ^ 2) - 4 * log (1 + u) := by
    unfold i7BubbleH
    rw [hbC, show log (b * C * (w + u)) = log b + log C + log (w + u) by
      rw [log_mul (mul_pos hb hC).ne' (add_pos hw hu).ne', log_mul hb.ne' hC.ne'], log_pow]
    push_cast
    linarith
  let V := s + b * (1 - b)
  let q := s ^ 2 / (V * (1 + u) + s ^ 2)
  have hq : s ^ 2 / ((1 + u) * V + s ^ 2) = q := by dsimp only [q]; rw [mul_comm (1 + u) V]
  unfold i7PhotonMoment i7BubbleNumerator
  simp only [Nat.one_ne_zero, ite_false]
  change a / (r ^ 2 * s ^ 2) *
      (-( (log r + 3 * log C + log (s ^ 2) - 4 * log (1 + u)) *
          log (1 - s ^ 2 / ((1 + u) * V + s ^ 2))) +
        Li₂ (s ^ 2 / ((1 + u) * V + s ^ 2)) +
        log (s ^ 2 / ((1 + u) * V + s ^ 2)) * log (1 - s ^ 2 / ((1 + u) * V + s ^ 2)) -
        2 * log (1 - s ^ 2 / ((1 + u) * V + s ^ 2)) ^ 2) = _
  rw [hq, ← hH]
  change a / (r ^ 2 * s ^ 2) * _ = a / r ^ 2 * (_ / s ^ 2)
  rw [div_mul_eq_mul_div, div_mul_div_comm]

end QED.ThreeLoopE
