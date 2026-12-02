/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2Rep

/-!
# Möbius substitution in the inner triangle variable

With `x = v(1 - ξ)` and `r = x²/t`, the substitution
`c = x(1 - w)/(w + r)` gives a logarithmic measure and three elementary
logarithms in `w`.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopD

/-- The lower endpoint in the Möbius variable of the inner triangle integral. -/
@[expose] noncomputable def i5C2TriCut (ξ v : ℝ) : ℝ :=
  let x := v * (1 - ξ)
  let t := (1 - ξ) ^ 2 / ξ
  let μ := i5U ξ v
  (x - μ * (x ^ 2 / t)) / (x + μ)

/-- The shifted triangle logarithm in the Möbius variable. -/
@[expose] noncomputable def i5C2TriLog (t x w : ℝ) : ℝ :=
  let r := x ^ 2 / t
  log t - 4 * log (1 + r) + 3 * log r + log (1 - w) + 3 * log (1 + w / r) - 2 * log w

private noncomputable def i5C2_cOfW (x r w : ℝ) : ℝ := x * (1 - w) / (w + r)

private theorem hasDerivAt_i5C2_cOfW {x r w : ℝ} (h : w + r ≠ 0) :
    HasDerivAt (i5C2_cOfW x r) (-x * (1 + r) / (w + r) ^ 2) w := by
  unfold i5C2_cOfW
  refine ((((hasDerivAt_id' w).const_sub 1).const_mul x).div
    ((hasDerivAt_id' w).add_const r) h).congr_deriv ?_
  ring

private theorem i5C2_cOfW_anti {x r q : ℝ} (hx : 0 < x) (hr : 0 < r) (hq : 0 < q) :
    StrictAntiOn (i5C2_cOfW x r) (Icc q 1) := by
  intro a ha b hb hab
  have ha' : 0 < a := hq.trans_le ha.1
  have hb' : 0 < b := hq.trans_le hb.1
  unfold i5C2_cOfW
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp := mul_pos hx (mul_pos (show 0 < 1 + r by positivity) (sub_pos.mpr hab))
  nlinarith only [hp]

/-- The inner triangle logarithm is integrated against `dw / w`. -/
theorem i5C2_integral_kernelUV {ξ v : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    (∫ c in Ioo 0 (i5U ξ v), i5C2KernelUV ξ v c) =
      let y := 1 - ξ
      let t := y ^ 2 / ξ
      let x := v * y
      y / (2 * i5U ξ v * x) * ∫ w in Ioo (i5C2TriCut ξ v) 1,
        (i5C2AngularPoly t y x (i5C2TriLog t x w) -
          i5C2AngularPoly t x x (i5C2TriLog t x w)) / w := by
  have hξ0 := hξ.1
  have hv0 := hv.1
  set y := 1 - ξ
  have hy : 0 < y := sub_pos.mpr hξ.2
  set t := y ^ 2 / ξ
  have ht : 0 < t := by positivity
  set x := v * y
  have hx : 0 < x := by positivity
  set r := x ^ 2 / t
  have hr : 0 < r := by positivity
  set μ := i5U ξ v
  have hμ : 0 < μ := i5U_pos hξ hv
  set q := i5C2TriCut ξ v
  have hqDef : q = (x - μ * r) / (x + μ) := rfl
  have hm : μ = t / x - x - t := i5U_eq hξ hv.1
  have hxμ : 0 < x + μ := by positivity
  have hnum : x - μ * r = x ^ 2 * (x + t) / t := by
    rw [hm]
    dsimp only [r]
    field_simp
    ring
  have hq0 : 0 < q := by rw [hqDef, hnum]; positivity
  have hq1 : q < 1 := by
    rw [hqDef, div_lt_one hxμ]
    nlinarith [mul_pos hμ hr]
  have hqμ : i5C2_cOfW x r q = μ := by
    have hqr : q + r ≠ 0 := by positivity
    apply (div_eq_iff hqr).2
    rw [hqDef]
    field_simp
    ring
  have hEnd : i5C2_cOfW x r 1 = 0 := by simp [i5C2_cOfW]
  have hc : ContinuousOn (i5C2_cOfW x r) (Icc q 1) := by
    unfold i5C2_cOfW
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    have : 0 < w := hq0.trans_le hw.1
    positivity
  have hant := i5C2_cOfW_anti hx hr hq0
  have himg := hc.image_Ioo_of_strictAntiOn hq1.le hant
  rw [hEnd, hqμ] at himg
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun w hw => (hasDerivAt_i5C2_cOfW (by positivity [hq0.trans hw.1])).hasDerivWithinAt)
    (hant.injOn.mono Ioo_subset_Icc_self)]
  change _ = y / (2 * μ * x) * ∫ w in Ioo q 1,
    (i5C2AngularPoly t y x (i5C2TriLog t x w) -
      i5C2AngularPoly t x x (i5C2TriLog t x w)) / w
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro w hw
  have hw0 : 0 < w := hq0.trans hw.1
  have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
  have hwr : 0 < w + r := by positivity
  have hr1 : 0 < 1 + r := by positivity
  set c := i5C2_cOfW x r w
  have hep : 0 < c := by unfold c i5C2_cOfW; positivity
  have E : (c + x) * (t / x - c) / t = (1 + r) ^ 2 * w / (w + r) ^ 2 := by
    have hrt : r * t = x ^ 2 := by unfold r; field_simp
    unfold c i5C2_cOfW
    clear_value t x r
    field_simp
    linear_combination (1 - w) * (1 + r) * hrt
  have hj : (y / ξ) * (1 / v ^ 2 + ξ) = y * (1 + r) * t / x ^ 2 := by
    dsimp only [r, t, x]
    field_simp
  have hL : log c - 2 * log ((c + x) * (t / x - c) / t) + log (t / x) =
      i5C2TriLog t x w := by
    rw [E]
    unfold c i5C2_cOfW i5C2TriLog
    change log (x * (1 - w) / (w + r)) - 2 * log ((1 + r) ^ 2 * w / (w + r) ^ 2) + log (t / x) =
      log t - 4 * log (1 + r) + 3 * log r + log (1 - w) + 3 * log (1 + w / r) - 2 * log w
    have hR : 1 + w / r = (w + r) / r := by field_simp; ring
    rw [hR]
    repeat' rw [log_div (by positivity) (by positivity)]
    repeat' rw [log_mul (by positivity) (by positivity)]
    repeat' rw [log_pow]
    ring
  let U := (c + x) * (t / x - c) / t
  change |-x * (1 + r) / (w + r) ^ 2| *
      ((y / ξ * (1 / v ^ 2 + ξ)) / (2 * t * μ * U) *
        (i5C2AngularPoly t y x (log c - 2 * log U + log (t / x)) -
          i5C2AngularPoly t x x (log c - 2 * log U + log (t / x)))) = _
  rw [show -x * (1 + r) / (w + r) ^ 2 = -(x * (1 + r) / (w + r) ^ 2) by ring, abs_neg,
    abs_of_pos (by positivity : 0 < x * (1 + r) / (w + r) ^ 2), hL, hj, show U = _ from E]
  field_simp

end QED.ThreeLoopD
