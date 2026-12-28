/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The function of a triangle

`tri R Q` is the integral of a triangle of lines without mass in four dimensions, as an integral
over two parameters. `R` and `Q` are the squares of two sides, the third side is `1`.

* `lintegral_Ioo_deriv`: the integral of a derivative that is not negative;
* `lintegral_cut`: the order of integration in a region between two lines;
* `tri_inv`: the inversion;
* `tri_eq`: **the triangle as an integral over one variable**, for `R = r ^ 2 < 1`.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.LoopD.Wheel

/-- The function of a triangle. -/
noncomputable def tri (R Q : ℝ) : ENNReal :=
  ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ),
    ENNReal.ofReal (1 / ((a * b + a + b) * (b + R * a + Q)))

/-- The integral of a derivative that is not negative. -/
theorem lintegral_Ioo_deriv {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  have hi : IntegrableOn f (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc hd h0
  have hI : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hI,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioo_subset_Ioc_self)]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall h0)

/-- The order of integration in the region `k * a < E`. -/
theorem lintegral_cut {k : ℝ} (hk : 0 < k) {f : ℝ → ℝ → ENNReal}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), f a b =
      ∫⁻ E in Ioi (0 : ℝ), ∫⁻ a in Ioo 0 (E / k), f a (E - k * a) := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < p.2 - k * p.1} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hg : Measurable (Function.uncurry fun a E : ℝ =>
      (Ioi (0 : ℝ)).indicator (f a) (E - k * a)) := by
    have h : Measurable fun p : ℝ × ℝ => f p.1 (p.2 - k * p.1) :=
      hf.comp (f := fun p : ℝ × ℝ => (p.1, p.2 - k * p.1)) (by fun_prop)
    exact h.indicator hS
  calc ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), f a b
      = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ E, (Ioi (0 : ℝ)).indicator (f a) (E - k * a) := by
        refine lintegral_congr fun a => ?_
        rw [lintegral_sub_right_eq_self (fun E => (Ioi (0 : ℝ)).indicator (f a) E) (k * a),
          lintegral_indicator measurableSet_Ioi]
    _ = ∫⁻ E, ∫⁻ a in Ioi (0 : ℝ), (Ioi (0 : ℝ)).indicator (f a) (E - k * a) :=
        lintegral_lintegral_swap hg.aemeasurable
    _ = ∫⁻ E, (Ioi (0 : ℝ)).indicator
          (fun E => ∫⁻ a in Ioo 0 (E / k), f a (E - k * a)) E := by
        refine lintegral_congr fun E => ?_
        rw [← lintegral_indicator measurableSet_Ioi]
        by_cases hE : 0 < E
        · rw [indicator_of_mem (mem_Ioi.2 hE), ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun a => ?_
          have e : a < E / k ↔ 0 < E - k * a := by
            rw [lt_div_iff₀ hk, sub_pos, mul_comm]
          by_cases h1 : 0 < a <;> by_cases h2 : 0 < E - k * a <;>
            simp [indicator, e, h1, h2]
        · rw [indicator_of_notMem (by simpa using hE)]
          rw [lintegral_eq_zero_iff' (by
            refine (Measurable.indicator ?_ measurableSet_Ioi).aemeasurable
            exact hg.comp (f := fun a : ℝ => (a, E)) (by fun_prop))]
          refine Filter.Eventually.of_forall fun a => ?_
          by_cases h1 : 0 < a
          · have h2 : ¬ 0 < E - k * a := by nlinarith [mul_pos hk h1]
            simp [indicator, h2]
          · simp [indicator, h1]
    _ = _ := lintegral_indicator measurableSet_Ioi _

/-- **The inversion.** -/
theorem tri_inv {R Q : ℝ} (hR : 0 < R) (hQ : 0 ≤ Q) :
    tri R Q = ENNReal.ofReal (1 / R) * tri (1 / R) (Q / R) := by
  unfold tri
  rw [lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    unfold Function.uncurry
    fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun b hb => ?_
  have ha : 0 < a := ha
  have hb : 0 < b := hb
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : 0 < b + 1 / R * a + Q / R := by positivity
  have h2 : 0 < a + R * b + Q := by positivity
  field_simp
  ring

/-- The variable of the outer integral, as a function of `s`. -/
theorem image_side {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (fun s : ℝ => r / s - r ^ 2 - 1 + r * s) '' Ioo 0 r = Ioi 0 := by
  ext E
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    have h2 : r * s < 1 := by nlinarith
    have e : r / s - r ^ 2 - 1 + r * s = (r - s) * (1 - r * s) / s := by
      field_simp
      ring
    change 0 < r / s - r ^ 2 - 1 + r * s
    rw [e]
    exact div_pos (mul_pos (by linarith) (by linarith)) h0
  · intro hE
    have hE : 0 < E := hE
    obtain ⟨k, hk⟩ : ∃ k, k = (E + 1 + r ^ 2) / r := ⟨_, rfl⟩
    have hkr : k * r = E + 1 + r ^ 2 := by rw [hk]; field_simp
    have hk2 : 2 < k := by
      rw [hk, lt_div_iff₀ hr]
      nlinarith [sq_nonneg (r - 1)]
    have hq : 0 ≤ k ^ 2 - 4 := by nlinarith
    have hs := Real.sq_sqrt hq
    have hlt : √(k ^ 2 - 4) < k := by
      rw [Real.sqrt_lt' (by linarith)]
      linarith
    have hgt : k - 2 * r < √(k ^ 2 - 4) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    refine ⟨(k - √(k ^ 2 - 4)) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have h0 : 0 < k - √(k ^ 2 - 4) := by linarith
    have hinv : 1 / ((k - √(k ^ 2 - 4)) / 2) = (k + √(k ^ 2 - 4)) / 2 := by
      rw [div_eq_iff (by linarith)]
      nlinarith
    change r / ((k - √(k ^ 2 - 4)) / 2) - r ^ 2 - 1 + r * ((k - √(k ^ 2 - 4)) / 2) = E
    rw [div_eq_mul_one_div r, hinv]
    linarith

/-- The inner integral of `tri_eq`. -/
theorem lintegral_side {r s : ℝ} (hs : 0 < s) (hsr : s < r) (hr1 : r < 1) :
    ∫⁻ a in Ioo 0 ((r - s) * (1 - r * s) / s / r ^ 2),
      ENNReal.ofReal (1 / (r ^ 2 * (1 / (r * s) - 1 - a) * (a + (1 - s / r)))) =
        ENNReal.ofReal (-2 * Real.log s * s / (r * (1 - s ^ 2))) := by
  have hr : 0 < r := hs.trans hsr
  have hrs : r * s < 1 := by nlinarith
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = 1 / (r * s) - 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 - s / r := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA, sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  have hB0 : 0 < B := by
    rw [hB, sub_pos, div_lt_one hr]
    exact hsr
  have hB1 : 1 - B = s / r := by rw [hB]; ring
  have hA1 : A + 1 = 1 / (r * s) := by rw [hA]; ring
  have hAB : (r - s) * (1 - r * s) / s / r ^ 2 = A * B := by
    rw [hA, hB]
    field_simp
  have hsum : r ^ 2 * (A + B) = r * (1 - s ^ 2) / s := by
    rw [hA, hB]
    field_simp
    ring
  have hlt : A * B < A := by
    have : 0 < s / r := by positivity
    nlinarith
  have hpos : 0 < r ^ 2 * (A + B) := by positivity
  rw [hAB, ← hA, ← hB]
  rw [lintegral_Ioo_deriv
    (F := fun a => (Real.log (a + B) - Real.log (A - a)) / (r ^ 2 * (A + B))) (by positivity)]
  · congr 1
    have e1 : A * B + B = B * (1 / (r * s)) := by rw [← hA1]; ring
    have e2 : A - A * B = A * (s / r) := by rw [← hB1]; ring
    simp only [zero_add, sub_zero]
    rw [e1, e2, Real.log_mul hB0.ne' (by positivity), Real.log_mul hA0.ne' (by positivity),
      Real.log_div one_ne_zero (by positivity), Real.log_mul hr.ne' hs.ne',
      Real.log_div hs.ne' hr.ne', Real.log_one, hsum]
    field_simp
    ring
  · refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
    · exact ContinuousOn.log (by fun_prop) fun a ha => by linarith [ha.1]
    · exact ContinuousOn.log (by fun_prop) fun a ha => by linarith [ha.2]
  · intro a ha
    have h1 : 0 < a + B := by linarith [ha.1]
    have h2 : 0 < A - a := by linarith [ha.2]
    have h := ((((hasDerivAt_id a).add_const B).log h1.ne').sub
      (((hasDerivAt_id a).const_sub A).log h2.ne')).div_const (r ^ 2 * (A + B))
    refine h.congr_deriv ?_
    simp only [id]
    have h3 : 0 < A + B := by positivity
    field_simp
    ring
  · intro a ha
    have h1 : 0 < a + B := by linarith [ha.1]
    have h2 : 0 < A - a := by linarith [ha.2]
    positivity

/-- **The triangle as an integral over one variable.** -/
theorem tri_eq {r c : ℝ} (hr : 0 < r) (hr1 : r < 1) (hc : |c| < 1) :
    tri (r ^ 2) (1 - 2 * r * c + r ^ 2) = ENNReal.ofReal (1 / r) *
      ∫⁻ s in Ioo 0 r, ENNReal.ofReal (-2 * Real.log s / (1 - 2 * s * c + s ^ 2)) := by
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  unfold tri
  rw [lintegral_cut (k := r ^ 2) (by positivity) (by unfold Function.uncurry; fun_prop),
    ← image_side hr hr1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (f' := fun s => -(r * (1 - s ^ 2) / s ^ 2)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    obtain ⟨hs0, hsr⟩ := hs
    have hs1 : s < 1 := hsr.trans hr1
    have hs2 : 0 < 1 - s ^ 2 := by nlinarith
    have hrs : r * s < 1 := by nlinarith
    have hD : 0 < 1 - 2 * s * c + s ^ 2 := by nlinarith [sq_nonneg (s - 1)]
    have hE : r / s - r ^ 2 - 1 + r * s = (r - s) * (1 - r * s) / s := by
      field_simp
      ring
    have hl : 0 < -Real.log s := by linarith [Real.log_neg hs0 hs1]
    have hin : ∫⁻ a in Ioo 0 ((r - s) * (1 - r * s) / s / r ^ 2),
        ENNReal.ofReal (1 / ((a * ((r - s) * (1 - r * s) / s - r ^ 2 * a) + a +
          ((r - s) * (1 - r * s) / s - r ^ 2 * a)) *
          ((r - s) * (1 - r * s) / s - r ^ 2 * a + r ^ 2 * a + (1 - 2 * r * c + r ^ 2)))) =
        ENNReal.ofReal (s / (r * (1 - 2 * s * c + s ^ 2))) *
          ENNReal.ofReal (-2 * Real.log s * s / (r * (1 - s ^ 2))) := by
      rw [← lintegral_side hs0 hsr hr1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun a _ => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e1 : a * ((r - s) * (1 - r * s) / s - r ^ 2 * a) + a +
          ((r - s) * (1 - r * s) / s - r ^ 2 * a) =
          r ^ 2 * (1 / (r * s) - 1 - a) * (a + (1 - s / r)) := by
        field_simp
        ring
      have e2 : (r - s) * (1 - r * s) / s - r ^ 2 * a + r ^ 2 * a + (1 - 2 * r * c + r ^ 2) =
          r * (1 - 2 * s * c + s ^ 2) / s := by
        field_simp
        ring
      rw [e1, e2, ← one_div_mul_one_div, one_div_div, mul_comm]
    simp only [hE]
    rw [hin, abs_neg, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · intro s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have h := ((((hasDerivAt_inv hs0).const_mul r).sub_const (r ^ 2)).sub_const 1).add
      ((hasDerivAt_id s).const_mul r)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    field_simp
    ring
  · intro s hs t ht h
    have hs0 : 0 < s := hs.1
    have ht0 : 0 < t := ht.1
    have hst : s * t < 1 := by nlinarith [hs.2, ht.2]
    have h' : r / s - r ^ 2 - 1 + r * s = r / t - r ^ 2 - 1 + r * t := h
    have h2 : r * ((t - s) * (1 - s * t)) = 0 := by
      have h3 : r / s + r * s - (r / t + r * t) = 0 := by linarith
      field_simp at h3
      nlinarith
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hr.ne') with h4 | h4 <;> linarith

end QED.FourLoop.LoopD.Wheel

end
