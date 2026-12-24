/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartSwap
public import QED.Polylog.MovingWordInf
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import QED.Polylog.MovingWordConst

/-!
# Finite parts from primitives, and a check of the swap rule

`hasFP_of_primitive` evaluates a finite part from a primitive of `f x / x` with logarithmic
expansions at `0` and at `∞`. This is the version of `mword_integral_of_primitive` for functions
that need not be integrable.

The check: for `F x y = y / ((x + y) * (1 + y))` the iterated finite part is `π ^ 2 / 6` for `x`
first and `π ^ 2 / 3` for `y` first. It fixes the sign in `SwapDecomp.swap`.
-/

@[expose] public section

open MeasureTheory Set Polynomial Real Filter Topology
open QED.ThreeLoopE

namespace QED.Polylog

theorem mwordReg_poly_log (l : Filter ℝ) (q : ℝ[X]) :
    MwordReg l (fun x => q.eval (log x)) (q.coeff 0) :=
  ⟨q, rfl, fun n => by simpa using tendsto_const_nhds⟩

private theorem fp_primitive_half {Φ φ T : ℝ → ℝ} {q : ℝ[X]} {X : ℝ}
    (hΦ : ∀ s, HasDerivAt Φ (φ s) s) (hi : Integrable fun s => φ s - T s)
    (hT : ∀ᵐ s : ℝ, s ∈ uIoc 0 X → T s = (derivative q).eval s) :
    ∫ s in (0)..X, (φ s - T s) = (Φ X - q.eval X) - (Φ 0 - q.eval 0) := by
  have e : ∀ᵐ s : ℝ, s ∈ uIoc 0 X → φ s - T s = φ s - (derivative q).eval s :=
    hT.mono fun s h hs => by rw [h hs]
  rw [intervalIntegral.integral_congr_ae e]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hΦ s).sub (q.hasDerivAt s)) ?_
  exact (hi.intervalIntegrable (a := 0) (b := X)).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 e)

/-- **Finite part from a primitive.** -/
theorem hasFP_of_primitive {F f : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x, 0 < x → HasDerivAt F (f x / x) x) (hf : FPable f)
    (h0 : MwordReg (𝓝[>] 0) F a) (h1 : MwordReg atTop F b) : HasFP f (b - a) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨P, Q, hi, hv⟩ := hasFP_iff.1 hc
  have hΦ (s : ℝ) : HasDerivAt (fun s => F (exp s)) (f (exp s)) s := by
    have h := (hF _ (exp_pos s)).comp s (Real.hasDerivAt_exp s)
    rwa [div_mul_cancel₀ _ (exp_pos s).ne'] at h
  have hq (q : ℝ[X]) : (mwordPrim q).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, mwordPrim_coeff_zero]
  have e1 : F 1 + ∫ s in Ioi 0, (f (exp s) - logTailR P Q s) = b := by
    refine (h1.sub (mwordReg_poly_log atTop (mwordPrim Q))).eq_of_tendsto_atTop ?_ |>.trans
      (by simp)
    refine ((intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
      tendsto_log_atTop).const_add (F 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have h := fp_primitive_half (q := mwordPrim Q) (X := log x) hΦ hi (.of_forall fun s hs => by
      rw [uIoc_of_le (log_nonneg hx)] at hs
      rw [mwordPrim_derivative, logTailR, ite_eq_right (not_lt.2 hs.1.le)])
    rw [h, exp_log (one_pos.trans_le hx), exp_zero, hq]
    ring
  have e0 : F 1 - ∫ s in Iic 0, (f (exp s) - logTailR P Q s) = a := by
    refine (h0.sub (mwordReg_poly_log _ (mwordPrim P))).eq_of_tendsto_zero ?_ |>.trans
      (by simp)
    refine ((intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn
      tendsto_log_nhdsGT_zero).const_sub (F 1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    have h := fp_primitive_half (q := mwordPrim P) (X := log x) hΦ hi <|
      (Measure.ae_ne volume (0 : ℝ)).mono fun s hs0 hs => by
        rw [uIoc_of_ge (log_neg hx.1 hx.2).le] at hs
        rw [mwordPrim_derivative, logTailR, ite_eq_left (lt_of_le_of_ne hs.2 hs0)]
    rw [intervalIntegral.integral_symm, h, exp_log hx.1, exp_zero, hq]
    ring
  have h := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi
  rw [compl_Iic] at h
  have : b - a = c := by rw [← hv, ← h, ← e0, ← e1]; ring
  rwa [this]

/-! ### The check of the sign -/

theorem classE_inv_one_add : ClassE fun v => 1 / (1 + v) := by
  refine ⟨ContinuousOn.aestronglyMeasurable_dlog fun v hv => ?_, 1, one_pos, 1, 1, 0, ?_, ?_⟩
  · have : 1 + v ≠ 0 := by linarith [mem_Ioi.1 hv]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · intro v hv _
    rw [eval_one, rpow_one, one_mul, show 1 / (1 + v) - 1 = -(v / (1 + v)) by field_simp; ring,
      abs_neg, abs_of_pos (by positivity)]
    exact div_le_self hv.le (by linarith)
  · intro v hv
    have hv0 : 0 < v := one_pos.trans_le hv
    rw [eval_zero, sub_zero, abs_of_pos (by positivity), rpow_neg_one, one_mul, ← one_div]
    exact one_div_le_one_div_of_le hv0 (by linarith)

/-- `FP (log v / (1 + v)) = π² / 6`. -/
theorem hasFP_log_div_one_add : HasFP (fun v => log v * (1 / (1 + v))) (π ^ 2 / 6) := by
  have h0 : ∀ r ∈ [(0 : ℝ), 0], 0 ≤ r := by simp
  have h1 : ∀ r ∈ [(1 : ℝ), 0], 0 ≤ r := by simp
  have hE : ClassE fun v => log v * (1 / (1 + v)) := by
    simpa only [pow_one] using (classE_log_pow 1).mul classE_inv_one_add
  have h := hasFP_of_primitive (F := fun v => mword [0, 0] v - mword [1, 0] v)
    (fun v hv => ?_) hE.fpable ((mword_reg_zero h0).sub (mword_reg_zero h1))
    ((mword_reg_atTop h0).sub (mword_reg_atTop h1))
  · rw [mwordInf_c10, mwordInf_zeros (by simp [MwordZeros]) (by simp)] at h
    simpa using h
  · refine ((mword_hasDerivAt h0 hv).sub (mword_hasDerivAt h1 hv)).congr_deriv ?_
    have hl : mword [0] v = log v := by rw [mword, mwordK_of_zeros (by simp [MwordZeros])]; simp
    have : 1 + v ≠ 0 := by positivity
    rw [hl]
    field_simp
    ring

private theorem fp_example_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y ≤ ((x + y) * (1 + y)) ^ 2 ∧ x * y ^ 3 ≤ ((x + y) * (1 + y)) ^ 2 := by
  have h : x * y ≤ (x + y) ^ 2 := by nlinarith [mul_pos hx hy, sq_nonneg (x - y)]
  constructor
  · calc x * y = x * y * 1 := (mul_one _).symm
      _ ≤ (x + y) ^ 2 * (1 + y) ^ 2 := mul_le_mul h (by nlinarith) zero_le_one (by positivity)
      _ = _ := by ring
  · calc x * y ^ 3 = x * y * y ^ 2 := by ring
      _ ≤ (x + y) ^ 2 * (1 + y) ^ 2 := mul_le_mul h (by nlinarith) (by positivity) (by positivity)
      _ = _ := by ring

/-- The example satisfies the hypothesis of the swap rule, with one corner term. -/
theorem swapDecomp_example :
    SwapDecomp 0 (fun x y => y / ((x + y) * (1 + y))) fun _ v => 1 / (1 + v) := by
  let b : ℝ → ℝ := fun y => if y < 1 then -(y / (1 + y)) else 1 / (1 + y)
  let R : ℝ → ℝ → ℝ := fun x y => y / ((x + y) * (1 + y)) -
    cornerTerm 0 (fun v => 1 / (1 + v)) x y - logTail 1 0 x * b y
  have hbm : Measurable b := Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
  have hb : ClassE b := by
    refine ⟨hbm.aestronglyMeasurable, 1, one_pos, 1, 0, 0, fun y hy hy1 => ?_, fun y hy1 => ?_⟩
    · rw [eval_zero, sub_zero, rpow_one, one_mul]
      rcases hy1.lt_or_eq with h | rfl
      · simp only [b, ite_eq_left h]
        rw [abs_neg, abs_of_pos (by positivity)]
        exact div_le_self hy.le (by linarith)
      · norm_num [b]
    · have hy : 0 < y := one_pos.trans_le hy1
      simp only [b, ite_eq_right (not_lt.2 hy1)]
      rw [eval_zero, sub_zero, rpow_neg_one, one_mul, abs_of_pos (by positivity), ← one_div]
      exact one_div_le_one_div_of_le hy (by linarith)
  have hRm : Measurable (Function.uncurry R) := by
    have h1 : Measurable fun z : ℝ × ℝ => cornerTerm 0 (fun v => 1 / (1 + v)) z.1 z.2 :=
      Measurable.ite (measurableSet_lt measurable_snd measurable_const) (by fun_prop)
        measurable_const
    have h2 : Measurable (logTail 1 0) :=
      Measurable.ite measurableSet_Iio (by simp) (by simp)
    exact ((by fun_prop : Measurable fun z : ℝ × ℝ => z.2 / ((z.1 + z.2) * (1 + z.2))).sub
      h1).sub ((h2.comp measurable_fst).mul (hbm.comp measurable_snd))
  refine ⟨fun _ => classE_inv_one_add, [(logTail 1 0, b)], R,
    by simpa using ⟨(classE_logTail 1 0).fpable, hb.fpable⟩,
    integrable_prod_of_le (η := 1 / 2) (C := 1) hRm.aestronglyMeasurable (by norm_num)
      fun x hx y hy => ?_, fun x _ y _ => by simp [R]; ring⟩
  rw [one_mul, ← mul_rpow (by positivity) (by positivity), ← sqrt_eq_rpow]
  refine abs_le_sqrt ?_
  have hs : 0 < x + y := by positivity
  have ht : 0 < 1 + y := by positivity
  have hc : 1 + x / y = (x + y) / y := by field_simp; ring
  obtain ⟨e1, e2⟩ := fp_example_le hx hy
  rcases lt_or_ge x 1 with h1 | h1 <;> rcases lt_or_ge y 1 with h2 | h2
  · rw [min_eq_left (h1.le.trans ((one_le_inv₀ hx).2 h1.le)),
      min_eq_left (h2.le.trans ((one_le_inv₀ hy).2 h2.le)),
      show R x y = x * y / ((x + y) * (1 + y)) by
        simp only [R, b, cornerTerm, logTail, h1, h2, ite_true, hc, eval_one]; field_simp; ring,
      div_pow, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left e1 (mul_pos hx hy).le]
  · rw [min_eq_left (h1.le.trans ((one_le_inv₀ hx).2 h1.le)), min_eq_right (inv_le_one_of_one_le₀
        h2 |>.trans h2),
      show R x y = -x / ((x + y) * (1 + y)) by
        simp only [R, b, cornerTerm, logTail, h1, not_lt.2 h2, ite_true, ite_false, eval_one]
        field_simp; ring,
      div_pow, div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
      le_div_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_left e1 hx.le]
  · rw [min_eq_right (inv_le_one_of_one_le₀ h1 |>.trans h1),
      min_eq_left (h2.le.trans ((one_le_inv₀ hy).2 h2.le)),
      show R x y = -y ^ 2 / ((x + y) * (1 + y)) by
        simp only [R, b, cornerTerm, logTail, h2, not_lt.2 h1, ite_true, ite_false, hc, eval_zero]
        field_simp; ring,
      div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_left e2 hy.le]
  · rw [min_eq_right (inv_le_one_of_one_le₀ h1 |>.trans h1),
      min_eq_right (inv_le_one_of_one_le₀ h2 |>.trans h2),
      show R x y = y / ((x + y) * (1 + y)) by
        simp [R, b, cornerTerm, logTail, not_lt.2 h1, not_lt.2 h2],
      div_pow, div_le_iff₀ (by positivity), ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith

/-- **Check of the sign.** For `y / ((x + y) * (1 + y))` the iterated finite part is `π² / 6`
for `x` first and `π² / 3` for `y` first. The first value is computed directly, the second one
comes from the swap rule. -/
theorem hasIterFP_example :
    HasIterFP (fun x y => y / ((x + y) * (1 + y))) (π ^ 2 / 6) ∧
    HasIterFP (fun y x => y / ((x + y) * (1 + y))) (π ^ 2 / 3) := by
  have h1 : HasIterFP (fun x y => y / ((x + y) * (1 + y))) (π ^ 2 / 6) := by
    refine ⟨fun y => log y * (1 / (1 + y)), ae_dlog_pos.mono fun y hy => ?_,
      hasFP_log_div_one_add⟩
    have w0 : ∀ r ∈ [(0 : ℝ)], 0 ≤ r := by simp
    have w1 : ∀ r ∈ [y], 0 ≤ r := by simp [hy.le]
    have hE : ClassE fun x => y / (x + y) := by
      refine ⟨ContinuousOn.aestronglyMeasurable_dlog fun x hx => ?_, 1, one_pos, max y y⁻¹, 1, 0,
        fun x hx _ => ?_, fun x hx => ?_⟩
      · have : x + y ≠ 0 := by linarith [mem_Ioi.1 hx]
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
      · rw [eval_one, rpow_one, show y / (x + y) - 1 = -(x / (x + y)) by field_simp; ring,
          abs_neg, abs_of_pos (by positivity), div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_right (le_max_of_le_right ?_) hx.le
        exact inv_anti₀ hy (by linarith)
      · have hx0 : 0 < x := one_pos.trans_le hx
        rw [eval_zero, sub_zero, abs_of_pos (by positivity), rpow_neg_one]
        beta_reduce
        rw [div_eq_mul_inv]
        exact mul_le_mul (le_max_left _ _) (inv_anti₀ hx0 (by linarith)) (by positivity)
          (le_max_of_le_left hy.le)
    have h := hasFP_of_primitive (F := fun x => mword [0] x - mword [y] x)
      (fun x hx => ?_) hE.fpable ((mword_reg_zero w0).sub (mword_reg_zero w1))
      ((mword_reg_atTop w0).sub (mword_reg_atTop w1))
    · rw [mwordInf_c0, mwordInf_singleton hy] at h
      have h' := h.const_mul (1 / (1 + y))
      rw [show 1 / (1 + y) * (0 - -log y - ((if [(0 : ℝ)] = [] then 1 else 0) -
        if [y] = [] then 1 else 0)) = log y * (1 / (1 + y)) by simp; ring] at h'
      refine h'.congr fun x hx => ?_
      field_simp
    · refine ((mword_hasDerivAt w0 hx).sub (mword_hasDerivAt w1 hx)).congr_deriv ?_
      simp only [mword_nil, add_zero]
      field_simp
      ring
  obtain ⟨A, B, hA, hB, h⟩ := swapDecomp_example.hasIterFP
  obtain rfl := hA.unique h1
  have h2 : HasFP (fun v => 1 / (1 + v) * (-log v) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1))
      (-1 * (π ^ 2 / 6)) :=
    (hasFP_log_div_one_add.const_mul (-1)).congr fun v _ => by simp; ring
  rw [zero_add, Finset.sum_range_one, h2.fp_eq] at h
  refine ⟨h1, ?_⟩
  rwa [show π ^ 2 / 3 = B by linarith]

end QED.Polylog
