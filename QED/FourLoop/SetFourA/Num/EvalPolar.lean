/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalSeries
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The vacuum polarization at small momentum

`polarIntegral a` is `2 ∫ x in 0..1, x * (1 - x) * log (1 + a * x * (1 - x))`. For `0 ≤ a ≤ 1 / 4`
the function `polarSeries` computes it by its power series in `a`, with Horner's scheme in the
variable `a / 4`. As for the arctangent, the remainders of the series are integrals, so that no
infinite sum occurs.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

open MeasureTheory Set

noncomputable section

/-- The vacuum polarization as an integral. -/
def polarIntegral (a : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.log (1 + a * (x * (1 - x)))

/-! ### The integrals of the powers of `x (1 - x)` -/

theorem parabola_step (k : ℕ) :
    (4 * k + 6) * ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ (k + 1)
      = (k + 1) * ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ k := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => (x * (1 - x)) ^ (k + 1) * (1 - 2 * x))
      ((k + 1) * (x * (1 - x)) ^ k - (4 * k + 6) * (x * (1 - x)) ^ (k + 1)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * x) x := by
      refine ((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)).congr_deriv ?_
      simp only [id]
      ring
    have h2 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
      refine (((hasDerivAt_id x).const_mul 2).const_sub 1).congr_deriv ?_
      ring
    refine ((h1.fun_pow (k + 1)).mul h2).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  have hi : ∀ j : ℕ, IntervalIntegrable (fun x : ℝ => (x * (1 - x)) ^ j) volume 0 1 := fun j =>
    (by fun_prop : Continuous fun x : ℝ => (x * (1 - x)) ^ j).intervalIntegrable _ _
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (((hi k).const_mul _).sub ((hi (k + 1)).const_mul _))
  rw [intervalIntegral.integral_sub ((hi k).const_mul _) ((hi (k + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
  have e : ((1 : ℝ) * (1 - 1)) ^ (k + 1) * (1 - 2 * 1) - (0 * (1 - 0)) ^ (k + 1) * (1 - 2 * 0)
      = 0 := by
    rw [sub_self, mul_zero, zero_mul, zero_pow (Nat.succ_ne_zero k)]
    ring
  rw [e] at h2
  linarith

theorem parabola_integral (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ k = (k.factorial : ℝ) ^ 2 / (2 * k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := parabola_step k
    rw [ih] at h
    have e : (2 * (k + 1) + 1).factorial = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ]
    have hf : ((2 * k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [e, Nat.factorial_succ]
    push_cast
    have h1 : (4 * (k : ℝ) + 6) ≠ 0 := by positivity
    refine mul_left_cancel₀ h1 (h.trans ?_)
    field_simp
    ring

/-! ### The remainders of the logarithm -/

/-- The remainder `∑ (-y) ^ j / (m + 1 + j)` for `y ≥ 0`. -/
def logTail (m : ℕ) (y : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ m / (1 + |y * s|)

theorem logTail_continuous (m : ℕ) : Continuous (logTail m) := by
  unfold logTail
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
  positivity

theorem logTail_integrable (m : ℕ) (y : ℝ) :
    IntervalIntegrable (fun s : ℝ => s ^ m / (1 + |y * s|)) volume 0 1 := by
  refine Continuous.intervalIntegrable ?_ _ _
  exact Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity

theorem logTail_nonneg (m : ℕ) (y : ℝ) : 0 ≤ logTail m y :=
  intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    div_nonneg (pow_nonneg hs.1 _) (by positivity)

theorem logTail_le_one (m : ℕ) (y : ℝ) : logTail m y ≤ 1 := by
  have h := intervalIntegral.integral_mono_on zero_le_one (logTail_integrable m y)
    (intervalIntegrable_const (c := (1 : ℝ))) fun s hs => ?_
  · simpa [logTail] using h
  · rw [div_le_one (by positivity)]
    linarith [pow_le_one₀ (n := m) hs.1 hs.2, abs_nonneg (y * s)]

theorem logTail_step (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    logTail m y = 1 / (m + 1) - y * logTail (m + 1) y := by
  have h : logTail m y + y * logTail (m + 1) y = ∫ s in (0 : ℝ)..1, s ^ m := by
    unfold logTail
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (logTail_integrable m y) ((logTail_integrable (m + 1) y).const_mul y)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    change s ^ m / (1 + |y * s|) + y * (s ^ (m + 1) / (1 + |y * s|)) = s ^ m
    have h1 : 0 ≤ y * s := mul_nonneg hy hs.1
    rw [abs_of_nonneg h1]
    have : 1 + y * s ≠ 0 := by linarith
    field_simp
    ring
  rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero] at h
  linarith

theorem logTail_zero {y : ℝ} (hy : 0 ≤ y) : y * logTail 0 y = Real.log (1 + y) := by
  have h : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => Real.log (1 + y * s))
      (y * (s ^ 0 / (1 + |y * s|))) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : 0 ≤ y * s := mul_nonneg hy hs.1
    have h2 := (((hasDerivAt_id s).const_mul y).const_add 1).log (by simp only [id]; linarith)
    refine h2.congr_deriv ?_
    simp only [id, pow_zero]
    rw [abs_of_nonneg h1]
    ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((logTail_integrable 0 y).const_mul y)
  rw [intervalIntegral.integral_const_mul] at h2
  simpa [logTail] using h2

/-! ### The remainders of the polarization -/

/-- The remainder of index `m`, times `4 ^ m`. -/
def polarTail (a : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, 4 ^ m * 2 * (x * (1 - x)) ^ (m + 2) * logTail m (a * (x * (1 - x)))

/-- The coefficient of index `m`, times `4 ^ m`. -/
def polarCoeff (m : ℕ) : ℝ :=
  4 ^ m * 2 * ((m + 2).factorial : ℝ) ^ 2 / ((m + 1) * (2 * m + 5).factorial)

theorem polarTail_integrable (a : ℝ) (m j : ℕ) (c : ℝ) : IntervalIntegrable
    (fun x : ℝ => c * (x * (1 - x)) ^ j * logTail m (a * (x * (1 - x)))) volume 0 1 := by
  refine Continuous.intervalIntegrable ?_ _ _
  exact Continuous.mul (by fun_prop) ((logTail_continuous m).comp (by fun_prop))

theorem parabola_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 / 4 :=
  ⟨mul_nonneg hx.1 (by linarith [hx.2]), by nlinarith [sq_nonneg (x - 1 / 2)]⟩

theorem polarTail_step {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    polarTail a m = polarCoeff m - a / 4 * polarTail a (m + 1) := by
  have h : polarTail a m + a / 4 * polarTail a (m + 1)
      = ∫ x in (0 : ℝ)..1, 4 ^ m * 2 / (m + 1) * (x * (1 - x)) ^ (m + 2) := by
    unfold polarTail
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (polarTail_integrable a m _ _) ((polarTail_integrable a (m + 1) _ _).const_mul _)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have h1 := logTail_step m (mul_nonneg ha (parabola_mem hx).1)
    change 4 ^ m * 2 * (x * (1 - x)) ^ (m + 2) * logTail m (a * (x * (1 - x)))
      + a / 4 * (4 ^ (m + 1) * 2 * (x * (1 - x)) ^ (m + 1 + 2)
        * logTail (m + 1) (a * (x * (1 - x)))) = 4 ^ m * 2 / (m + 1) * (x * (1 - x)) ^ (m + 2)
    rw [h1]
    ring
  rw [intervalIntegral.integral_const_mul, parabola_integral,
    show 2 * (m + 2) + 1 = 2 * m + 5 by ring] at h
  have e : (4 : ℝ) ^ m * 2 / (m + 1) * (((m + 2).factorial : ℝ) ^ 2 / (2 * m + 5).factorial)
      = polarCoeff m := by
    unfold polarCoeff
    rw [div_mul_div_comm]
  rw [e] at h
  linarith

theorem polarTail_nonneg (a : ℝ) (m : ℕ) : 0 ≤ polarTail a m :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (parabola_mem hx).1 _)) (logTail_nonneg _ _)

theorem polarTail_le (a : ℝ) (m : ℕ) : polarTail a m ≤ 1 / 8 := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    (polarTail_integrable a m (m + 2) (4 ^ m * 2))
    (intervalIntegrable_const (c := (1 / 8 : ℝ))) fun x hx => ?_
  · simpa [polarTail] using h
  · obtain ⟨h1, h2⟩ := parabola_mem hx
    have h3 : (x * (1 - x)) ^ (m + 2) ≤ (1 / 4) ^ (m + 2) := pow_le_pow_left₀ h1 h2 _
    calc _ ≤ (4 : ℝ) ^ m * 2 * (1 / 4) ^ (m + 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (logTail_le_one _ _)
            (logTail_nonneg _ _) (by positivity)
      _ = 1 / 8 := by
        have h4 : (4 : ℝ) ^ m * (1 / 4) ^ m = 1 := by
          rw [← mul_pow]
          norm_num
        rw [pow_add]
        linear_combination (1 / 8 : ℝ) * h4

theorem polarTail_zero {a : ℝ} (ha : 0 ≤ a) : a * polarTail a 0 = polarIntegral a := by
  unfold polarTail polarIntegral
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have h := logTail_zero (mul_nonneg ha (parabola_mem hx).1)
  change a * (4 ^ 0 * 2 * (x * (1 - x)) ^ (0 + 2) * logTail 0 (a * (x * (1 - x))))
    = 2 * (x * (1 - x) * Real.log (1 + a * (x * (1 - x))))
  rw [← h]
  ring

/-! ### The computation -/

/-- The first `k` coefficients from index `m`, rounded down. -/
def polarTerms (P : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, m => Nat.div (2 ^ P * (4 ^ m * 2 * (m + 2).factorial ^ 2))
      ((m + 1) * (2 * m + 5).factorial) :: polarTerms P k (m + 1)

theorem polarTerms_length (P : ℕ) : ∀ k m, (polarTerms P k m).length = k
  | 0, _ => rfl
  | k + 1, m => congrArg Nat.succ (polarTerms_length P k (m + 1))

theorem polarTerms_coeffs (P : ℕ) : ∀ k m, Coeffs P polarCoeff m (polarTerms P k m)
  | 0, _ => trivial
  | k + 1, m => by
    refine ⟨?_, polarTerms_coeffs P k (m + 1)⟩
    have h := div_bounds (2 ^ P * (4 ^ m * 2 * (m + 2).factorial ^ 2))
      (Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos (2 * m + 5)))
    have e : ((2 ^ P * (4 ^ m * 2 * (m + 2).factorial ^ 2) : ℕ) : ℝ)
        / (((m + 1) * (2 * m + 5).factorial : ℕ) : ℝ) = 2 ^ P * polarCoeff m := by
      unfold polarCoeff
      push_cast
      ring
    rw [e] at h
    change |((Nat.div (2 ^ P * (4 ^ m * 2 * (m + 2).factorial ^ 2))
      ((m + 1) * (2 * m + 5).factorial) : ℕ) : ℝ) - 2 ^ P * polarCoeff m| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem polarTerms_descending (P : ℕ) : ∀ k m, Descending (polarTerms P k m)
  | 0, _ => trivial
  | 1, _ => trivial
  | k + 2, m => by
    refine ⟨?_, polarTerms_descending P (k + 1) (m + 1)⟩
    have hd : 0 < (m + 1) * (2 * m + 5).factorial :=
      Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos _)
    have hd' : 0 < (m + 1 + 1) * (2 * (m + 1) + 5).factorial :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
    change 2 ^ P * (4 ^ (m + 1) * 2 * (m + 1 + 2).factorial ^ 2)
        / ((m + 1 + 1) * (2 * (m + 1) + 5).factorial)
      ≤ 2 ^ P * (4 ^ m * 2 * (m + 2).factorial ^ 2) / ((m + 1) * (2 * m + 5).factorial)
    rw [Nat.le_div_iff_mul_le hd]
    have h1 := Nat.div_mul_le_self (2 ^ P * (4 ^ (m + 1) * 2 * (m + 1 + 2).factorial ^ 2))
      ((m + 1 + 1) * (2 * (m + 1) + 5).factorial)
    generalize 2 ^ P * (4 ^ (m + 1) * 2 * (m + 1 + 2).factorial ^ 2)
        / ((m + 1 + 1) * (2 * (m + 1) + 5).factorial) = x at h1 ⊢
    have e1 : (2 * (m + 1) + 5).factorial
        = (2 * m + 7) * ((2 * m + 6) * (2 * m + 5).factorial) := by
      rw [show 2 * (m + 1) + 5 = (2 * m + 5) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
    have e2 : (m + 1 + 2).factorial = (m + 3) * (m + 2).factorial := by
      rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.factorial_succ]
    rw [e1, e2] at h1
    generalize (2 * m + 5).factorial = f at *
    generalize (m + 2).factorial = g at *
    have h2 : 2 ^ P * (4 ^ (m + 1) * 2 * ((m + 3) * g) ^ 2)
        = 2 ^ P * (4 ^ m * 2 * g ^ 2) * (4 * (m + 3) ^ 2) := by ring
    rw [h2] at h1
    generalize 2 ^ P * (4 ^ m * 2 * g ^ 2) = N at *
    have h3 : 0 < (m + 2) * ((2 * m + 7) * (2 * m + 6)) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ h3
    calc x * ((m + 1) * f) * ((m + 2) * ((2 * m + 7) * (2 * m + 6)))
        = x * ((m + 1 + 1) * ((2 * m + 7) * ((2 * m + 6) * f))) * (m + 1) := by ring
      _ ≤ N * (4 * (m + 3) ^ 2) * (m + 1) := Nat.mul_le_mul_right _ h1
      _ = N * (4 * (m + 3) ^ 2 * (m + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

/-- The series with these coefficients. -/
def polarSeriesOf (P k : ℕ) : Series := seriesOf P (polarTerms P k 0)

/-- The vacuum polarization at `a / 2 ^ P ≤ 1 / 4`. -/
def polarSeries (P : ℕ) (terms : Series) (a : ℕ) : ℕ :=
  mulDown P a (terms.minus (Nat.shiftRight a 2))

/-- **The vacuum polarization at small momentum, with an error of at most two units.** -/
theorem polarSeries_error {P k a : ℕ} (hk0 : 0 < k) (hk : P ≤ 4 * k) (ha : 4 * a ≤ 2 ^ P) :
    |(polarSeries P (polarSeriesOf P k) a : ℝ) - 2 ^ P * polarIntegral (scaled P a)| ≤ 2 := by
  have hD := two_pos P
  have ha' : (4 : ℝ) * a ≤ 2 ^ P := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hs := scaled_nonneg P a
  have hsa : 2 ^ P * scaled P a = a := by
    unfold scaled
    field_simp
  obtain ⟨w1, w2⟩ := shift_bounds a 2
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at w1 w2
  have hW : |((Nat.shiftRight a 2 : ℕ) : ℝ) - 2 ^ P * (scaled P a / 4)| ≤ 1 := by
    have : 2 ^ P * (scaled P a / 4) = a / 4 := by rw [← hsa]; ring
    rw [this, abs_le]
    constructor <;> linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := series_error (s := true) (P := P) (W := Nat.shiftRight a 2)
    (A := polarTail (scaled P a))
    (ω := scaled P a / 4) (δ := 1) (ρ := 1 / 16) (B := 1 / 8) (K := 3)
    (fun n => by simpa [signOf] using polarTail_step hs n) (polarTail_nonneg _)
    (polarTail_le _) hW (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (polarTerms_coeffs P (j + 1) 0) (polarTerms_descending P (j + 1) 0) (by
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm]
      refine Nat.mul_le_mul_right _ ?_
      norm_num [Nat.factorial])
  have hl : (polarTerms P (j + 1) 0).length = j + 1 := polarTerms_length P _ _
  change |(((polarSeriesOf P (j + 1)).minus (Nat.shiftRight a 2) : ℕ) : ℝ) - _| ≤
    3 + (1 / 16) ^ (polarTerms P (j + 1) 0).length * _ at h
  rw [hl] at h
  have hcut : (1 / 16 : ℝ) ^ (j + 1) * (2 ^ P * (1 / 8)) ≤ 1 := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one,
      show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    have : (2 : ℝ) ^ P ≤ 2 ^ (4 * (j + 1)) := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hh := abs_le.mp (h.trans (add_le_add le_rfl hcut))
  unfold polarSeries mulDown
  obtain ⟨r1, r2⟩ :=
    shift_bounds (Nat.mul a ((polarSeriesOf P (j + 1)).minus (Nat.shiftRight a 2))) P
  set y : ℕ := (polarSeriesOf P (j + 1)).minus (Nat.shiftRight a 2)
  have ey : ((Nat.mul a y : ℕ) : ℝ) = a * y := Nat.cast_mul a y
  rw [ey, mul_comm, mul_div_assoc] at r1 r2
  have e : 2 ^ P * polarIntegral (scaled P a) = 2 ^ P * polarTail (scaled P a) 0 * (a / 2 ^ P) := by
    rw [← polarTail_zero hs]
    unfold scaled
    ring
  have hq0 : 0 ≤ (a : ℝ) / 2 ^ P := by positivity
  have hq1 : (a : ℝ) / 2 ^ P ≤ 1 / 4 := by
    rw [div_le_iff₀ hD]
    linarith
  rw [e, abs_le]
  have k1 := mul_le_mul_of_nonneg_right hh.1 hq0
  have k2 := mul_le_mul_of_nonneg_right hh.2 hq0
  constructor <;> nlinarith

end

end QED.FourLoop.SetFourA.Num.Eval
end
