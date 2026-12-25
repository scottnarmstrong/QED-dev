/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The constant of the light-by-light term: the sine series

The derivatives of `sinOne q` and `sinTwo q` in the angle, the logarithm of the third side as a
cosine series, and the regular quotient `sinQuot q θ = (sinTwo q θ - log q sinOne q θ) / sin θ`,
which is twice continuously differentiable on the whole line.
-/

public section

open Real

namespace QED.TotalProof.Lbl

/-! ### The third side -/

theorem sideSq_eq (q θ : ℝ) : sideSq q θ = -2 * cos θ * q + q ^ 2 + 1 := by unfold sideSq; ring

theorem sideSq_pos {q : ℝ} (hq : |q| < 1) (θ : ℝ) : 0 < sideSq q θ := by
  have h := abs_lt.1 hq
  have hc := cos_le_one θ
  have hc' := neg_one_le_cos θ
  unfold sideSq
  nlinarith [sq_nonneg (q - cos θ), sin_sq_add_cos_sq θ, sq_nonneg (sin θ), mul_pos
    (show 0 < 1 - q by linarith [h.2]) (show 0 < 1 + q by linarith [h.1]),
    mul_nonneg (show 0 ≤ 1 - cos θ by linarith) (show 0 ≤ 1 + cos θ by linarith),
    sq_nonneg (q * cos θ - 1)]

/-- The point `q exp (i θ)`. -/
private noncomputable def pt (q θ : ℝ) : ℂ := (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private theorem norm_pt (q θ : ℝ) : ‖pt q θ‖ = |q| := by
  simp [pt, Complex.norm_exp_ofReal_mul_I]

private theorem pt_pow (q θ : ℝ) (n : ℕ) :
    pt q θ ^ n = ((q ^ n * cos (n * θ) : ℝ) : ℂ) + ((q ^ n * sin (n * θ) : ℝ) : ℂ) * Complex.I := by
  unfold pt
  rw [mul_pow, ← Complex.exp_nat_mul, show (n : ℂ) * ((θ : ℂ) * Complex.I) =
    ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  push_cast; ring

private theorem pt_pow_re (q θ : ℝ) (n : ℕ) : (pt q θ ^ n).re = q ^ n * cos (n * θ) := by
  rw [pt_pow, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring

private theorem normSq_one_sub_pt (q θ : ℝ) : Complex.normSq (1 - pt q θ) = sideSq q θ := by
  have h := pt_pow q θ 1
  simp only [pow_one, Nat.cast_one, one_mul] at h
  rw [h, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_sub, zero_add]
  unfold sideSq
  nlinarith [sin_sq_add_cos_sq θ]

/-- The logarithm of the third side as a cosine series. -/
theorem hasSum_log_sideSq {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => q ^ (n + 1) * cos (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1))
      (-(log (sideSq q θ) / 2)) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log
    (z := pt q θ) (by rwa [norm_pt]))
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, Complex.zero_re,
    sub_zero] at h2
  have e : (-Complex.log (1 - pt q θ)).re = -(log (sideSq q θ) / 2) := by
    rw [Complex.neg_re, Complex.log_re, ← normSq_one_sub_pt, Complex.normSq_eq_norm_sq, log_pow]
    push_cast; ring
  rw [e] at h2
  refine h2.congr_fun fun n => ?_
  have h3 : (pt q θ ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re = (pt q θ ^ (n + 1)).re / ((n : ℝ) + 1) := by
    rw [show ((n + 1 : ℕ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  rw [h3, pt_pow_re]
  push_cast; rfl

/-- The geometric cosine series. -/
theorem hasSum_cos_geometric {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => q ^ (n + 1) * cos (((n : ℝ) + 1) * θ))
      ((q * cos θ - q ^ 2) / sideSq q θ) := by
  have hz : ‖pt q θ‖ < 1 := by rwa [norm_pt]
  have h := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_left (pt q θ))
  have hs := sideSq_pos hq θ
  have e : (pt q θ * (1 - pt q θ)⁻¹).re = (q * cos θ - q ^ 2) / sideSq q θ := by
    rw [Complex.inv_def, normSq_one_sub_pt]
    have h1 := pt_pow q θ 1
    simp only [pow_one, Nat.cast_one, one_mul] at h1
    rw [h1, ← mul_assoc, Complex.re_mul_ofReal, div_eq_mul_inv]
    congr 1
    simp only [map_sub, map_one, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.one_im, Complex.add_im,
      Complex.mul_im, Complex.neg_re, Complex.neg_im]
    linear_combination -(q ^ 2) * sin_sq_add_cos_sq θ
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [← pow_succ', pt_pow_re]
  push_cast; rfl

private theorem summable_geo {q : ℝ} (hq : |q| < 1) : Summable fun n : ℕ => |q| ^ (n + 1) :=
  ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left |q|).congr fun _ => (pow_succ' _
      _).symm

theorem hasDerivAt_sinTwo {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    HasDerivAt (sinTwo q) (-(log (sideSq q θ) / 2)) θ := by
  rw [← (hasSum_log_sideSq hq θ).tsum_eq]
  refine hasDerivAt_tsum (g := fun (n : ℕ) (y : ℝ) =>
      q ^ (n + 1) * sin (((n : ℝ) + 1) * y) / ((n : ℝ) + 1) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) => q ^ (n + 1) * cos (((n : ℝ) + 1) * y) / ((n : ℝ) + 1))
    (summable_geo hq) (fun n y => ?_) (fun n y => ?_) (y₀ := 0) ?_ θ
  · have h := ((((hasDerivAt_id y).const_mul ((n : ℝ) + 1)).sin).const_mul
      (q ^ (n + 1))).div_const (((n : ℝ) + 1) ^ 2)
    refine h.congr_deriv ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [id]
    field_simp
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < n + 1 by
        positivity)]
    refine (div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])).trans ?_
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  · simp

theorem hasDerivAt_sinOne {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    HasDerivAt (sinOne q) ((q * cos θ - q ^ 2) / sideSq q θ) θ := by
  rw [← (hasSum_cos_geometric hq θ).tsum_eq]
  refine hasDerivAt_tsum (g := fun (n : ℕ) (y : ℝ) =>
      q ^ (n + 1) * sin (((n : ℝ) + 1) * y) / ((n : ℝ) + 1))
    (g' := fun (n : ℕ) (y : ℝ) => q ^ (n + 1) * cos (((n : ℝ) + 1) * y))
    (summable_geo hq) (fun n y => ?_) (fun n y => ?_) (y₀ := 0) ?_ θ
  · have h := ((((hasDerivAt_id y).const_mul ((n : ℝ) + 1)).sin).const_mul
      (q ^ (n + 1))).div_const ((n : ℝ) + 1)
    refine h.congr_deriv ?_
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [id]
    field_simp
  · rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  · simp

/-! ### The regular quotient -/

/-- `sin ((n + 1) θ) / sin θ` as a sum of cosines. -/
noncomputable def sinRatio : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, θ => 2 * cos θ
  | n + 2, θ => sinRatio n θ + 2 * cos (((n : ℝ) + 2) * θ)

theorem sinRatio_mul_sin (θ : ℝ) : ∀ n : ℕ, sinRatio n θ * sin θ = sin (((n : ℝ) + 1) * θ)
  | 0 => by simp [sinRatio]
  | 1 => by
    rw [sinRatio, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, sin_two_mul]; ring
  | n + 2 => by
    rw [sinRatio, add_mul, sinRatio_mul_sin θ n,
      show (((n + 2 : ℕ) : ℝ) + 1) * θ = ((n : ℝ) + 2) * θ + θ by push_cast; ring,
      show ((n : ℝ) + 1) * θ = ((n : ℝ) + 2) * θ - θ by ring, sin_add, sin_sub]
    ring

theorem contDiff_sinRatio {k : WithTop ℕ∞} : ∀ n : ℕ, ContDiff ℝ k (sinRatio n)
  | 0 => contDiff_const
  | 1 => contDiff_const.mul contDiff_cos
  | n + 2 => (contDiff_sinRatio n).add
      (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private theorem norm_iteratedFDeriv_cos_mul (k : ℕ) (m x : ℝ) (hm : 0 ≤ m) :
    ‖iteratedFDeriv ℝ k (fun θ : ℝ => 2 * cos (m * θ)) x‖ ≤ 2 * m ^ k := by
  have hc : ContDiff ℝ k (fun θ : ℝ => cos (m * θ)) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul 2 hc.contDiffAt,
    iteratedDeriv_comp_const_mul contDiff_cos, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg hm k), abs_two]
  have := abs_iteratedDeriv_cos_le_one k (m * x)
  have h2 := pow_nonneg hm k
  nlinarith

theorem norm_iteratedFDeriv_sinRatio (k : ℕ) (x : ℝ) :
    ∀ n : ℕ, ‖iteratedFDeriv ℝ k (sinRatio n) x‖ ≤ ((n : ℝ) + 1) ^ (k + 1)
  | 0 => by
    have h : sinRatio 0 = fun _ : ℝ => (1 : ℝ) := rfl
    rw [h]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [iteratedFDeriv_const_of_ne hk.ne']; simp
  | 1 => by
    have h : sinRatio 1 = fun θ : ℝ => 2 * cos (1 * θ) := by funext θ; simp [sinRatio]
    rw [h]
    refine (norm_iteratedFDeriv_cos_mul k 1 x zero_le_one).trans ?_
    rw [one_pow, mul_one]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ one_le_two (by omega)
      _ = (((1 : ℕ) : ℝ) + 1) ^ (k + 1) := by norm_num
  | n + 2 => by
    have h : sinRatio (n + 2) = sinRatio n + fun θ : ℝ => 2 * cos (((n : ℝ) + 2) * θ) := rfl
    have hc : ContDiff ℝ k (fun θ : ℝ => 2 * cos (((n : ℝ) + 2) * θ)) :=
      contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))
    rw [h, iteratedFDeriv_add_apply (contDiff_sinRatio n).contDiffAt hc.contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add (norm_iteratedFDeriv_sinRatio k x n)
      (norm_iteratedFDeriv_cos_mul k _ x (by positivity))).trans ?_)
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : ((n : ℝ) + 1) ^ k ≤ ((n : ℝ) + 3) ^ k := pow_le_pow_left₀ (by positivity) (by
        linarith) k
    have h2 : ((n : ℝ) + 2) ^ k ≤ ((n : ℝ) + 3) ^ k := pow_le_pow_left₀ (by positivity) (by
        linarith) k
    rw [show (((n + 2 : ℕ) : ℝ) + 1) = (n : ℝ) + 3 by push_cast; ring, pow_succ, pow_succ]
    nlinarith

theorem abs_sinRatio_le (n : ℕ) (x : ℝ) : |sinRatio n x| ≤ (n : ℝ) + 1 := by
  simpa using norm_iteratedFDeriv_sinRatio 0 x n

/-- The coefficient of `sin ((n + 1) θ)` in `sinTwo q θ - log q sinOne q θ`. -/
noncomputable def sinCoef (q : ℝ) (n : ℕ) : ℝ :=
  q ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - log q * (q ^ (n + 1) / ((n : ℝ) + 1))

/-- The quotient of `sinTwo q θ - log q sinOne q θ` by `sin θ`. -/
noncomputable def sinQuot (q θ : ℝ) : ℝ := ∑' n : ℕ, sinCoef q n * sinRatio n θ

theorem abs_sinCoef_le (q : ℝ) (n : ℕ) : |sinCoef q n| ≤ (1 + |log q|) * |q| ^ (n + 1) := by
  have h0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have h1 : |q ^ (n + 1) / ((n : ℝ) + 1) ^ 2| ≤ |q| ^ (n + 1) := by
    rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) ^ 2 by positivity)]
    exact div_le_self (by positivity) (one_le_pow₀ h0)
  have h2 : |q ^ (n + 1) / ((n : ℝ) + 1)| ≤ |q| ^ (n + 1) := by
    rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    exact div_le_self (by positivity) h0
  unfold sinCoef
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg (log q), mul_le_mul_of_nonneg_left h2 (abs_nonneg (log q))]

theorem summable_sinCoef_bound {q : ℝ} (hq : |q| < 1) (k : ℕ) :
    Summable fun n : ℕ => (1 + |log q|) * |q| ^ (n + 1) * ((n : ℝ) + 1) ^ (k + 1) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (k + 1) (r := |q|)
    (by rwa [Real.norm_eq_abs, abs_abs])
  have h2 := (summable_nat_add_iff 1).2 h
  refine (h2.mul_left (1 + |log q|)).congr fun n => ?_
  push_cast; ring

theorem contDiff_sinQuot {q : ℝ} (hq : |q| < 1) : ContDiff ℝ 2 (sinQuot q) := by
  refine contDiff_tsum (N := 2) (f := fun (n : ℕ) θ => sinCoef q n * sinRatio n θ)
    (v := fun k (n : ℕ) => (1 + |log q|) * |q| ^ (n + 1) * ((n : ℝ) + 1) ^ (k + 1))
    (fun n => contDiff_const.mul (contDiff_sinRatio n)) (fun k _ => summable_sinCoef_bound hq k)
    fun k n x _ => ?_
  have h := norm_iteratedFDeriv_sinRatio k x n
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h ⊢
  rw [iteratedDeriv_const_mul _ (contDiff_sinRatio n).contDiffAt, norm_mul]
  exact mul_le_mul (abs_sinCoef_le q n) h (norm_nonneg _) (by positivity)

private theorem summable_sin_one {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    Summable fun n : ℕ => q ^ (n + 1) * sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) := by
  refine Summable.of_norm_bounded (summable_geo hq) fun n => ?_
  have h0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < n + 1 by positivity)]
  exact (div_le_self (by positivity) h0).trans
    (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))

private theorem summable_sin_two {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    Summable fun n : ℕ => q ^ (n + 1) * sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ^ 2 := by
  refine Summable.of_norm_bounded (summable_geo hq) fun n => ?_
  have h0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) ^ 2 by positivity)]
  exact (div_le_self (by positivity) (one_le_pow₀ h0)).trans
    (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))

theorem sinQuot_mul_sin {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    sinQuot q θ * sin θ = sinTwo q θ - log q * sinOne q θ := by
  unfold sinQuot sinTwo sinOne
  rw [← tsum_mul_right, ← tsum_mul_left, ← (summable_sin_two hq θ).tsum_sub
    ((summable_sin_one hq θ).mul_left _)]
  refine tsum_congr fun n => ?_
  rw [mul_assoc, sinRatio_mul_sin]
  unfold sinCoef
  ring

end QED.TotalProof.Lbl

end
