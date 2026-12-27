/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalInt
public import QED.FourLoop.SetFourA.Num.EvalNumbers
public import QED.FourLoop.SetFourA.Num.EvalRay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bernoulli series on natural numbers

`bernoulliPair` computes `bernoulliIm a b`, the imaginary part of
`∑ B_(2 k) L ^ (2 k + 1) / (2 k + 1)!` at `L = a + i b`, plus `8`, for `a ^ 2 + b ^ 2 ≤ 13 / 4`.
With `u = -L ^ 2 / 16` the series is `L ^ 3 * ∑ γ k * u ^ k` with positive `γ k`. A polynomial with
real coefficients at a complex point is evaluated by the real recursion
`z k = γ k + 2 Re u * z (k + 1) - |u| ^ 2 * z (k + 2)`. All `z k` are positive.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

open Complex Finset

noncomputable section

/-! ### The Lipschitz bound -/

theorem evenSum_norm_le {L : ℂ} (hL : ‖L‖ ^ 2 ≤ 13 / 4) : ‖∑' k, evenTerm L k‖ ≤ 3 / 10 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 13 / 4 / 39)
    (by norm_num)).mul_left (13 / 4 / 12 : ℝ)
  exact (tsum_of_norm_bounded h (evenTerm_norm_le hL)).trans (by norm_num)

/-- **The series is Lipschitz continuous on the disc**, with the constant `3 / 10`. -/
theorem bernoulliIm_lipschitz {a b a' b' : ℝ} (h : a ^ 2 + b ^ 2 ≤ 13 / 4)
    (h' : a' ^ 2 + b' ^ 2 ≤ 13 / 4) :
    |bernoulliIm a b - bernoulliIm a' b'| ≤ 3 / 10 * (|a - a'| + |b - b'|) := by
  have hmem : ∀ y : ℂ, y ∈ Metric.closedBall (0 : ℂ) √(13 / 4) ↔ ‖y‖ ^ 2 ≤ 13 / 4 := by
    intro y
    rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg y) (by norm_num)]
  have hn : ∀ x y : ℝ, ‖(x : ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    intro x y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hlip := (convex_closedBall (0 : ℂ) √(13 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := oddSeries) (f' := fun L => ∑' k, evenTerm L k) (C := 3 / 10)
    (fun L hL => (oddSeries_hasDerivAt (((hmem L).mp hL).trans_lt (by norm_num))).hasDerivWithinAt)
    (fun L hL => evenSum_norm_le ((hmem L).mp hL))
    ((hmem (a' + b' * I)).mpr (by rw [hn]; exact h'))
    ((hmem (a + b * I)).mpr (by rw [hn]; exact h))
  have h1 : bernoulliIm a b - bernoulliIm a' b'
      = (oddSeries (a + b * I) - oddSeries (a' + b' * I)).im := by
    rw [sub_im]
    rfl
  have h2 : ‖((a : ℂ) + b * I) - (a' + b' * I)‖ ≤ |a - a'| + |b - b'| := by
    have e : ((a : ℂ) + b * I) - (a' + b' * I) = ((a - a' : ℝ) : ℂ) + ((b - b' : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  rw [h1]
  exact (Complex.abs_im_le_norm _).trans (hlip.trans (by gcongr))

/-! ### The coefficients -/

/-- The coefficient of `u ^ k`. -/
def scaledCoeff (k : ℕ) : ℝ := 16 ^ k * bernCoeff k / (2 * k + 3)

theorem scaledCoeff_nonneg (k : ℕ) : 0 ≤ scaledCoeff k :=
  div_nonneg (mul_nonneg (by positivity) (bernCoeff_nonneg k)) (by positivity)

theorem scaledCoeff_succ_le (k : ℕ) : scaledCoeff (k + 1) ≤ 16 / 39 * scaledCoeff k := by
  have h := bernCoeff_succ_le k
  have h0 := bernCoeff_nonneg k
  unfold scaledCoeff
  have h1 : (16 : ℝ) ^ (k + 1) * bernCoeff (k + 1) ≤ 16 / 39 * (16 ^ k * bernCoeff k) := by
    have : (0 : ℝ) < 16 ^ k := by positivity
    rw [pow_succ]
    nlinarith
  calc _ ≤ 16 / 39 * (16 ^ k * bernCoeff k) / (2 * ((k + 1 : ℕ) : ℝ) + 3) := by gcongr
    _ ≤ 16 / 39 * (16 ^ k * bernCoeff k) / (2 * (k : ℝ) + 3) := by
      gcongr
      linarith
    _ = _ := by ring

theorem scaledCoeff_le (k : ℕ) : scaledCoeff k ≤ 1 / 36 := by
  induction k with
  | zero =>
    unfold scaledCoeff
    rw [bernCoeff_zero]
    norm_num
  | succ k ih => linarith [scaledCoeff_succ_le k, scaledCoeff_nonneg k]

/-! ### The real recursion -/

/-- The recursion with `r` coefficients, beginning with index `k`. -/
def pairValue (t n : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => scaledCoeff k
  | r + 2, k => scaledCoeff k + t * pairValue t n (r + 1) (k + 1) - n * pairValue t n r (k + 2)

theorem pairValue_bounds {t n : ℝ} (ht : |t| ≤ 13 / 32) (hn0 : 0 ≤ n) (hn : n ≤ 1 / 24) (r : ℕ) :
    ∀ k, (0 ≤ pairValue t n r k ∧ pairValue t n r k ≤ 5 / 4 * scaledCoeff k) ∧
      (0 ≤ pairValue t n (r + 1) k ∧ pairValue t n (r + 1) k ≤ 5 / 4 * scaledCoeff k) := by
  induction r with
  | zero =>
    intro k
    have := scaledCoeff_nonneg k
    exact ⟨⟨le_rfl, by change (0 : ℝ) ≤ _; linarith⟩, this, by change scaledCoeff k ≤ _; linarith⟩
  | succ r ih =>
    intro k
    refine ⟨(ih k).2, ?_⟩
    obtain ⟨h1, h2⟩ := (ih (k + 1)).2
    obtain ⟨h3, h4⟩ := (ih (k + 2)).1
    have h5 := scaledCoeff_succ_le k
    have h6 := scaledCoeff_succ_le (k + 1)
    have h7 := scaledCoeff_nonneg k
    have e : pairValue t n (r + 1 + 1) k = scaledCoeff k + t * pairValue t n (r + 1) (k + 1)
        - n * pairValue t n r (k + 2) := rfl
    have h8 : |t * pairValue t n (r + 1) (k + 1)|
        ≤ 13 / 32 * (5 / 4 * (16 / 39 * scaledCoeff k)) := by
      rw [abs_mul, abs_of_nonneg h1]
      exact mul_le_mul ht (by linarith) h1 (by norm_num)
    have h9 : n * pairValue t n r (k + 2) ≤ 1 / 24 * (5 / 4 * (16 / 39 * scaledCoeff k)) :=
      mul_le_mul hn (by linarith) h3 (by norm_num)
    have h10 : 0 ≤ n * pairValue t n r (k + 2) := mul_nonneg hn0 h3
    obtain ⟨h11, h12⟩ := abs_le.mp h8
    rw [e]
    constructor <;> linarith

/-- The polynomial in the complex variable `u`. -/
def scaledPoly (u : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | r + 1, k => scaledCoeff k + u * scaledPoly u r (k + 1)

theorem scaledPoly_eq (u : ℂ) (r k : ℕ) : scaledPoly u (r + 1) k
    = pairValue (2 * u.re) (Complex.normSq u) (r + 1) k
      - (starRingEnd ℂ) u * pairValue (2 * u.re) (Complex.normSq u) r (k + 1) := by
  induction r generalizing k with
  | zero => simp [scaledPoly, pairValue]
  | succ r ih =>
    have h1 : (starRingEnd ℂ) u * u = Complex.normSq u := Complex.conj_mul' u ▸ by
      rw [Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have h2 : u + (starRingEnd ℂ) u = ((2 * u.re : ℝ) : ℂ) := Complex.add_conj u
    rw [scaledPoly, ih]
    have e : pairValue (2 * u.re) (Complex.normSq u) (r + 1 + 1) k = scaledCoeff k
        + 2 * u.re * pairValue (2 * u.re) (Complex.normSq u) (r + 1) (k + 1)
        - Complex.normSq u * pairValue (2 * u.re) (Complex.normSq u) r (k + 2) := rfl
    rw [e]
    push_cast at h2 ⊢
    linear_combination (pairValue (2 * u.re) (Complex.normSq u) (r + 1) (k + 1) : ℂ) * h2
      - (pairValue (2 * u.re) (Complex.normSq u) r (k + 2) : ℂ) * h1

theorem scaledPoly_sum (u : ℂ) (r : ℕ) : ∀ k,
    scaledPoly u r k = ∑ j ∈ range r, (scaledCoeff (k + j) : ℂ) * u ^ j := by
  induction r with
  | zero => intro k; simp [scaledPoly]
  | succ r ih =>
    intro k
    rw [scaledPoly, ih, sum_range_succ', mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [show k + 1 + j = k + (j + 1) by ring, pow_succ]
      ring
    · simp

/-! ### The truncated series -/

theorem oddTerm_scaled (L : ℂ) (k : ℕ) :
    oddTerm L k = L ^ 3 * ((scaledCoeff k : ℂ) * (-(L ^ 2) / 16) ^ k) := by
  have h : (2 * (k : ℂ) + 3) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  have h16 : (16 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp : (-(L ^ 2) / 16) ^ k = (-1) ^ k * L ^ (2 * k) / 16 ^ k := by
    rw [show -(L ^ 2) / 16 = (-1) * L ^ 2 / 16 by ring, div_pow, mul_pow, ← pow_mul]
  unfold oddTerm scaledCoeff
  rw [hp]
  push_cast
  field_simp
  ring

theorem oddTerm_norm_le {L : ℂ} (hL : ‖L‖ ^ 2 ≤ 13 / 4) (k : ℕ) :
    ‖oddTerm L k‖ ≤ 1 / 6 * (1 / 12) ^ k := by
  have h1 : ‖oddTerm L k‖ = bernCoeff k * ‖L‖ ^ (2 * k + 3) / (2 * k + 3) := by
    have h2 : ‖(2 * (k : ℂ) + 3)‖ = 2 * (k : ℝ) + 3 := by
      have : (2 * (k : ℂ) + 3) = ((2 * (k : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    unfold oddTerm
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, h2,
      Complex.norm_real, Real.norm_of_nonneg (bernCoeff_nonneg k)]
  have h3 : ‖L‖ ≤ 2 := by nlinarith [norm_nonneg L]
  have h4 : ‖L‖ ^ 3 ≤ 6 := by
    have h5 : ‖L‖ ≤ 24 / 13 := by nlinarith [norm_nonneg L]
    calc ‖L‖ ^ 3 = ‖L‖ ^ 2 * ‖L‖ := by ring
      _ ≤ 13 / 4 * (24 / 13) := mul_le_mul hL h5 (norm_nonneg L) (by norm_num)
      _ = 6 := by norm_num
  have h6 : ‖L‖ ^ (2 * k + 3) ≤ (13 / 4) ^ k * 6 := by
    rw [pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hL k) h4 (by positivity) (by positivity)
  rw [h1]
  have h7 : (3 : ℝ) ≤ 2 * k + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc bernCoeff k * ‖L‖ ^ (2 * k + 3) / (2 * k + 3)
      ≤ 1 / 12 * (1 / 39) ^ k * ((13 / 4) ^ k * 6) / 3 := by
        refine div_le_div₀ (by positivity) ?_ (by norm_num) h7
        exact mul_le_mul (bernCoeff_le k) h6 (by positivity) (by positivity)
    _ = 1 / 6 * (1 / 39 * (13 / 4)) ^ k := by
      rw [mul_pow]
      ring
    _ = _ := by norm_num

/-- The error of cutting off the series after `K` terms. -/
theorem oddSeries_tail {L : ℂ} (hL : ‖L‖ ^ 2 ≤ 13 / 4) (K : ℕ) :
    ‖oddSeries L - ∑ k ∈ range K, oddTerm L k‖ ≤ 1 / 5 * (1 / 12) ^ K := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num))
  have hs : Summable (oddTerm L) :=
    Summable.of_norm_bounded (hg.summable.mul_left (1 / 6)) (oddTerm_norm_le hL)
  have h1 : oddSeries L - ∑ k ∈ range K, oddTerm L k = ∑' k, oddTerm L (k + K) := by
    have h0 : oddSeries L = ∑' k, oddTerm L k := rfl
    rw [h0, ← hs.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have h2 := hg.mul_left (1 / 6 * (1 / 12) ^ K : ℝ)
  rw [h1]
  refine (tsum_of_norm_bounded h2 fun k => ?_).trans ?_
  · refine (oddTerm_norm_le hL (k + K)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  · have : (0 : ℝ) < (1 / 12) ^ K := by positivity
    rw [show (1 - 1 / 12 : ℝ)⁻¹ = 12 / 11 by norm_num]
    linarith

/-- The number `t`, twice the real part of `u`. -/
def pairT (a b : ℝ) : ℝ := (b ^ 2 - a ^ 2) / 8

/-- The number `n`, the square of the absolute value of `u`. -/
def pairN (a b : ℝ) : ℝ := (a ^ 2 + b ^ 2) ^ 2 / 256

/-- The value of the polynomial, from the two last numbers of the recursion. -/
def pairForm (a b x y : ℝ) : ℝ :=
  b * ((3 * a ^ 2 - b ^ 2) * x + (a ^ 2 + b ^ 2) ^ 2 * y / 16)

theorem partial_im (a b : ℝ) (K : ℕ) : (∑ k ∈ range (K + 1), oddTerm (a + b * I) k).im
    = pairForm a b (pairValue (pairT a b) (pairN a b) (K + 1) 0)
      (pairValue (pairT a b) (pairN a b) K 1) := by
  set u : ℂ := -(((a : ℂ) + b * I) ^ 2) / 16 with hu
  have hu1 : u = ((pairT a b / 2 : ℝ) : ℂ) + ((-(a * b) / 8 : ℝ) : ℂ) * I := by
    rw [hu]
    unfold pairT
    push_cast
    linear_combination (-(b : ℂ) ^ 2 / 16) * I_sq
  have hre : 2 * u.re = pairT a b := by
    rw [hu1]
    simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]
    ring
  have hns : Complex.normSq u = pairN a b := by
    rw [hu1, Complex.normSq_add_mul_I]
    unfold pairT pairN
    ring
  have h := scaledPoly_eq u K 0
  rw [scaledPoly_sum, hre, hns] at h
  have h1 : ∑ k ∈ range (K + 1), oddTerm (a + b * I) k = (a + b * I) ^ 3
      * ∑ j ∈ range (K + 1), (scaledCoeff (0 + j) : ℂ) * u ^ j := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [oddTerm_scaled, Nat.zero_add]
  have hcu : (starRingEnd ℂ) u = ((pairT a b / 2 : ℝ) : ℂ) + ((a * b / 8 : ℝ) : ℂ) * I := by
    rw [hu1, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [h1, h, hcu]
  set x := pairValue (pairT a b) (pairN a b) (K + 1) 0
  set y := pairValue (pairT a b) (pairN a b) K (0 + 1)
  have h3 : ((a : ℂ) + b * I) ^ 3 = ((a ^ 3 - 3 * a * b ^ 2 : ℝ) : ℂ)
      + ((3 * a ^ 2 * b - b ^ 3 : ℝ) : ℂ) * I := by
    push_cast
    linear_combination (3 * (a : ℂ) * b ^ 2 + (b : ℂ) ^ 3 * I) * I_sq
  rw [h3]
  unfold pairForm pairT
  simp only [mul_im, add_re, add_im, sub_re, sub_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

end

end QED.FourLoop.SetFourA.Num.Eval
end
