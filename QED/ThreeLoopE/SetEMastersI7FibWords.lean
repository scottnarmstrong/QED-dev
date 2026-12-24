/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibDilog
public import QED.ThreeLoopE.SetEMastersI7FibFamilyV
import QED.Polylog.ExtraIntegrals

/-!
# The innermost integral of the I7 fiber in words

After the integration by parts the innermost integrand is a sum of words with poles at `-1`, `-u₁`
and `-u₂`. The regularized values of its terms are the five short input sums of the second step.
-/

public section

open Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

/-- The terms of the innermost integrand: coefficient, pole order minus one, pole and word. -/
@[expose] noncomputable def i7FibTerms (u₁ u₂ u₃ u₄ κ μ : ℝ) : List (ℝ × ℕ × ℝ × List ℝ) :=
  let t₁ := 1 / (1 - u₁)
  let t₂ := 1 / (1 - u₂)
  [
    (-1, 1, 1, [0, u₁]), (-1, 1, 1, [0, u₂]), (1, 1, 1, [0, u₃]), (1, 1, 1, [0, u₄]),
    (-1, 1, 1, [u₁, 0]), (4, 1, 1, [u₁, u₁]), (1, 1, 1, [u₁, u₂]), (-4, 1, 1, [u₁, u₄]),
    (-1, 1, 1, [u₂, 0]), (1, 1, 1, [u₂, u₁]), (-2, 1, 1, [u₂, u₂]), (3, 1, 1, [u₂, u₃]),
    (-1, 1, 1, [u₂, u₄]), (1, 1, 1, [u₃, 0]), (3, 1, 1, [u₃, u₂]), (-4, 1, 1, [u₃, u₃]),
    (1, 1, 1, [u₄, 0]), (-4, 1, 1, [u₄, u₁]), (-1, 1, 1, [u₄, u₂]), (4, 1, 1, [u₄, u₄]),
    (-κ, 1, 1, [0]), (2 * κ + μ, 1, 1, [u₁]), (-κ + μ, 1, 1, [u₂]),
    (2 * κ - μ, 1, 1, [u₃]), (-2 * κ - μ, 1, 1, [u₄]), (κ * μ, 1, 1, []),
    (-t₁ * κ, 0, u₁, []), (-t₁, 0, u₁, [u₁]), (-t₁, 0, u₁, [u₂]), (t₁, 0, u₁, [u₃]),
    (t₁, 0, u₁, [u₄]), (t₁ * κ, 0, 1, []), (t₁, 0, 1, [u₁]), (t₁, 0, 1, [u₂]), (-t₁, 0, 1, [u₃]),
    (-t₁, 0, 1, [u₄]), (-t₂ * κ, 0, u₂, []), (-t₂, 0, u₂, [u₁]), (-t₂, 0, u₂, [u₂]),
    (t₂, 0, u₂, [u₃]), (t₂, 0, u₂, [u₄]), (t₂ * κ, 0, 1, []), (t₂, 0, 1, [u₁]), (t₂, 0, 1, [u₂]),
    (-t₂, 0, 1, [u₃]), (-t₂, 0, 1, [u₄])]

private theorem i7Fib_mword_pair {r c g : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hg : 0 < g) :
    mword [r] g * mword [c] g = mword [r, c] g + mword [c, r] g := by
  rw [mword_mul [r] [c] (by simpa using hr) (by simpa using hc) hg]
  simp [HPL.shuffle, HPL.shuffleAux]

private theorem i7Fib_mword_log {u g : ℝ} (hu : 0 < u) (hg : 0 < g) :
    i7FibLog u g = mword [u] g := by
  rw [mword_singleton hu hg, i7FibLog, ← log_div (by positivity) hu.ne']
  congr 1
  field_simp
  ring

private theorem i7Fib_mword_zero (g : ℝ) : log g = mword [0] g := by
  simp [mword, mwordK_of_zeros]

/-- The constant part of the logarithm `L`. -/
@[expose] noncomputable def i7FibKappa (s a z : ℝ) : ℝ :=
  log (1 + i7FibV s a z) - log (i7FibV s a z)

/-- The constant part of the cofactor of `L`. -/
@[expose] noncomputable def i7FibMu (s a z : ℝ) : ℝ :=
  3 * i7FibKappa s a z - log (i7FibTop s a z) - 2 * log (i7FibB s) +
    2 * log (a * i7FibB s / (a + i7FibB s) ^ 2) + 2

variable {s a z : ℝ}

/-- **The innermost integrand in words.** -/
theorem i7Fib_rest_eq_words (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) {g : ℝ} (hg : 0 < g) :
    i7FibRest s a z g = ((i7FibTerms (i7FibU₁ s a z) (i7FibU₂ s a z) (i7FibU₃ s a z)
      (i7FibU₄ s a z) (i7FibKappa s a z) (i7FibMu s a z)).map fun q =>
        q.1 * ((g + q.2.2.1) ^ (q.2.1 + 1))⁻¹ * mword q.2.2.2 g).sum := by
  have p1 := i7FibU₁_pos hs ha hz
  have p2 := i7FibU₂_pos hs ha hz
  have p3 := i7FibU₃_pos hs ha hz
  have p4 := i7FibU₄_pos hs ha hz
  unfold i7FibRest i7FibH i7FibLogQ i7FibL i7FibMu i7FibKappa
  rw [i7Fib_mword_log p1 hg, i7Fib_mword_log p2 hg, i7Fib_mword_log p3 hg,
    i7Fib_mword_log p4 hg, i7Fib_mword_zero g, add_comm 1 g]
  generalize i7FibU₁ s a z = u₁ at *
  generalize i7FibU₂ s a z = u₂ at *
  generalize i7FibU₃ s a z = u₃ at *
  generalize i7FibU₄ s a z = u₄ at *
  have e01 := i7Fib_mword_pair le_rfl p1.le hg
  have e02 := i7Fib_mword_pair le_rfl p2.le hg
  have e03 := i7Fib_mword_pair le_rfl p3.le hg
  have e04 := i7Fib_mword_pair le_rfl p4.le hg
  have e11 := i7Fib_mword_pair p1.le p1.le hg
  have e12 := i7Fib_mword_pair p1.le p2.le hg
  have e14 := i7Fib_mword_pair p1.le p4.le hg
  have e22 := i7Fib_mword_pair p2.le p2.le hg
  have e23 := i7Fib_mword_pair p2.le p3.le hg
  have e24 := i7Fib_mword_pair p2.le p4.le hg
  have e33 := i7Fib_mword_pair p3.le p3.le hg
  have e44 := i7Fib_mword_pair p4.le p4.le hg
  have en : mword [] g = 1 := by simp [mword]
  simp only [i7FibTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add,
    pow_one, one_add_one_eq_two, en]
  linear_combination ((g + 1) ^ 2)⁻¹ * (-e01 - e02 + e03 + e04 + 2 * e11 + e12 - 4 * e14 - e22 +
    3 * e23 - e24 - 2 * e33 + 2 * e44)

/-! ### Values of the terms -/

private theorem i7Fib_poles_one (w : List ℝ) : mwordPoles 1 w 0 = mwordInf (1 :: w) := by
  cases w <;> rfl

private theorem i7Fib_pole_one {r : ℝ} (hr : r ≠ 1) (w : List ℝ) :
    mwordPole 1 1 (r :: w) = 1 / (1 - r) * (mwordInf (r :: w) - mwordInf (1 :: w)) := by
  simp only [mwordPole, mwordPoles, hr, mwordPoleStep, i7Fib_poles_one, ite_false]
  have : 1 - r ≠ 0 := sub_ne_zero.2 hr.symm
  push_cast
  field_simp
  ring

private theorem i7Fib_pole_nil : mwordPole 1 1 [] = 1 := by
  simp [mwordPole, mwordPoles]

private theorem i7Fib_pole_zero (r : ℝ) (w : List ℝ) : mwordPole 0 r w = mwordInf (r :: w) := by
  cases w <;> rfl

/-- The dilogarithm at `g = 0` in words, up to its value at `1`. -/
@[expose] noncomputable def i7FibDilog (s a z : ℝ) : ℝ :=
  MwordTable.inputValue s (i7FibCV s a) (i7FibKernel (i7FibRV s a)) [([-1], [[8]], [1]),
    ([1], [], [1, 3]), ([-1], [], [1, 0]), ([1], [[8]], [3]), ([-1], [], [3, 3]),
    ([1], [], [3, 0])] z

section Letters

variable (s a z)

private theorem i7Fib_cV_two : i7FibCV s a 2 z = i7FibU₁ s a z := by
  i7fib_quot₂ [i7FibCV, i7FibU₁]

private theorem i7Fib_cV_three : i7FibCV s a 3 z = i7FibU₂ s a z := by
  i7fib_quot₂ [i7FibCV, i7FibU₂]

private theorem i7Fib_cV_four : i7FibCV s a 4 z = i7FibU₃ s a z := by
  i7fib_quot₂ [i7FibCV, i7FibU₃]

private theorem i7Fib_cV_five : i7FibCV s a 5 z = i7FibU₄ s a z := by
  i7fib_quot₂ [i7FibCV, i7FibU₄]

end Letters

private theorem i7Fib_inf_kappa (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    mwordInf [i7FibCV s a 6 z] = -i7FibKappa s a z := by
  have hV := i7FibV_pos hs ha hz
  have h : i7FibCV s a 6 z = (1 + i7FibV s a z) / i7FibV s a z := by
    rw [i7FibV_eq hs hz]
    simp only [i7FibCV]
    field_simp
    ring
  rw [h, mwordInf_singleton (by positivity), i7FibKappa, log_div (by positivity) hV.ne']

private theorem i7Fib_inf_mu (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    mwordInf [i7FibCV s a 7 z] = 2 - i7FibMu s a z := by
  have hV := i7FibV_pos hs ha hz
  have hm := i7FibTop_pos hs ha hz
  have hb := (i7FibB_mem hs).1
  have h : i7FibCV s a 7 z = ((1 + i7FibV s a z) / i7FibV s a z) ^ 3 *
      ((a * i7FibB s / (a + i7FibB s) ^ 2) ^ 2 / (i7FibTop s a z * i7FibB s ^ 2)) := by
    rw [i7FibV_eq hs hz, i7FibTop_eq_div hs ha]
    simp only [i7FibCV, i7FibB]
    have h1 : a + s / (1 + s) = (a * s + a + s) / (1 + s) := by field_simp; ring
    have h2 : 1 + a * z * (s + 1) / (s * (1 + z)) =
        (a * s * z + a * z + s * z + s) / (s * (1 + z)) := by field_simp; ring
    rw [h1, h2]
    field_simp
    ring
  rw [h, mwordInf_singleton (by positivity), log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    log_pow, log_pow, log_div (by positivity) hV.ne', i7FibMu, i7FibKappa]
  push_cast
  ring

private theorem i7FibU₃_ne_one (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : i7FibU₃ s a z ≠ 1 := by
  refine ((div_lt_one (by positivity)).2 ?_).ne
  nlinarith [mul_pos ha hz, mul_pos hs hz, mul_pos (mul_pos ha hs) hz]

private theorem i7FibU₄_ne_one (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) : i7FibU₄ s a z ≠ 1 := by
  refine ((div_lt_one (by positivity)).2 ?_).ne
  have h : 0 < (a * z + z + 1) * (a * s * z + a * z + s * z + s) := by positivity
  linarith

/-- The values of the terms in the five short sums. -/
theorem i7Fib_terms_value (hs : 0 < s) (ha : 0 < a) (hz : 0 < z) :
    i7FibDilog s a z + ((i7FibTerms (i7FibU₁ s a z) (i7FibU₂ s a z) (i7FibU₃ s a z)
      (i7FibU₄ s a z) (i7FibKappa s a z) (i7FibMu s a z)).map fun q =>
        q.1 * mwordPole q.2.1 q.2.2.1 q.2.2.2).sum =
    let S F := MwordTable.inputValue s (i7FibCV s a) (i7FibKernel (i7FibRV s a)) F z
    S i7FibS₀ + 1 / (1 - i7FibU₁ s a z) * S i7FibS₁ + 1 / (1 - i7FibU₂ s a z) * S i7FibS₂ +
      1 / (1 - i7FibU₃ s a z) * S i7FibS₃ + 1 / (1 - i7FibU₄ s a z) * S i7FibS₄ := by
  have q1 := (i7FibU₁_lt_one hs ha hz).ne
  have q2 := (i7FibU₂_lt_one hs ha hz).ne
  have q3 := i7FibU₃_ne_one hs ha hz
  have q4 := i7FibU₄_ne_one hs ha hz
  have c0 : i7FibCV s a 0 z = 0 := rfl
  have c1 : i7FibCV s a 1 z = 1 := rfl
  have i0 : mwordInf [0] = 0 := mwordInf_zeros (by simp) (by simp)
  have i1 : mwordInf [1] = 0 := by rw [mwordInf_singleton one_pos, log_one, neg_zero]
  simp only [i7FibDilog, i7FibTerms, MwordTable.inputValue, i7FibS₀, i7FibS₁, i7FibS₂, i7FibS₃,
    i7FibS₄, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, MwordSum.poly_cons, MwordSum.poly_nil, mwordK_nil, i7Fib_inf_kappa hs ha hz,
    i7Fib_inf_mu hs ha hz, i7Fib_cV_two, i7Fib_cV_three, i7Fib_cV_four, i7Fib_cV_five, c0, c1,
    i7Fib_pole_zero, i7Fib_pole_nil, i7Fib_pole_one q1, i7Fib_pole_one q2, i7Fib_pole_one q3,
    i7Fib_pole_one q4, i7Fib_pole_one zero_ne_one, i0, i1]
  push_cast
  ring

end QED.ThreeLoopE
