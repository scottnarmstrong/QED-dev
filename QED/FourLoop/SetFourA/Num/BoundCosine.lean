/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundRemainder

/-!
# The three lengths and the three cosines

The ordered coordinates: the lengths are `r M`, `M` and `L M` with `L = 1 + r w`, for complex
values of the variables. `cosShortMiddle`, `cosShortLong`, `cosMiddleLong` are the electron cosines
of the three pairs, and the theorems `one_sub_…` give the factors of `1 - t`. For a complex ratio
`r` in a sector, `quotient_mem_sector` places the quotient `(1 + r b) / (1 + r a)` in the same
sector. `disc_mem_sector` places a disc around `2`, turned by an angle, in a sector.
-/

@[expose] public section

open Complex ComplexConjugate

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The long side in units of the middle one. -/
def longRatio (r w : ℂ) : ℂ := 1 + r * w

/-- The cosine for the short and the middle length. -/
noncomputable def cosShortMiddle (r w : ℂ) : ℂ := w - r * (1 - w ^ 2) / 2

/-- The cosine for the short and the long length. -/
noncomputable def cosShortLong (r w : ℂ) : ℂ := -w - r * (1 - w ^ 2) / (2 * longRatio r w)

/-- The cosine for the middle and the long length. -/
noncomputable def cosMiddleLong (r w : ℂ) : ℂ := -1 + r ^ 2 * (1 - w ^ 2) / (2 * longRatio r w)

theorem one_sub_cosShortMiddle (r w : ℂ) :
    1 - cosShortMiddle r w = (1 - w) * (1 + r * ((1 + w) / 2)) := by
  rw [cosShortMiddle]
  ring

theorem one_sub_cosShortLong {r w : ℂ} (h : longRatio r w ≠ 0) :
    1 - cosShortLong r w = (1 + w) * ((1 + r * ((1 + w) / 2)) / longRatio r w) := by
  rw [cosShortLong]
  field_simp
  rw [longRatio]
  ring

theorem one_sub_cosMiddleLong (r w : ℂ) :
    1 - cosMiddleLong r w = 2 - r ^ 2 * (1 - w ^ 2) / (2 * longRatio r w) := by
  rw [cosMiddleLong]
  ring

/-- `(1 + r b) / (1 + r a)` for `0 ≤ a ≤ b` lies in every sector which contains `r`. -/
theorem quotient_mem_sector {θ a b : ℝ} {r : ℂ} (hr : r ∈ Sector θ) (hre : 0 ≤ r.re)
    (ha : 0 ≤ a) (hab : a ≤ b) : (1 + r * b) / (1 + r * a) ∈ Sector θ := by
  have hb := ha.trans hab
  have h0 : 1 + r * a ≠ 0 := by
    intro h
    have := congrArg re h
    rw [add_re, re_mul_ofReal, one_re, zero_re] at this
    nlinarith [mul_nonneg hre ha]
  have hn : 0 < normSq (1 + r * a) := normSq_pos.2 h0
  have e : (1 + r * b) / (1 + r * a) = (((normSq (1 + r * a))⁻¹ : ℝ) : ℂ) *
      (((1 + normSq r * (a * b) + 2 * r.re * a : ℝ) : ℂ) + ((b - a : ℝ) : ℂ) * r) := by
    have c : conj r = 2 * (r.re : ℂ) - r := by
      apply Complex.ext
      · simp; ring
      · simp
    have n : (normSq r : ℂ) = r * (2 * (r.re : ℂ) - r) := by rw [← c, mul_conj]
    have k : conj (1 + r * a) = 1 + (2 * (r.re : ℂ) - r) * a := by
      rw [map_add, map_one, map_mul, conj_ofReal, c]
    rw [div_eq_mul_inv, inv_def, k]
    generalize (normSq (1 + r * a))⁻¹ = N
    push_cast
    rw [n]
    ring
  rw [e]
  refine sector_smul (inv_pos.2 hn).le (sector_add (ofReal_mem_sector _ ?_)
    (sector_smul (sub_nonneg.2 hab) hr))
  have := normSq_nonneg r
  positivity

/-- A disc around `2` seen from the origin. -/
theorem disc_mem_sector {δ θ : ℝ} (h₀ : 0 < δ) (h₁ : 2 * δ ≤ θ) (h₂ : θ < Real.pi) {x : ℂ}
    (hx : ‖x‖ ≤ 2 * Real.sin δ) : exp (δ * I) * (2 - x) ∈ Sector θ := by
  have i₁ : |(exp (δ * I) * x).im| ≤ 2 * Real.sin δ := by
    refine (abs_im_le_norm _).trans ?_
    rwa [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have i₂ : |(exp (((δ - θ : ℝ) : ℂ) * I) * x).im| ≤ 2 * Real.sin δ := by
    refine (abs_im_le_norm _).trans ?_
    rwa [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hs : Real.sin δ ≤ Real.sin (θ - δ) := by
    rcases le_total (θ - δ) (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith)
    · rw [← Real.sin_pi_sub (θ - δ)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [mem_sector_iff (by linarith) h₂]
  have e₁ : (exp (δ * I) * (2 - x)).im = 2 * Real.sin δ - (exp (δ * I) * x).im := by
    rw [mul_sub, sub_im, mul_comm _ (2 : ℂ), show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      im_ofReal_mul, exp_ofReal_mul_I_im]
  have e₂ : (exp (δ * I) * (2 - x)).im * Real.cos θ - (exp (δ * I) * (2 - x)).re * Real.sin θ =
      (exp (((δ - θ : ℝ) : ℂ) * I) * (2 - x)).im := by
    simp only [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_sub,
      Real.sin_sub]
    ring
  have e₃ : (exp (((δ - θ : ℝ) : ℂ) * I) * (2 - x)).im =
      -(2 * Real.sin (θ - δ)) - (exp (((δ - θ : ℝ) : ℂ) * I) * x).im := by
    rw [mul_sub, sub_im, mul_comm _ (2 : ℂ), show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      im_ofReal_mul, exp_ofReal_mul_I_im, ← neg_sub θ δ, Real.sin_neg]
    ring
  constructor
  · rw [e₁]
    linarith [(abs_le.1 i₁).2]
  · rw [← sub_nonpos, e₂, e₃]
    linarith [(abs_le.1 i₂).1]

end QED.FourLoop.SetFourA.Num.Bound
