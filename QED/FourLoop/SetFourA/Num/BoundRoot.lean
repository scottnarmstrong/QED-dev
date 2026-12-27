/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundSector
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The decay factor of a complex length

`decay Q = √(1 + Q²/4) - Q/2` with the principal root continues `exp (-arsinh (Q/2))`.
Every admissible `Q` is `2 sinh (u + i v)` with `|v| < π/2` and `decay Q = exp (-(u + i v))`
(`exists_rapidity`). For two lengths of argument between `0` and `d < π/2` the product
`z = decay Q₁ · decay Q₂` has `1/z`, `1/z - 1` and `z + 1/z - 2` in the sector of opening `2 d`
(`sector_of_lengths`).
-/

@[expose] public section

open Complex

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The continuation of `exp (-arsinh (Q/2))`. -/
noncomputable def decay (Q : ℂ) : ℂ := (1 + Q ^ 2 / 4) ^ (1 / 2 : ℂ) - Q / 2

theorem exists_rapidity {Q : ℂ} (h : 1 + Q ^ 2 / 4 ∈ slitPlane) :
    ∃ u v : ℝ, |v| < Real.pi / 2 ∧ Q = 2 * sinh (u + v * I) ∧ decay Q = exp (-(u + v * I)) := by
  set c : ℂ := (1 + Q ^ 2 / 4) ^ (1 / 2 : ℂ) with hc
  have h0 : 1 + Q ^ 2 / 4 ≠ 0 := slitPlane_ne_zero h
  have hsq : c ^ 2 = 1 + Q ^ 2 / 4 := by
    rw [hc, ← cpow_nat_mul]
    norm_num
  have hre : 0 < c.re := by
    rw [hc, cpow_def_of_ne_zero h0, exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have e : (log (1 + Q ^ 2 / 4) * (1 / 2)).im = arg (1 + Q ^ 2 / 4) / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]
      ring
    rw [e]
    have a₁ := neg_pi_lt_arg (1 + Q ^ 2 / 4)
    have a₂ := (arg_le_pi (1 + Q ^ 2 / 4)).lt_of_ne (mem_slitPlane_iff_arg.1 h).1
    constructor <;> linarith
  have hp : (c + Q / 2) * (c - Q / 2) = 1 := by linear_combination hsq
  have hw : c + Q / 2 ≠ 0 := left_ne_zero_of_mul_eq_one hp
  set f := log (c + Q / 2) with hf
  have e₁ : exp f = c + Q / 2 := exp_log hw
  have e₂ : exp (-f) = c - Q / 2 := by
    rw [exp_neg, e₁]
    exact inv_eq_of_mul_eq_one_right hp
  have hff : ((f.re : ℂ) + f.im * I) = f := re_add_im f
  refine ⟨f.re, f.im, ?_, ?_, ?_⟩
  · have hcosh : cosh f = c := by rw [cosh, e₁, e₂]; ring
    have hk : (cosh f).re = Real.cosh f.re * Real.cos f.im := by
      conv_lhs => rw [← hff, cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh,
        ← ofReal_cos, ← ofReal_sin]
      simp only [mul_re, mul_im, add_re, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [hcosh] at hk
    have hcos : 0 < Real.cos f.im := by
      rw [hk] at hre
      exact pos_of_mul_pos_right hre (Real.cosh_pos _).le
    by_contra hcon
    have hle : |f.im| ≤ Real.pi := by rw [hf, log_im]; exact abs_arg_le_pi _
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hcon) (by linarith [Real.pi_pos])
    rw [Real.cos_abs] at this
    linarith
  · rw [hff, sinh, e₁, e₂]
    ring
  · rw [hff, e₂, decay]

theorem two_sinh_re (u v : ℝ) :
    (2 * sinh (u + v * I)).re = 2 * (Real.sinh u * Real.cos v) := by
  rw [sinh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat]
  ring

theorem two_sinh_im (u v : ℝ) :
    (2 * sinh (u + v * I)).im = 2 * (Real.cosh u * Real.sin v) := by
  rw [sinh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat]
  ring

/-- A length of positive real part is admissible. -/
theorem slitPlane_of_re_pos {Q : ℂ} (h : 0 < Q.re) : 1 + Q ^ 2 / 4 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hi : Q.im = 0
  · left
    have : (1 + Q ^ 2 / 4).re = 1 + (Q.re ^ 2 - Q.im ^ 2) / 4 := by
      simp [pow_two]
    rw [this, hi]
    nlinarith [sq_nonneg Q.re]
  · right
    have : (1 + Q ^ 2 / 4).im = Q.re * Q.im / 2 := by
      simp [pow_two]
      ring
    rw [this]
    positivity

theorem exists_rapidity_of_re_pos {Q : ℂ} (h : 0 < Q.re) :
    ∃ u v : ℝ, 0 < u ∧ |v| < Real.pi / 2 ∧ Q = 2 * sinh (u + v * I) ∧
      decay Q = exp (-(u + v * I)) := by
  obtain ⟨u, v, hv, hQ, hd⟩ := exists_rapidity (slitPlane_of_re_pos h)
  refine ⟨u, v, ?_, hv, hQ, hd⟩
  rw [hQ, two_sinh_re] at h
  have : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo (abs_lt.1 hv)
  exact Real.sinh_pos_iff.1 (pos_of_mul_pos_left (by linarith) this.le)

/-- `|decay Q| ≤ 1 / (1 + Re Q / 2)`. -/
theorem norm_decay_le {Q : ℂ} (h : 0 < Q.re) : ‖decay Q‖ ≤ 1 / (1 + Q.re / 2) := by
  obtain ⟨u, v, hu, -, hQ, hd⟩ := exists_rapidity_of_re_pos h
  have hn : ‖decay Q‖ = (Real.exp u)⁻¹ := by
    rw [hd, norm_exp, ← Real.exp_neg]
    simp
  rw [hn, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [hQ, two_sinh_re, ← Real.cosh_add_sinh]
  have := Real.one_le_cosh u
  have := mul_le_mul_of_nonneg_left (Real.cos_le_one v) (Real.sinh_nonneg_iff.2 hu.le)
  linarith

/-- The defining equation. -/
theorem decay_sq {Q : ℂ} (h : 0 < Q.re) : 1 - decay Q ^ 2 = Q * decay Q := by
  obtain ⟨u, v, -, -, hQ, hd⟩ := exists_rapidity_of_re_pos h
  have e : exp (u + v * I) * exp (-(u + v * I)) = 1 := by rw [← exp_add]; simp
  rw [hd]
  conv_rhs => rw [hQ, sinh]
  linear_combination -e

/-- Tangents are convex and hyperbolic tangents are concave: the bound `tan v ≤ tan d · tanh u`
passes to the mean of two points. -/
theorem half_sum_bound {d u₁ v₁ u₂ v₂ : ℝ} (hd₀ : 0 < d) (hd : d < Real.pi / 2)
    (hv₁ : 0 ≤ v₁) (hv₁' : v₁ < Real.pi / 2)
    (hv₂ : 0 ≤ v₂) (hv₂' : v₂ < Real.pi / 2) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (h₁ : Real.cosh u₁ * Real.sin v₁ * Real.cos d ≤ Real.sinh u₁ * Real.cos v₁ * Real.sin d)
    (h₂ : Real.cosh u₂ * Real.sin v₂ * Real.cos d ≤ Real.sinh u₂ * Real.cos v₂ * Real.sin d) :
    Real.cosh ((u₁ + u₂) / 2) * Real.sin ((v₁ + v₂) / 2) * Real.cos d ≤
      Real.sinh ((u₁ + u₂) / 2) * Real.cos ((v₁ + v₂) / 2) * Real.sin d := by
  have cd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith, hd⟩
  have sd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd₀ (by linarith)
  have c₁ : 0 < Real.cos v₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv₁'⟩
  have c₂ : 0 < Real.cos v₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hv₂'⟩
  have C₁ := Real.cosh_pos u₁
  have C₂ := Real.cosh_pos u₂
  have t₁ : Real.tan v₁ * Real.cos d ≤ Real.tanh u₁ * Real.sin d := by
    rw [Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_le_div_iff₀ c₁ C₁]
    linarith
  have t₂ : Real.tan v₂ * Real.cos d ≤ Real.tanh u₂ * Real.sin d := by
    rw [Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_le_div_iff₀ c₂ C₂]
    linarith
  have s₁ : Real.sin v₁ = Real.tan v₁ * Real.cos v₁ := (Real.tan_mul_cos c₁.ne').symm
  have s₂ : Real.sin v₂ = Real.tan v₂ * Real.cos v₂ := (Real.tan_mul_cos c₂.ne').symm
  have S₁ : Real.sinh u₁ = Real.tanh u₁ * Real.cosh u₁ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ C₁.ne']
  have S₂ : Real.sinh u₂ = Real.tanh u₂ * Real.cosh u₂ := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ C₂.ne']
  have m₁ : (Real.tan v₁ - Real.tan v₂) * (Real.cos v₁ - Real.cos v₂) ≤ 0 := by
    rcases le_total v₁ v₂ with h | h
    · have a := Real.strictMonoOn_tan.monotoneOn (a := v₁) (b := v₂) ⟨by linarith, hv₁'⟩
        ⟨by linarith, hv₂'⟩ h
      have b := Real.cos_le_cos_of_nonneg_of_le_pi hv₁ (by linarith) h
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have a := Real.strictMonoOn_tan.monotoneOn (a := v₂) (b := v₁) ⟨by linarith, hv₂'⟩
        ⟨by linarith, hv₁'⟩ h
      have b := Real.cos_le_cos_of_nonneg_of_le_pi hv₂ (by linarith) h
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have mono : ∀ a b : ℝ, 0 < a → a ≤ b →
      Real.tanh a ≤ Real.tanh b ∧ Real.cosh a ≤ Real.cosh b := by
    intro a b ha hab
    refine ⟨?_, Real.cosh_le_cosh.2 (by rwa [abs_of_pos ha, abs_of_pos (ha.trans_le hab)])⟩
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
    have := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hab)
    rw [Real.sinh_sub] at this
    linarith
  have m₂ : 0 ≤ (Real.tanh u₁ - Real.tanh u₂) * (Real.cosh u₁ - Real.cosh u₂) := by
    rcases le_total u₁ u₂ with h | h
    · obtain ⟨a, b⟩ := mono _ _ hu₁ h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · obtain ⟨a, b⟩ := mono _ _ hu₂ h
      exact mul_nonneg (by linarith) (by linarith)
  have key : (Real.sin v₁ + Real.sin v₂) * (Real.cosh u₁ + Real.cosh u₂) * Real.cos d ≤
      (Real.sinh u₁ + Real.sinh u₂) * (Real.cos v₁ + Real.cos v₂) * Real.sin d := by
    rw [s₁, s₂, S₁, S₂]
    generalize Real.tan v₁ = a₁ at *
    generalize Real.tan v₂ = a₂ at *
    generalize Real.tanh u₁ = b₁ at *
    generalize Real.tanh u₂ = b₂ at *
    generalize Real.cos v₁ = c₁' at *
    generalize Real.cos v₂ = c₂' at *
    generalize Real.cosh u₁ = C₁' at *
    generalize Real.cosh u₂ = C₂' at *
    have p₁ : 2 * (a₁ * c₁' + a₂ * c₂') ≤ (a₁ + a₂) * (c₁' + c₂') := by linarith
    have p₂ : (b₁ + b₂) * (C₁' + C₂') ≤ 2 * (b₁ * C₁' + b₂ * C₂') := by linarith
    have q : (a₁ + a₂) * Real.cos d ≤ (b₁ + b₂) * Real.sin d := by linarith
    have x₁ := mul_le_mul_of_nonneg_right p₁ (mul_pos (add_pos C₁ C₂) cd).le
    have x₂ := mul_le_mul_of_nonneg_right q (mul_pos (add_pos c₁ c₂) (add_pos C₁ C₂)).le
    have x₃ := mul_le_mul_of_nonneg_right p₂ (mul_pos (add_pos c₁ c₂) sd).le
    linarith
  have hx : 0 < Real.cos ((v₁ - v₂) / 2) * Real.cosh ((u₁ - u₂) / 2) :=
    mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (Real.cosh_pos _)
  have r₁ : Real.sin v₁ + Real.sin v₂ =
      2 * Real.sin ((v₁ + v₂) / 2) * Real.cos ((v₁ - v₂) / 2) := by
    have a := Real.sin_add ((v₁ + v₂) / 2) ((v₁ - v₂) / 2)
    have b := Real.sin_sub ((v₁ + v₂) / 2) ((v₁ - v₂) / 2)
    ring_nf at a b ⊢
    linarith
  have r₂ : Real.cos v₁ + Real.cos v₂ =
      2 * Real.cos ((v₁ + v₂) / 2) * Real.cos ((v₁ - v₂) / 2) := by
    have a := Real.cos_add ((v₁ + v₂) / 2) ((v₁ - v₂) / 2)
    have b := Real.cos_sub ((v₁ + v₂) / 2) ((v₁ - v₂) / 2)
    ring_nf at a b ⊢
    linarith
  have r₃ : Real.sinh u₁ + Real.sinh u₂ =
      2 * Real.sinh ((u₁ + u₂) / 2) * Real.cosh ((u₁ - u₂) / 2) := by
    have a := Real.sinh_add ((u₁ + u₂) / 2) ((u₁ - u₂) / 2)
    have b := Real.sinh_sub ((u₁ + u₂) / 2) ((u₁ - u₂) / 2)
    ring_nf at a b ⊢
    linarith
  have r₄ : Real.cosh u₁ + Real.cosh u₂ =
      2 * Real.cosh ((u₁ + u₂) / 2) * Real.cosh ((u₁ - u₂) / 2) := by
    have a := Real.cosh_add ((u₁ + u₂) / 2) ((u₁ - u₂) / 2)
    have b := Real.cosh_sub ((u₁ + u₂) / 2) ((u₁ - u₂) / 2)
    ring_nf at a b ⊢
    linarith
  rw [r₁, r₂, r₃, r₄] at key
  refine le_of_mul_le_mul_right ?_ hx
  linarith

/-- The angle of a length bounds the angle of its rapidity. -/
theorem rapidity_angle {d u v : ℝ} (hd₀ : 0 < d) (hd : d < Real.pi / 2)
    (hv : |v| < Real.pi / 2) (h : 2 * sinh (u + v * I) ∈ Sector d) :
    0 ≤ v ∧ v ≤ d ∧
      Real.cosh u * Real.sin v * Real.cos d ≤ Real.sinh u * Real.cos v * Real.sin d := by
  obtain ⟨h₁, h₂⟩ := (mem_sector_iff hd₀ (by linarith)).1 h
  rw [two_sinh_im] at h₁ h₂
  rw [two_sinh_re] at h₂
  obtain ⟨a, b⟩ := abs_lt.1 hv
  have cu := Real.cosh_pos u
  have cv : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨a, b⟩
  have sd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd₀ (by linarith)
  have v0 : 0 ≤ v := by
    by_contra hc
    have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hc) (by linarith)
    nlinarith
  have h₃ : Real.cosh u * Real.sin v * Real.cos d ≤ Real.sinh u * Real.cos v * Real.sin d := by
    linarith
  refine ⟨v0, ?_, h₃⟩
  by_contra hc
  have s := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (not_le.1 hc)) (by linarith)
  rw [Real.sin_sub] at s
  have k := mul_lt_mul_of_pos_right (Real.sinh_lt_cosh u) (mul_pos cv sd)
  nlinarith [mul_pos cu s]

/-- The three membership statements from the half sum `h = U + i V` of two rapidities. -/
theorem sector_of_half_sum {d U V : ℝ} (hd₀ : 0 < d) (hd : d < Real.pi / 2) (_ : 0 < U)
    (V0 : 0 ≤ V) (Vd : V ≤ d) (half : Real.cosh U * Real.sin V * Real.cos d ≤
      Real.sinh U * Real.cos V * Real.sin d) {z : ℂ}
    (hz : z = exp (-(U + V * I)) * exp (-(U + V * I))) :
    z⁻¹ ∈ Sector (2 * d) ∧ z⁻¹ - 1 ∈ Sector (2 * d) ∧ z + z⁻¹ - 2 ∈ Sector (2 * d) := by
  set h : ℂ := U + V * I with hh
  have hzi : z⁻¹ = exp h * exp h := by
    rw [hz, mul_inv, ← exp_neg, neg_neg]
  have hhh : exp h * exp (-h) = 1 := by rw [← exp_add]; simp
  have hs : 2 * sinh h ∈ Sector d := by
    rw [mem_sector_iff hd₀ (by linarith), hh, two_sinh_im, two_sinh_re]
    have := Real.sin_nonneg_of_nonneg_of_le_pi V0 (by linarith)
    have := Real.cosh_pos U
    constructor
    · positivity
    · linarith
  have he : exp h ∈ Sector d := by
    have : exp h = (Real.exp U : ℝ) * exp (V * I) := by
      rw [hh, exp_add, ofReal_exp]
    rw [this]
    exact sector_smul (Real.exp_pos _).le
      (sector_mono V0 Vd (by linarith) ⟨0, 1, le_rfl, zero_le_one, by simp⟩)
  have w₁ : exp h * exp h ∈ Sector (2 * d) := by
    rw [two_mul]
    exact sector_mul hd₀.le hd₀.le (by linarith) he he
  have w₃ : exp (-h) * exp (-h) + exp h * exp h - 2 ∈ Sector (2 * d) := by
    have : exp (-h) * exp (-h) + exp h * exp h - 2 = (2 * sinh h) * (2 * sinh h) := by
      rw [sinh]
      linear_combination (2 : ℂ) * hhh
    rw [this, two_mul]
    exact sector_mul hd₀.le hd₀.le (by linarith) hs hs
  have w₂ : 1 - exp (-h) * exp (-h) ∈ Sector (2 * d) := by
    refine sector_mono hd₀.le (by linarith) (by linarith) ?_
    have e : 1 - exp (-h) * exp (-h) =
        (Real.exp (-U) : ℝ) * (exp (((-V : ℝ) : ℂ) * I) * (2 * sinh h)) := by
      have : exp (-h) = (Real.exp (-U) : ℝ) * exp (((-V : ℝ) : ℂ) * I) := by
        rw [hh, ofReal_exp, ← exp_add]
        push_cast
        ring_nf
      rw [← mul_assoc, ← this, sinh]
      linear_combination -hhh
    have hi : 0 ≤ (1 - exp (-h) * exp (-h)).im := by
      have : exp (-h) * exp (-h) = (Real.exp (-(2 * U)) : ℝ) * exp (((-(2 * V) : ℝ) : ℂ) * I) := by
        rw [hh, ofReal_exp, ← exp_add, ← exp_add]
        push_cast
        ring_nf
      rw [this, sub_im, one_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * V) (by linarith) (by linarith)
      have := Real.exp_pos (-(2 * U))
      nlinarith
    rw [e] at hi ⊢
    refine sector_smul (Real.exp_pos _).le
      (sector_rotate_back hd₀ V0 (by linarith) (by linarith) hs ?_)
    rw [im_ofReal_mul] at hi
    exact nonneg_of_mul_nonneg_right hi (Real.exp_pos _)
  rw [hzi, hz]
  refine ⟨w₁, ?_, w₃⟩
  convert sector_add w₃ w₂ using 1
  ring

/-- **The product of two decay factors.** -/
theorem sector_of_lengths {d : ℝ} (hd₀ : 0 < d) (hd : d < Real.pi / 2) {Q₁ Q₂ : ℂ}
    (hQ₁ : 0 < Q₁.re) (hQ₂ : 0 < Q₂.re) (h₁ : Q₁ ∈ Sector d) (h₂ : Q₂ ∈ Sector d) :
    (decay Q₁ * decay Q₂)⁻¹ ∈ Sector (2 * d) ∧
      (decay Q₁ * decay Q₂)⁻¹ - 1 ∈ Sector (2 * d) ∧
      decay Q₁ * decay Q₂ + (decay Q₁ * decay Q₂)⁻¹ - 2 ∈ Sector (2 * d) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, e₁, d₁⟩ := exists_rapidity_of_re_pos hQ₁
  obtain ⟨u₂, v₂, hu₂, hv₂, e₂, d₂⟩ := exists_rapidity_of_re_pos hQ₂
  obtain ⟨a₁, b₁, c₁⟩ := rapidity_angle hd₀ hd hv₁ (e₁ ▸ h₁)
  obtain ⟨a₂, b₂, c₂⟩ := rapidity_angle hd₀ hd hv₂ (e₂ ▸ h₂)
  have half := half_sum_bound hd₀ hd a₁ (abs_lt.1 hv₁).2 a₂ (abs_lt.1 hv₂).2 hu₁ hu₂ c₁ c₂
  refine sector_of_half_sum (U := (u₁ + u₂) / 2) (V := (v₁ + v₂) / 2) hd₀ hd (by positivity)
    (by positivity) (by linarith) half ?_
  rw [d₁, d₂, ← exp_add, ← exp_add]
  push_cast
  ring_nf

end QED.FourLoop.SetFourA.Num.Bound
