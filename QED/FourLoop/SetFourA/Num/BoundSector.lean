/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Sectors of the complex plane and the electron denominator

`Sector θ` is the closed sector of the numbers whose argument lies between `0` and `θ`, written as
the nonnegative combinations of `1` and `exp (i θ)`. It is closed under sums, and projecting on its
middle direction shows that a sum of elements is at least `cos (θ / 2)` times the sum of the
absolute values. This gives the lower bound of the electron denominator `1 - 2 t z v + z² v²`
(`sector_le_norm_denominator`) once four quantities lie in one common sector.
-/

@[expose] public section

open Complex

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The nonnegative combinations of `1` and `exp (i θ)`. -/
def Sector (θ : ℝ) : Set ℂ :=
  {w | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a + b * exp (θ * I)}

theorem sector_add {θ : ℝ} {w w' : ℂ} (h : w ∈ Sector θ) (h' : w' ∈ Sector θ) :
    w + w' ∈ Sector θ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨a', b', ha', hb', rfl⟩ := h'
  exact ⟨a + a', b + b', by positivity, by positivity, by push_cast; ring⟩

theorem sector_smul {θ c : ℝ} {w : ℂ} (hc : 0 ≤ c) (h : w ∈ Sector θ) :
    (c : ℂ) * w ∈ Sector θ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨c * a, c * b, by positivity, by positivity, by push_cast; ring⟩

theorem ofReal_mem_sector (θ : ℝ) {a : ℝ} (ha : 0 ≤ a) : (a : ℂ) ∈ Sector θ :=
  ⟨a, 0, ha, le_rfl, by simp⟩

/-- For an opening below `π` the sector is given by two linear inequalities. -/
theorem mem_sector_iff {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < Real.pi) {w : ℂ} :
    w ∈ Sector θ ↔ 0 ≤ w.im ∧ w.im * Real.cos θ ≤ w.re * Real.sin θ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h₀ h₁
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im, zero_mul, zero_add, sub_zero, add_zero]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg ha hs.le]
  · rintro ⟨h, h'⟩
    refine ⟨w.re - w.im / Real.sin θ * Real.cos θ, w.im / Real.sin θ, ?_, by positivity, ?_⟩
    · rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hs]
      exact h'
    · apply Complex.ext
      · simp only [add_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, zero_mul, sub_zero]
        ring
      · simp only [add_im, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_im, zero_mul, zero_add,
          add_zero]
        field_simp

theorem sector_mono {θ θ' : ℝ} (h₀ : 0 ≤ θ) (h : θ ≤ θ') (h₁ : θ' < Real.pi) {w : ℂ}
    (hw : w ∈ Sector θ) : w ∈ Sector θ' := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hw
  rcases h₀.eq_or_lt with rfl | h₀
  · simpa using ofReal_mem_sector θ' (add_nonneg ha hb)
  refine sector_add (ofReal_mem_sector θ' ha) (sector_smul hb ?_)
  rw [mem_sector_iff (h₀.trans_le h) h₁, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h₀.le (h.trans h₁.le), ?_⟩
  have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h) (by linarith)
  rw [Real.sin_sub] at this
  linarith

/-- The arguments add under multiplication. -/
theorem sector_mul {θ θ' : ℝ} (h₀ : 0 ≤ θ) (h₀' : 0 ≤ θ') (h₁ : θ + θ' < Real.pi) {w w' : ℂ}
    (hw : w ∈ Sector θ) (hw' : w' ∈ Sector θ') : w * w' ∈ Sector (θ + θ') := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hw
  obtain ⟨a', b', ha', hb', rfl⟩ := hw'
  have e₁ : exp (θ * I) ∈ Sector (θ + θ') :=
    sector_mono h₀ (by linarith) h₁ ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  have e₂ : exp (θ' * I) ∈ Sector (θ + θ') :=
    sector_mono h₀' (by linarith) h₁ ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  have e₃ : exp (θ * I) * exp (θ' * I) ∈ Sector (θ + θ') :=
    ⟨0, 1, le_rfl, zero_le_one, by rw [← exp_add]; push_cast; ring_nf⟩
  have := sector_add (sector_add (sector_add
    (ofReal_mem_sector (θ + θ') (mul_nonneg ha ha')) (sector_smul (mul_nonneg hb ha') e₁))
    (sector_smul (mul_nonneg ha hb') e₂)) (sector_smul (mul_nonneg hb hb') e₃)
  convert this using 1
  push_cast
  ring

/-- Turning back by an angle `ψ` stays in the sector as long as the upper half plane is not left. -/
theorem sector_rotate_back {θ ψ : ℝ} (h₀ : 0 < θ) (hψ : 0 ≤ ψ) (h₁ : θ + ψ ≤ Real.pi)
    (h₂ : θ < Real.pi) {w : ℂ} (hw : w ∈ Sector θ)
    (hi : 0 ≤ (exp (((-ψ : ℝ) : ℂ) * I) * w).im) : exp (((-ψ : ℝ) : ℂ) * I) * w ∈ Sector θ := by
  refine (mem_sector_iff h₀ h₂).2 ⟨hi, ?_⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := hw
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im, zero_mul, zero_add, sub_zero, add_zero, Real.cos_neg, Real.sin_neg]
  have s₁ := mul_nonneg ha (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h₁)
  have s₂ := mul_nonneg hb (Real.sin_nonneg_of_nonneg_of_le_pi hψ (by linarith))
  have e := Real.sin_sq_add_cos_sq θ
  rw [Real.sin_add] at s₁
  linear_combination s₁ + s₂ - b * Real.sin ψ * e

/-- Projection on the middle direction. -/
theorem sector_cos_mul_norm_le {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) {w : ℂ}
    (hw : w ∈ Sector θ) :
    Real.cos (θ / 2) * ‖w‖ ≤ (exp (((-(θ / 2) : ℝ) : ℂ) * I) * w).re := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hw
  have hc : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hn : ‖(a : ℂ) + b * exp (θ * I)‖ ≤ a + b := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, mul_one]
  have he : exp (((-(θ / 2) : ℝ) : ℂ) * I) * (a + b * exp (θ * I)) =
      a * exp (((-(θ / 2) : ℝ) : ℂ) * I) + b * exp (((θ / 2 : ℝ) : ℂ) * I) := by
    rw [mul_add, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  rw [he, add_re, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re,
    Real.cos_neg]
  nlinarith

/-- **The electron denominator.** If, after a common rotation, the four numbers `1/z`, `1/z - 1`,
`z + 1/z - 2` and `1 - t` lie in one sector of opening `θ`, then the denominator is at least
`cos (θ/2) (1 - |z| v)²`. -/
theorem sector_le_norm_denominator {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ Real.pi) {o z t : ℂ} {v : ℝ}
    (ho : ‖o‖ = 1) (hz : z ≠ 0) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) (e₁ : o * z⁻¹ ∈ Sector θ)
    (e₂ : o * (z⁻¹ - 1) ∈ Sector θ) (e₃ : o * (z + z⁻¹ - 2) ∈ Sector θ)
    (e₄ : o * (1 - t) ∈ Sector θ) :
    Real.cos (θ / 2) * (1 - ‖z‖ * v) ^ 2 ≤ ‖1 - 2 * t * z * v + z ^ 2 * v ^ 2‖ := by
  set c := Real.cos (θ / 2)
  set p := exp (((-(θ / 2) : ℝ) : ℂ) * I)
  have hc : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have p₁ := sector_cos_mul_norm_le h₀ h₁ e₁
  have p₂ := sector_cos_mul_norm_le h₀ h₁ e₂
  have p₃ := sector_cos_mul_norm_le h₀ h₁ e₃
  have p₄ := (mul_nonneg hc (norm_nonneg _)).trans (sector_cos_mul_norm_le h₀ h₁ e₄)
  rw [norm_mul, ho, one_mul] at p₁ p₂ p₃
  have n₁ : ‖z⁻¹‖ = ‖z‖⁻¹ := norm_inv z
  have n₂ : ‖z‖⁻¹ - 1 ≤ ‖z⁻¹ - 1‖ := by
    have := norm_sub_norm_le z⁻¹ 1
    rwa [n₁, norm_one] at this
  have n₃ : ‖z‖ + ‖z‖⁻¹ - 2 ≤ ‖z + z⁻¹ - 2‖ := by
    have e : z + z⁻¹ - 2 = z⁻¹ * (1 - z) ^ 2 := by field_simp; ring
    have k : (1 - ‖z‖) ^ 2 ≤ ‖1 - z‖ ^ 2 := by
      apply sq_le_sq'
      · have := norm_sub_norm_le z 1
        rw [norm_one, norm_sub_rev] at this
        linarith
      · simpa using norm_sub_norm_le 1 z
    rw [e, norm_mul, norm_pow, n₁]
    calc ‖z‖ + ‖z‖⁻¹ - 2 = ‖z‖⁻¹ * (1 - ‖z‖) ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr
  have key : c * ((1 - ‖z‖ * v) ^ 2 / ‖z‖) ≤
      (p * (o * ((1 - 2 * t * z * v + z ^ 2 * v ^ 2) / z))).re := by
    have e : p * (o * ((1 - 2 * t * z * v + z ^ 2 * v ^ 2) / z)) =
        (((1 - v) ^ 2 : ℝ) : ℂ) * (p * (o * z⁻¹)) +
        ((2 * v * (1 - v) : ℝ) : ℂ) * (p * (o * (z⁻¹ - 1))) +
        ((v ^ 2 : ℝ) : ℂ) * (p * (o * (z + z⁻¹ - 2))) +
        ((2 * v : ℝ) : ℂ) * (p * (o * (1 - t))) := by
      push_cast
      field_simp
      ring
    have e' : (1 - ‖z‖ * v) ^ 2 / ‖z‖ = (1 - v) ^ 2 * ‖z‖⁻¹ +
        2 * v * (1 - v) * (‖z‖⁻¹ - 1) + v ^ 2 * (‖z‖ + ‖z‖⁻¹ - 2) := by
      field_simp
      ring
    rw [e, e', add_re, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul]
    have hv : 0 ≤ 2 * v * (1 - v) := by nlinarith
    have q₁ := mul_le_mul_of_nonneg_left (n₁ ▸ p₁) (sq_nonneg (1 - v))
    have q₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left n₂ hc).trans p₂) hv
    have q₃ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left n₃ hc).trans p₃) (sq_nonneg v)
    have q₄ : 0 ≤ 2 * v * (p * (o * (1 - t))).re := by positivity
    linarith
  have hp : ‖p‖ = 1 := norm_exp_ofReal_mul_I _
  have := key.trans (re_le_norm _)
  rw [norm_mul, norm_mul, hp, ho, one_mul, one_mul, norm_div, ← mul_div_assoc] at this
  exact (div_le_div_iff_of_pos_right hzn).1 this

end QED.FourLoop.SetFourA.Num.Bound
