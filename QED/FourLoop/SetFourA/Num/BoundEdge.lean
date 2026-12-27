/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundCore

/-!
# The electron estimates for a complex angular variable

Scale `M > 0` and ratio `0 < r ≤ 1` are real; `w` is complex with
`-9/20 ≤ Re w ≤ 1 + ε`, `|Im w| ≤ 17/20`, where `ε ≤ 9/20` and `2 ε ≤ √(1 + M²/4) - 1`.
The estimates `PairBound` hold for the three pairs (`edge_pairs`).
-/

@[expose] public section

open Complex

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The box of the angular variable at the scale `M`. -/
structure EdgeAngle (M : ℝ) (w : ℂ) : Prop where
  /-- Lower bound of the real part. -/
  re_ge : -(9 / 20) ≤ w.re
  /-- Upper bound of the real part. -/
  re_le : w.re ≤ 29 / 20
  /-- The bound of the excess over one by the scale. -/
  excess : 2 * (w.re - 1) ≤ √(1 + M ^ 2 / 4) - 1
  /-- Bound of the imaginary part. -/
  im_le : |w.im| ≤ 17 / 20

theorem EdgeAngle.norm_sq_le {M : ℝ} {w : ℂ} (h : EdgeAngle M w) : ‖w‖ ^ 2 ≤ 17 / 6 := by
  have := h.re_ge
  have := h.re_le
  have h2 := abs_le.1 h.im_le
  rw [← normSq_eq_norm_sq, normSq_apply]
  nlinarith [h2.1, h2.2]

theorem EdgeAngle.norm_le {M : ℝ} {w : ℂ} (h : EdgeAngle M w) : ‖w‖ ≤ 17 / 10 := by
  have := h.norm_sq_le
  refine le_of_sq_le_sq ?_ (by norm_num)
  norm_num at this ⊢
  linarith

theorem EdgeAngle.long_re {M : ℝ} {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    11 / 20 ≤ (longRatio r w).re := by
  rw [longRatio, add_re, one_re, re_ofReal_mul]
  have := mul_le_mul_of_nonneg_left h.re_ge h₀
  linarith

theorem EdgeAngle.long_im {M : ℝ} {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    |(longRatio r w).im| ≤ 17 / 20 := by
  rw [longRatio, add_im, one_im, im_ofReal_mul, zero_add, abs_mul, abs_of_nonneg h₀]
  calc _ ≤ 1 * (17 / 20 : ℝ) := by gcongr; exact h.im_le
    _ = _ := one_mul _

theorem EdgeAngle.long_norm_ge {M : ℝ} {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 ≤ r)
    (h₁ : r ≤ 1) : 11 / 20 ≤ ‖longRatio r w‖ := (h.long_re h₀ h₁).trans (re_le_norm _)

theorem EdgeAngle.long_norm_le {M : ℝ} {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 ≤ r)
    (h₁ : r ≤ 1) : ‖longRatio r w‖ ≤ 27 / 10 := by
  rw [longRatio]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_real, Real.norm_of_nonneg h₀]
  calc _ ≤ 1 + 1 * (17 / 10 : ℝ) := by gcongr; exact h.norm_le
    _ = _ := by norm_num

/-- The electron cosines are at most six. -/
theorem edge_cosines {M : ℝ} {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    ‖cosShortMiddle r w‖ ≤ edgeCosine ∧ ‖cosShortLong r w‖ ≤ edgeCosine ∧
      ‖cosMiddleLong r w‖ ≤ edgeCosine := by
  have hL := h.long_norm_ge h₀ h₁
  have hw := h.norm_le
  have hr : ‖(r : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg h₀]
  have hs : ‖1 - w ^ 2‖ ≤ 39 / 10 := by
    refine (norm_sub_le _ _).trans ?_
    have := h.norm_sq_le
    rw [norm_one, norm_pow]
    norm_num at this ⊢
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [cosShortMiddle]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_mul, norm_ofNat]
    calc _ ≤ (17 / 10 + 1 * (39 / 10) / 2 : ℝ) := by gcongr
      _ ≤ _ := by norm_num [edgeCosine]
  · rw [cosShortLong]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_ofNat]
    calc _ ≤ (17 / 10 + 1 * (39 / 10) / (2 * (11 / 20)) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [edgeCosine]
  · rw [cosMiddleLong]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_one, norm_div, norm_mul, norm_mul, norm_ofNat, norm_pow]
    calc _ ≤ (1 + 1 ^ 2 * (39 / 10) / (2 * (11 / 20)) : ℝ) := by gcongr
      _ ≤ _ := by norm_num [edgeCosine]

/-- A quarter of `(1 - x)²` bounds the denominator for a real product `x = z v`, as soon as the
excess of the cosine over one is at most `3/8 (z + 1/z - 2)`. -/
theorem real_product_denominator {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) {t : ℂ}
    (ht : 8 * z * (t.re - 1) ≤ 3 * (1 - z) ^ 2) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    1 / 4 * (1 - z * v) ^ 2 ≤ ‖1 - 2 * t * z * v + (z : ℂ) ^ 2 * (v : ℂ) ^ 2‖ := by
  refine le_trans ?_ (re_le_norm _)
  have e : (1 - 2 * t * z * v + (z : ℂ) ^ 2 * (v : ℂ) ^ 2).re =
      (1 - z * v) ^ 2 - 2 * (z * v) * (t.re - 1) := by
    have : (1 - 2 * t * z * v + (z : ℂ) ^ 2 * (v : ℂ) ^ 2) =
        ((1 + (z * v) ^ 2 : ℝ) : ℂ) - ((2 * (z * v) : ℝ) : ℂ) * t := by push_cast; ring
    rw [this, sub_re, re_ofReal_mul, ofReal_re]
    ring
  rw [e]
  obtain ⟨hv₀, hv₁⟩ := hv
  -- monotonicity of `(1 - x)² / x`
  have k : v * (1 - z) ^ 2 ≤ (1 - z * v) ^ 2 := by
    have : (1 - z * v) ^ 2 - v * (1 - z) ^ 2 = (1 - v) * (1 - z ^ 2 * v) := by ring
    have h1 : z ^ 2 * v ≤ 1 :=
      (mul_le_of_le_one_right (sq_nonneg z) hv₁).trans (pow_le_one₀ hz₀.le hz₁)
    have := mul_nonneg (sub_nonneg.2 hv₁) (sub_nonneg.2 h1)
    linarith
  have := mul_le_mul_of_nonneg_left ht hv₀
  linarith

/-- The first pair: both lengths are real. -/
theorem edge_short_middle {M : ℝ} (hM : 0 < M) {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 < r)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    edgeFactor * (1 - ‖decay (r * M) * decay M‖ * v) ^ 2 ≤
      ‖1 - 2 * cosShortMiddle r w * (decay (r * M) * decay M) * v +
        (decay (r * M) * decay M) ^ 2 * (v : ℂ) ^ 2‖ := by
  -- the real decay factors
  have real : ∀ {q : ℝ}, 0 < q → ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ decay (q : ℂ) = e ∧
      1 / e = √(1 + q ^ 2 / 4) + q / 2 ∧ e = √(1 + q ^ 2 / 4) - q / 2 := by
    intro q hq
    have hs := Real.sq_sqrt (show 0 ≤ 1 + q ^ 2 / 4 by positivity)
    have h2 : q / 2 < √(1 + q ^ 2 / 4) := Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg q, hq])
    have h3 : √(1 + q ^ 2 / 4) ≤ 1 + q / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      linarith
    refine ⟨√(1 + q ^ 2 / 4) - q / 2, by linarith, by linarith, ?_, ?_, rfl⟩
    · rw [decay, Real.sqrt_eq_rpow, ofReal_sub, ofReal_cpow (by positivity)]
      push_cast
      rfl
    · rw [div_eq_iff (by linarith)]
      linarith
  obtain ⟨e₁, p₁, l₁, d₁, i₁, j₁⟩ := real (mul_pos h₀ hM)
  obtain ⟨e₂, p₂, l₂, d₂, i₂, j₂⟩ := real hM
  rw [ofReal_mul] at d₁
  have hp : 0 < e₁ * e₂ := by positivity
  have hl : e₁ * e₂ ≤ 1 := (mul_le_of_le_one_right p₁.le l₂).trans l₁
  rw [d₁, d₂, ← ofReal_mul, norm_real, Real.norm_of_nonneg hp.le, edgeFactor]
  refine real_product_denominator hp hl ?_ hv
  -- `z + 1/z - 2 = 2 (cosh U - 1)`
  have a : e₁ * (√(1 + (r * M) ^ 2 / 4) + r * M / 2) = 1 := by rw [← i₁]; field_simp
  have b : e₂ * (√(1 + M ^ 2 / 4) + M / 2) = 1 := by rw [← i₂]; field_simp
  have hc1 : 1 ≤ √(1 + (r * M) ^ 2 / 4) := Real.one_le_sqrt.2 (by linarith [sq_nonneg (r * M)])
  have hc2 : 1 ≤ √(1 + M ^ 2 / 4) := Real.one_le_sqrt.2 (by linarith [sq_nonneg M])
  have hsq : √(1 + M ^ 2 / 4) ^ 2 = 1 + M ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hx := h.excess
  generalize √(1 + (r * M) ^ 2 / 4) = c₁ at *
  generalize √(1 + M ^ 2 / 4) = c₂ at *
  have hz : (1 - e₁ * e₂) ^ 2 = e₁ * e₂ * (2 * (c₁ * c₂ + r * M ^ 2 / 4 - 1)) := by
    have ab : (e₁ * e₂) * ((c₁ + r * M / 2) * (c₂ + M / 2)) = 1 := by
      calc _ = (e₁ * (c₁ + r * M / 2)) * (e₂ * (c₂ + M / 2)) := by ring
        _ = 1 := by rw [a, b, one_mul]
    have hz' : e₁ * e₂ = (c₁ - r * M / 2) * (c₂ - M / 2) := by rw [j₁, j₂]
    linear_combination (e₁ * e₂) * hz' - ab
  rw [hz]
  have t0 : (cosShortMiddle r w).re - 1 ≤ (w.re - 1) * (1 + r * (w.re + 1) / 2) := by
    have e : cosShortMiddle r w = w - ((r / 2 : ℝ) : ℂ) * (1 - w ^ 2) := by
      rw [cosShortMiddle]; push_cast; ring
    rw [e, sub_re, re_ofReal_mul, sub_re, one_re, pow_two, mul_re]
    have := mul_nonneg h₀.le (mul_self_nonneg w.im)
    linarith
  have g : 4 * ((cosShortMiddle r w).re - 1) ≤ 3 * (c₁ * c₂ + r * M ^ 2 / 4 - 1) := by
    have c12 : c₂ ≤ c₁ * c₂ := le_mul_of_one_le_left (by linarith) hc1
    have rM : 0 ≤ r * M ^ 2 := by positivity
    have hre := h.re_ge
    have hre' := h.re_le
    rcases le_total w.re 1 with hw | hw
    · have : 0 ≤ r * (w.re + 1) := mul_nonneg h₀.le (by linarith)
      have := mul_nonneg (sub_nonneg.2 hw) (show 0 ≤ 1 + r * (w.re + 1) / 2 by linarith)
      linarith
    · have hM' : r * M ^ 2 / 4 = r * ((c₂ - 1) * (c₂ + 1)) := by linear_combination -r * hsq
      have k₁ : 1 + r * (w.re + 1) / 2 ≤ 1 + 2 * r := by
        have := mul_le_mul_of_nonneg_left hre' h₀.le
        linarith
      have k₂ := mul_le_mul_of_nonneg_left k₁ (sub_nonneg.2 hw)
      have k₃ := mul_le_mul_of_nonneg_right hx (show 0 ≤ 1 + 2 * r by linarith)
      have k₄ : r * ((c₂ - 1) * 2) ≤ r * ((c₂ - 1) * (c₂ + 1)) := by
        have := sub_nonneg.2 hc2
        gcongr
        linarith
      have k₅ : 0 ≤ (c₂ - 1) * (1 + 2 * r) := mul_nonneg (by linarith) (by linarith)
      rw [hM']
      linarith
  have := mul_le_mul_of_nonneg_left g hp.le
  linarith

/-- If `z = ρ exp (-i V)` with `cos V ≥ 27/50` and `Re t ≤ 9/20`, the denominator is at least
`(27/50) (1 - ρ v)²`. -/
theorem turned_denominator {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 27 / 50 ≤ Real.cos V) {z t : ℂ}
    (hz : z = ρ * exp (((-V : ℝ) : ℂ) * I)) (ht : t.re ≤ 9 / 20) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    27 / 50 * (1 - ‖z‖ * v) ^ 2 ≤ ‖1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2‖ := by
  have hn : ‖z‖ = ρ := by
    rw [hz, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hρ]
  have hx : 0 ≤ ρ * v := mul_nonneg hρ hv.1
  have hu : exp (V * I) * exp (((-V : ℝ) : ℂ) * I) = 1 := by
    rw [← exp_add]; simp
  have e : exp (V * I) * (1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2) =
      exp (V * I) - ((2 * (ρ * v) : ℝ) : ℂ) * t +
        (((ρ * v) ^ 2 : ℝ) : ℂ) * exp (((-V : ℝ) : ℂ) * I) := by
    rw [hz]
    push_cast at hu ⊢
    linear_combination (-2 * t * ρ * v + ρ ^ 2 * v ^ 2 * exp (-V * I)) * hu
  have hn' : ‖exp (V * I) * (1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2)‖ =
      ‖1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2‖ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  rw [← hn', hn, e]
  refine le_trans ?_ (re_le_norm _)
  rw [add_re, sub_re, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re,
    Real.cos_neg]
  have h1 := mul_le_mul_of_nonneg_left ht hx
  have h2 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 1 + (ρ * v) ^ 2 by positivity)
  linarith

/-- The decay factors of a real and of the long length. -/
theorem EdgeAngle.long_decay {M : ℝ} (hM : 0 < M) {w : ℂ} (h : EdgeAngle M w) {r : ℝ}
    (h₀ : 0 ≤ r) (h₁ : r ≤ 1) {q : ℝ} (hq : 0 < q) : ∃ ρ V : ℝ, 0 ≤ ρ ∧ 27 / 50 ≤ Real.cos V ∧
      decay q * decay (longRatio r w * M) = ρ * exp (((-V : ℝ) : ℂ) * I) := by
  have a := h.long_re h₀ h₁
  have b := h.long_im h₀ h₁
  have pq : 0 < (q : ℂ).re := by simpa using hq
  have pL : 0 < (longRatio r w * M).re := by rw [re_mul_ofReal]; positivity
  obtain ⟨u₁, v₁, hu₁, hv₁, e₁, d₁⟩ := exists_rapidity_of_re_pos pq
  obtain ⟨u₂, v₂, hu₂, hv₂, e₂, d₂⟩ := exists_rapidity_of_re_pos pL
  have hv0 : v₁ = 0 := by
    have : (q : ℂ).im = 2 * (Real.cosh u₁ * Real.sin v₁) := by rw [e₁, two_sinh_im]
    rw [ofReal_im] at this
    have hs : Real.sin v₁ = 0 := by
      have hc := Real.cosh_pos u₁
      have h' : Real.cosh u₁ * Real.sin v₁ = 0 := by linarith
      exact (mul_eq_zero.1 h').resolve_left hc.ne'
    obtain ⟨k₁, k₂⟩ := abs_lt.1 hv₁
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 hs
  refine ⟨Real.exp (-u₁) * Real.exp (-u₂), v₂, by positivity, ?_, ?_⟩
  · have c₂ : 0 < Real.cos v₂ := Real.cos_pos_of_mem_Ioo (abs_lt.1 hv₂)
    have hi : (longRatio r w * M).im = 2 * (Real.cosh u₂ * Real.sin v₂) := by
      rw [e₂, two_sinh_im]
    have hr : (longRatio r w * M).re = 2 * (Real.sinh u₂ * Real.cos v₂) := by
      rw [e₂, two_sinh_re]
    rw [im_mul_ofReal] at hi
    rw [re_mul_ofReal] at hr
    have k : |(longRatio r w).im * M| ≤ 17 / 11 * ((longRatio r w).re * M) := by
      rw [abs_mul, abs_of_pos hM]
      have := mul_le_mul_of_nonneg_right a hM.le
      have := mul_le_mul_of_nonneg_right b hM.le
      linarith
    have C := Real.cosh_pos u₂
    rw [hi, hr, abs_mul, abs_mul, abs_of_pos C, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at k
    have k' : Real.cosh u₂ * |Real.sin v₂| ≤ Real.cosh u₂ * (17 / 11 * Real.cos v₂) := by
      have := mul_le_mul_of_nonneg_right (Real.sinh_lt_cosh u₂).le c₂.le
      linarith
    have k'' := le_of_mul_le_mul_left k' C
    have hsq := pow_le_pow_left₀ (abs_nonneg _) k'' 2
    rw [sq_abs, mul_pow] at hsq
    have := Real.sin_sq_add_cos_sq v₂
    refine le_of_sq_le_sq ?_ c₂.le
    linarith
  · rw [d₁, d₂, hv0, ofReal_mul, ofReal_exp, ofReal_exp, ← exp_add, ← exp_add, ← exp_add]
    push_cast
    ring_nf

/-- The two cosines with the long length have real part at most `9/20`. -/
theorem EdgeAngle.cos_re_le {M : ℝ} {w : ℂ} (h : EdgeAngle M w) {r : ℝ}
    (h₀ : 0 < r) (h₁ : r ≤ 1) :
    (cosShortLong r w).re ≤ 9 / 20 ∧ (cosMiddleLong r w).re ≤ 9 / 20 := by
  have a := h.long_re h₀.le h₁
  have hl : 0 < (longRatio r w).re := by linarith
  have hL0 : longRatio r w ≠ 0 := by
    intro e
    rw [e, zero_re] at hl
    exact lt_irrefl _ hl
  have hr2 : 0 ≤ 1 - r ^ 2 := by linarith [pow_le_one₀ (n := 2) h₀.le h₁]
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have inv0 : 0 ≤ ((longRatio r w)⁻¹).re := by
    rw [inv_re]
    exact div_nonneg hl.le (normSq_nonneg _)
  have inv1 : ((longRatio r w)⁻¹).re ≤ 1 / (longRatio r w).re := by
    rw [inv_re, div_le_div_iff₀ (normSq_pos.2 hL0) hl, normSq_apply]
    linarith [mul_self_nonneg (longRatio r w).im]
  constructor
  · have e : cosShortLong r w = ((-(1 / (2 * r)) : ℝ) : ℂ) * longRatio r w +
        (((1 - r ^ 2) / (2 * r) : ℝ) : ℂ) * (longRatio r w)⁻¹ := by
      rw [cosShortLong]
      push_cast
      field_simp
      rw [longRatio]
      ring
    rw [e, add_re, re_ofReal_mul, re_ofReal_mul]
    have k := mul_le_mul_of_nonneg_left inv1 (show 0 ≤ (1 - r ^ 2) / (2 * r) by positivity)
    refine (add_le_add_right k _).trans ?_
    have hw : (longRatio r w).re = 1 + r * w.re := by
      rw [longRatio, add_re, one_re, re_ofReal_mul]
    rw [hw] at hl ⊢
    have : -(1 / (2 * r)) * (1 + r * w.re) + (1 - r ^ 2) / (2 * r) * (1 / (1 + r * w.re)) =
        -(2 * w.re + r * w.re ^ 2 + r) / (2 * (1 + r * w.re)) := by
      field_simp
      ring
    rw [this, div_le_iff₀ (by positivity)]
    have p : 0 ≤ r * ((w.re + 9 / 20) ^ 2 + 1 / 2) := by positivity
    have := h.re_ge
    linarith
  · have e : cosMiddleLong r w = ((-(1 / 2) : ℝ) : ℂ) * longRatio r w +
        ((-((1 - r ^ 2) / 2) : ℝ) : ℂ) * (longRatio r w)⁻¹ := by
      rw [cosMiddleLong]
      push_cast
      field_simp
      rw [longRatio]
      ring
    rw [e, add_re, re_ofReal_mul, re_ofReal_mul]
    have := mul_nonneg hr2 inv0
    linarith

/-- Four fields of the estimate give the remainder with the constant of the angular domain. -/
theorem edge_pair {m : ℝ} (hm₀ : 0 < m) {Q₁ Q₂ t : ℂ}
    (h₁ : ‖1 - decay Q₁ ^ 2‖ ≤ 2) (h₂ : ‖1 - decay Q₂ ^ 2‖ ≤ 2) (h₁' : ‖1 - decay Q₁ ^ 2‖ ≤ 2 * m)
    (hz : ‖decay Q₁ * decay Q₂‖ ≤ 1 - m / 5) (ht : ‖t‖ ≤ edgeCosine)
    (hD : ∀ v ∈ Set.Icc (0 : ℝ) 1, edgeFactor * (1 - ‖decay Q₁ * decay Q₂‖ * v) ^ 2 ≤
      ‖1 - 2 * t * (decay Q₁ * decay Q₂) * v + (decay Q₁ * decay Q₂) ^ 2 * (v : ℂ) ^ 2‖) :
    PairBound Q₁ Q₂ t edgeFactor (m / 5) edgeCosine edgeRemainder := by
  refine .of_denominator (μ := 4 * m) (by norm_num [edgeFactor]) (by positivity) (by positivity)
    h₁ h₂ ?_ hz ht hD ?_
  · rw [norm_mul]
    calc _ ≤ 2 * m * 2 := by gcongr
      _ = _ := by ring
  · rw [edgeCosine, edgeFactor, edgeRemainder]
    field_simp
    norm_num

/-- **The electron estimates for a complex angular variable.** -/
theorem edge_pairs {M : ℝ} (hM : 0 < M) {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 < r)
    (h₁ : r ≤ 1) :
    PairBound (r * M) M (cosShortMiddle r w) edgeFactor (min 1 M / 5) edgeCosine edgeRemainder ∧
      PairBound (r * M) (longRatio r w * M) (cosShortLong r w) edgeFactor (min 1 M / 5) edgeCosine
        edgeRemainder ∧
      PairBound M (longRatio r w * M) (cosMiddleLong r w) edgeFactor (min 1 M / 5) edgeCosine
        edgeRemainder := by
  have hm₀ : 0 < min 1 M := lt_min one_pos hM
  have hm₁ : min 1 M ≤ 1 := min_le_left _ _
  have hmM : min 1 M ≤ M := min_le_right _ _
  have hq := mul_pos h₀ hM
  have b₃ := norm_shrink_middle_le hM
  have b₄ : ‖1 - decay (r * M) ^ 2‖ ≤ 2 * min 1 M := by
    have := norm_shrink_middle_le hq
    rw [ofReal_mul] at this
    refine this.trans ?_
    gcongr
    exact mul_le_of_le_one_left hM.le h₁
  generalize min 1 M = m at *
  have pq : 0 < ((r : ℂ) * M).re := by rw [← ofReal_mul, ofReal_re]; exact hq
  have pM : 0 < (M : ℂ).re := by simpa using hM
  have hL := h.long_re h₀.le h₁
  have l₁ : 11 / 20 * m ≤ (longRatio r w * M).re := by
    rw [re_mul_ofReal]
    calc _ ≤ 11 / 20 * M := by gcongr
      _ ≤ _ := by gcongr
  have pL : 0 < (longRatio r w * M).re := lt_of_lt_of_le (by positivity) l₁
  obtain ⟨t₁, t₂, t₃⟩ := edge_cosines h h₀.le h₁
  obtain ⟨c₂, c₃⟩ := h.cos_re_le h₀ h₁
  have b₀ := norm_shrink_le (norm_decay_le_one pq)
  have b₁ := norm_shrink_le (norm_decay_le_one pM)
  have b₂ := norm_shrink_le (norm_decay_le_one pL)
  have hmm := mul_le_of_le_one_right hm₀.le hm₁
  have z₁ : ‖decay ((r : ℂ) * M) * decay M‖ ≤ 1 - m / 5 :=
    norm_product_le pq pM hm₀.le (by rw [ofReal_re]; exact hmM) (by linarith)
  have z₂ : ‖decay ((r : ℂ) * M) * decay (longRatio r w * M)‖ ≤ 1 - m / 5 :=
    norm_product_le pq pL (by positivity) l₁ (by linarith)
  have z₃ : ‖decay (M : ℂ) * decay (longRatio r w * M)‖ ≤ 1 - m / 5 :=
    norm_product_le pM pL (by positivity) l₁ (by linarith)
  have k : ∀ y : ℝ, edgeFactor * y ^ 2 ≤ 27 / 50 * y ^ 2 := by
    intro y
    have : edgeFactor ≤ 27 / 50 := by norm_num [edgeFactor]
    gcongr
  refine ⟨edge_pair hm₀ b₀ b₁ b₄ z₁ t₁ fun v hv ↦ edge_short_middle hM h h₀ hv,
    edge_pair hm₀ b₀ b₂ b₄ z₂ t₂ fun v hv ↦ (k _).trans ?_,
    edge_pair hm₀ b₁ b₂ b₃ z₃ t₃ fun v hv ↦ (k _).trans ?_⟩
  · obtain ⟨ρ, V, hρ, hV, e⟩ := h.long_decay hM h₀.le h₁ hq
    rw [ofReal_mul] at e
    exact turned_denominator hρ hV e c₂ hv
  · obtain ⟨ρ, V, hρ, hV, e⟩ := h.long_decay hM h₀.le h₁ hM
    exact turned_denominator hρ hV e c₃ hv

end QED.FourLoop.SetFourA.Num.Bound
