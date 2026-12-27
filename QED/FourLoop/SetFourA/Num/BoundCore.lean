/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundPairs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The electron estimates near ratio zero

The ratio `r` lies in an ellipse around `[0, a]` with `a ≤ 1` and `a M ≤ 1`, so its real part can be
slightly negative and the short length `r M` has a decay factor of modulus slightly above one. The
estimates `PairBound` hold for the three pairs (`core_pairs`).
-/

@[expose] public section

open Complex ComplexConjugate

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The box which contains the ellipse of parameter `9/4` around `[0, a]`. -/
structure CoreRatio (a : ℝ) (r : ℂ) : Prop where
  /-- Lower bound of the real part. -/
  re_ge : -(9 / 50 * a) ≤ r.re
  /-- Bound of the imaginary part. -/
  im_le : |r.im| ≤ 23 / 50 * a
  /-- Bound of the modulus. -/
  norm_le : ‖r‖ ≤ 59 / 50 * a

theorem CoreRatio.conj {a : ℝ} {r : ℂ} (h : CoreRatio a r) : CoreRatio a (conj r) :=
  ⟨by simpa using h.re_ge, by simpa using h.im_le, by simpa using h.norm_le⟩

theorem sinh_le_mul_cosh {y : ℝ} (h₀ : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t ↦ t * Real.cosh t - Real.sinh t) (t * Real.sinh t) t := by
    intro t
    refine (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
      (Real.hasDerivAt_sinh t)).congr_deriv ?_
    simp only [id]
    ring
  have hm : MonotoneOn (fun t ↦ t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hd t).deriv]
    exact mul_nonneg ht.le (Real.sinh_nonneg_iff.2 ht.le)
  have := hm Set.self_mem_Ici (Set.mem_Ici.2 h₀) h₀
  simp only [Real.sinh_zero, zero_mul, sub_zero] at this
  linarith

/-- `cosh y ≤ 1 / (1 - y² / 2)`, with a rational bound `s` of `y² / 2`. -/
theorem cosh_le_inv {y s : ℝ} (hs : y ^ 2 / 2 ≤ s) (hs₁ : s < 1) :
    Real.cosh y ≤ 1 / (1 - s) := by
  refine (Real.cosh_le_exp_half_sq y).trans ((Real.exp_le_exp.2 hs).trans ?_)
  rw [one_div, ← inv_inv (Real.exp s), ← Real.exp_neg]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-s)])

theorem core_angle {m : ℝ} (hm₀ : 0 < m) (hm₁ : m ≤ 1) {u v y : ℝ} (hv : |v| < Real.pi / 2)
    (hy : 0 ≤ y) (hy' : y ≤ 23 / 50 * m) (e : y = 2 * (Real.cosh u * Real.sin v)) :
    0 ≤ v ∧ v ≤ 6 / 25 * m := by
  have hpi := Real.pi_gt_d2
  obtain ⟨k₁, k₂⟩ := abs_lt.1 hv
  have hc := Real.one_le_cosh u
  have s0 : 0 ≤ Real.sin v := by
    have : 0 ≤ Real.cosh u * Real.sin v := by linarith
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have v0 : 0 ≤ v := by
    by_contra h
    have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 h) (by linarith)
    linarith
  have s1 : Real.sin v ≤ 23 / 100 * m := by
    have := mul_le_mul_of_nonneg_right hc s0
    linarith
  refine ⟨v0, ?_⟩
  by_contra h
  have h' := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 6 / 25 * m) (by linarith) k₂.le
    (not_le.1 h).le
  have hx := Real.sin_gt_sub_cube (x := 6 / 25 * m) (by positivity)
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm₀.le hm₁
  have hm3 : m ^ 3 ≤ m := by
    calc m ^ 3 = m ^ 2 * m := by ring
      _ ≤ 1 * m := by gcongr
      _ = m := one_mul m
  have : (6 / 25 * m) ^ 3 = 216 / 15625 * m ^ 3 := by ring
  rw [this] at hx
  linarith

theorem core_cos {m : ℝ} (hm₁ : m ≤ 1) {v : ℝ} (h : 0 ≤ v) (h' : v ≤ 6 / 25 * m) :
    97 / 100 ≤ Real.cos v := by
  have := Real.one_sub_sq_div_two_le_cos (x := v)
  have : v ^ 2 ≤ (6 / 25) ^ 2 := by
    have : v ≤ 6 / 25 := by linarith
    gcongr
  linarith

theorem core_short {m : ℝ} (hm₀ : 0 < m) {u v : ℝ} (hc : 97 / 100 ≤ Real.cos v)
    (h : -(9 / 50 * m) ≤ 2 * (Real.sinh u * Real.cos v)) : -(1 / 10 * m) ≤ u := by
  by_contra hn
  have h1 := Real.sinh_lt_sinh.2 (not_le.1 hn)
  rw [Real.sinh_neg] at h1
  have h2 : 1 / 10 * m ≤ Real.sinh (1 / 10 * m) := Real.self_le_sinh_iff.2 (by positivity)
  have h3 : Real.sinh u ≤ -(1 / 10 * m) := by linarith
  have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Real.cos v by linarith)
  have := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 / 10 * m by positivity)
  linarith

theorem core_long {m : ℝ} (hm₀ : 0 < m) (hm₁ : m ≤ 1) {u v : ℝ} (hu : 0 < u)
    (h : 41 / 50 * m ≤ 2 * (Real.sinh u * Real.cos v)) : 7 / 20 * m ≤ u := by
  by_contra hn
  have h1 := Real.sinh_lt_sinh.2 (not_le.1 hn)
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm₀.le hm₁
  have h2 := sinh_le_mul_cosh (y := 7 / 20 * m) (by positivity)
  have h3 := cosh_le_inv (y := 7 / 20 * m) (s := 1 / 10) (by rw [mul_pow]; linarith) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 7 / 20 * m by positivity)
  have h5 := mul_le_of_le_one_right (Real.sinh_nonneg_iff.2 hu.le) (Real.cos_le_one v)
  linarith

theorem core_tanh {m U : ℝ} (hm₀ : 0 < m) (hm₁ : m ≤ 1) (hU : 1 / 8 * m ≤ U) :
    31 / 250 * m * Real.cosh U ≤ Real.sinh U := by
  have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm₀.le hm₁
  have p := Real.sinh_nonneg_iff.2 (sub_nonneg.2 hU)
  rw [Real.sinh_sub] at p
  have q₁ : 1 / 8 * m ≤ Real.sinh (1 / 8 * m) := Real.self_le_sinh_iff.2 (by positivity)
  have q₂ : Real.cosh (1 / 8 * m) ≤ 125 / 124 :=
    (cosh_le_inv (s := 1 / 125) (by rw [mul_pow]; linarith) (by norm_num)).trans (by norm_num)
  have q₄ : 0 ≤ Real.sinh U := Real.sinh_nonneg_iff.2 (le_trans (by positivity) hU)
  have r₁ := mul_le_mul_of_nonneg_left q₁ (Real.cosh_pos U).le
  have r₂ := mul_le_mul_of_nonneg_left q₂ q₄
  linarith

theorem core_half {m U V : ℝ} (hm₀ : 0 < m) (hm₁ : m ≤ 1) (hU : 1 / 8 * m ≤ U) (hV₀ : 0 ≤ V)
    (hV : V ≤ 6 / 25 * m) : Real.cosh U * Real.sin V * Real.cos longTurnBound ≤
      Real.sinh U * Real.cos V * Real.sin longTurnBound := by
  have hpi := Real.pi_gt_d2
  obtain ⟨c₁, c₂⟩ := longTurn_bounds
  have c₀ : 0 ≤ Real.cos longTurnBound := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> rw [longTurnBound] <;> linarith
  have s₀ : 0 ≤ Real.sin V := Real.sin_nonneg_of_nonneg_of_le_pi hV₀ (by linarith)
  have s₁ : Real.sin V ≤ 6 / 25 * m := (Real.sin_le hV₀).trans hV
  have s₂ := core_cos hm₁ hV₀ hV
  have q₃ := Real.cosh_pos U
  have q₄ : 0 ≤ Real.sinh U := Real.sinh_nonneg_iff.2 (le_trans (by positivity) hU)
  have t₁ := core_tanh hm₀ hm₁ hU
  have hp := mul_pos q₃ hm₀
  calc _ ≤ Real.cosh U * (6 / 25 * m) * (3 / 8) := by gcongr
    _ ≤ 31 / 250 * m * Real.cosh U * (97 / 100) * (9 / 10) := by linarith
    _ ≤ _ := by gcongr

/-- The rapidities of a short and a long length in the core domain. -/
theorem core_rapidity {m : ℝ} (hm₀ : 0 < m) (hm₁ : m ≤ 1) {Q₁ Q₂ : ℂ}
    (a₁ : -(9 / 50 * m) ≤ Q₁.re) (b₁ : 0 ≤ Q₁.im) (b₁' : Q₁.im ≤ 23 / 50 * m)
    (hn : ‖Q₁‖ ≤ 59 / 50 * m) (a₂ : 41 / 50 * m ≤ Q₂.re) (b₂ : 0 ≤ Q₂.im)
    (b₂' : Q₂.im ≤ 23 / 50 * m) :
    ((decay Q₁ * decay Q₂)⁻¹ ∈ Sector (2 * longTurnBound) ∧
      (decay Q₁ * decay Q₂)⁻¹ - 1 ∈ Sector (2 * longTurnBound) ∧
      decay Q₁ * decay Q₂ + (decay Q₁ * decay Q₂)⁻¹ - 2 ∈ Sector (2 * longTurnBound)) ∧
    ‖decay Q₁ * decay Q₂‖ ≤ 1 - m / 5 ∧ ‖1 - decay Q₁ ^ 2‖ ≤ 2 * m ∧
      decay Q₁ * decay Q₂ ≠ 0 := by
  have hpi := Real.pi_gt_d2
  have hs : 1 + Q₁ ^ 2 / 4 ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    have : (1 + Q₁ ^ 2 / 4).re = 1 + (Q₁.re ^ 2 - Q₁.im ^ 2) / 4 := by simp [pow_two]
    rw [this]
    have hi : Q₁.im ^ 2 ≤ 1 := pow_le_one₀ b₁ (by linarith)
    linarith [sq_nonneg Q₁.re]
  have hp₂ : 0 < Q₂.re := lt_of_lt_of_le (by positivity) a₂
  obtain ⟨u₁, v₁, hv₁, e₁, d₁⟩ := exists_rapidity hs
  obtain ⟨u₂, v₂, hu₂, hv₂, e₂, d₂⟩ := exists_rapidity_of_re_pos hp₂
  obtain ⟨v1, v1'⟩ := core_angle hm₀ hm₁ (u := u₁) hv₁ b₁ b₁' (by rw [e₁, two_sinh_im])
  obtain ⟨v2, v2'⟩ := core_angle hm₀ hm₁ (u := u₂) hv₂ b₂ b₂' (by rw [e₂, two_sinh_im])
  have hu₁ : -(1 / 10 * m) ≤ u₁ :=
    core_short hm₀ (core_cos hm₁ v1 v1') (by rwa [e₁, two_sinh_re] at a₁)
  have hu₂' : 7 / 20 * m ≤ u₂ := core_long hm₀ hm₁ hu₂ (by rwa [e₂, two_sinh_re] at a₂)
  have hU' : 1 / 8 * m ≤ (u₁ + u₂) / 2 := by linarith
  have hV' : (v₁ + v₂) / 2 ≤ 6 / 25 * m := by linarith
  have half := core_half hm₀ hm₁ hU' (by linarith) hV'
  have hzn : ‖decay Q₁ * decay Q₂‖ = Real.exp (-(u₁ + u₂)) := by
    rw [d₁, d₂, ← exp_add, norm_exp]
    congr 1
    simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have hd1 : ‖decay Q₁‖ ≤ 10 / 9 := by
    rw [d₁, norm_exp]
    have : (-((u₁ : ℂ) + v₁ * I)).re = -u₁ := by simp
    rw [this]
    refine (Real.exp_le_exp.2 (show -u₁ ≤ 1 / 10 by linarith)).trans ?_
    have := Real.add_one_le_exp (-(1 / 10 : ℝ))
    rw [← inv_inv (Real.exp (1 / 10)), ← Real.exp_neg]
    exact (inv_anti₀ (by norm_num) this).trans (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine sector_of_half_sum (U := (u₁ + u₂) / 2) (V := (v₁ + v₂) / 2)
      (by norm_num [longTurnBound]) (by rw [longTurnBound]; linarith) (by linarith)
      (by linarith) (by rw [longTurnBound]; linarith) half ?_
    rw [d₁, d₂, ← exp_add, ← exp_add]
    push_cast
    ring_nf
  · rw [hzn, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    have h1 : 1 + 1 / 4 * m ≤ u₁ + u₂ + 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - m / 5 by linarith)
    have h3 := mul_le_of_le_one_right hm₀.le hm₁
    linarith
  · have e : 1 - decay Q₁ ^ 2 = Q₁ * decay Q₁ := by
      have h1 : exp (u₁ + v₁ * I) * exp (-(u₁ + v₁ * I)) = 1 := by rw [← exp_add]; simp
      rw [d₁]
      conv_rhs => rw [e₁, sinh]
      linear_combination -h1
    rw [e, norm_mul]
    calc _ ≤ 59 / 50 * m * (10 / 9) := by gcongr
      _ ≤ _ := by linarith
  · rw [d₁, d₂]
    exact mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)

/-- Reflection of the denominator. -/
theorem norm_denominator_conj (t z : ℂ) (v : ℝ) :
    ‖1 - 2 * conj t * conj z * v + (conj z) ^ 2 * (v : ℂ) ^ 2‖ =
      ‖1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2‖ := by
  rw [← norm_conj (1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2)]
  simp [conj_two]

theorem decay_conj_of_slitPlane {Q : ℂ} (h : 1 + Q ^ 2 / 4 ∈ slitPlane) :
    decay (conj Q) = conj (decay Q) := by
  have hs := (mem_slitPlane_iff_arg.1 h).1
  have e : 1 + (conj Q) ^ 2 / 4 = conj (1 + Q ^ 2 / 4) := by simp [conj_four]
  have e' : conj (1 / 2 : ℂ) = 1 / 2 := by simp [conj_two]
  rw [decay, decay, e, conj_cpow _ _ hs, e', map_sub, map_div₀, conj_two]

/-- Bounded pairs are preserved by complex conjugation. -/
theorem PairBound.conj {Q₁ Q₂ t : ℂ} {κ ζ T Ω : ℝ} (h : PairBound Q₁ Q₂ t κ ζ T Ω)
    (h₁ : 1 + Q₁ ^ 2 / 4 ∈ slitPlane) (h₂ : 1 + Q₂ ^ 2 / 4 ∈ slitPlane) :
    PairBound (conj Q₁) (conj Q₂) (conj t) κ ζ T Ω := by
  have e₁ := decay_conj_of_slitPlane h₁
  have e₂ := decay_conj_of_slitPlane h₂
  have s : ∀ x : ℂ, 1 - conj x ^ 2 = conj (1 - x ^ 2) := fun x ↦ by simp
  have a : ∀ a z t : ℂ,
      angleRemainder (conj a) (conj z) (conj t) = conj (angleRemainder a z t) := by
    intro a z t
    rw [angleRemainder, angleRemainder, map_mul]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp [conj_two, conj_four]
  refine ⟨?_, ?_, ?_, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [e₁, s, norm_conj]; exact h.shrink_left
  · rw [e₂, s, norm_conj]; exact h.shrink_right
  · rw [e₁, e₂, ← map_mul, norm_conj]; exact h.product
  · rw [norm_conj]; exact h.cosine
  · rw [e₁, e₂, ← map_mul, norm_conj, norm_denominator_conj]; exact h.denominator v hv
  · rw [e₁, e₂, ← map_mul, s, s, ← map_mul, a, norm_conj]; exact h.remainder

theorem coreFactor_le {θ : ℝ} (h₀ : 0 ≤ θ) (h : θ ≤ 3) : coreFactor ≤ Real.cos (θ / 2) := by
  have : coreFactor = ratioFactor := by rw [coreFactor, ratioFactor]
  rw [this]
  exact ratioFactor_le_cos (by linarith) (by rw [turnBound]; linarith)

/-- A criterion for the sector of opening `longTurnBound`. -/
theorem mem_long_sector {x : ℂ} (h : 1 / 2 ≤ x.re) (h' : 0 ≤ x.im) (h'' : x.im ≤ 23 / 50) :
    x ∈ Sector longTurnBound := by
  have hpi := Real.pi_gt_d2
  obtain ⟨c₁, c₂⟩ := longTurn_bounds
  have d₀ : 0 < longTurnBound := by norm_num [longTurnBound]
  have d₁ : longTurnBound < Real.pi / 2 := by rw [longTurnBound]; linarith
  have c₀ : 0 < Real.cos longTurnBound := Real.cos_pos_of_mem_Ioo ⟨by linarith, d₁⟩
  rw [mem_sector_iff d₀ (by linarith)]
  refine ⟨h', ?_⟩
  calc _ ≤ 23 / 50 * (3 / 8 : ℝ) := by gcongr
    _ ≤ 1 / 2 * (9 / 10 : ℝ) := by norm_num
    _ ≤ _ := by gcongr

theorem CoreRatio.scaled {a : ℝ} {r : ℂ} (hr : CoreRatio a r) (ha : 0 < a) (ha₁ : a ≤ 1) {w : ℝ}
    (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    -(9 / 50) ≤ r.re * w ∧ |r.im * w| ≤ 23 / 50 := by
  have hre := hr.re_ge
  have him := hr.im_le
  constructor
  · have := mul_le_mul_of_nonneg_right hre h₀
    have : a * w ≤ 1 := (mul_le_of_le_one_right ha.le h₁).trans ha₁
    linarith
  · rw [abs_mul, abs_of_nonneg h₀]
    calc _ ≤ 23 / 50 * a * w := by gcongr
      _ = 23 / 50 * (a * w) := by ring
      _ ≤ 23 / 50 * 1 := by gcongr; exact (mul_le_of_le_one_right ha.le h₁).trans ha₁
      _ = _ := mul_one _

theorem longRatio_re (r : ℂ) (w : ℝ) : (longRatio r w).re = 1 + r.re * w := by
  rw [longRatio, add_re, one_re, re_mul_ofReal]

theorem longRatio_im (r : ℂ) (w : ℝ) : (longRatio r w).im = r.im * w := by
  rw [longRatio, add_im, one_im, im_mul_ofReal, zero_add]

theorem norm_one_sub_sq_le {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : ‖(1 - (w : ℂ) ^ 2)‖ ≤ 1 := by
  have : (1 - (w : ℂ) ^ 2) = ((1 - w ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : w ^ 2 ≤ 1 := pow_le_one₀ h₀ h₁
  rw [this, norm_real, Real.norm_of_nonneg (by linarith)]
  linarith [sq_nonneg w]

/-- The two cosines with the short length, near ratio zero. -/
theorem core_cosine_sectors {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {r : ℂ} (hr : CoreRatio a r)
    (hi : 0 ≤ r.im) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    1 - cosShortMiddle r w ∈ Sector longTurnBound ∧
      1 - cosShortLong r w ∈ Sector longTurnBound := by
  obtain ⟨p₁, -⟩ := hr.scaled ha ha₁ h₀ h₁
  set μ := (1 + w) / 2 with hμ
  have cw : ((1 + w) / 2 : ℂ) = (μ : ℂ) := by rw [hμ]; push_cast; ring
  have hμ₁ : μ ≤ 1 := by linarith
  have hμp : 0 ≤ μ := by linarith
  obtain ⟨p₂, p₃⟩ := hr.scaled ha ha₁ hμp hμ₁
  have p₄ := (le_abs_self _).trans p₃
  have hL : (0 : ℝ) < (longRatio r w).re := by rw [longRatio_re]; linarith
  have hL0 : longRatio r w ≠ 0 := by
    intro h
    rw [h, zero_re] at hL
    exact lt_irrefl _ hL
  constructor
  · rw [one_sub_cosShortMiddle, cw]
    have : (1 - w : ℂ) = ((1 - w : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    refine sector_smul (by linarith) (mem_long_sector ?_ ?_ ?_)
    · rw [add_re, one_re, re_mul_ofReal]; linarith
    · rw [add_im, one_im, im_mul_ofReal]; positivity
    · rw [add_im, one_im, im_mul_ofReal]; linarith
  · rw [one_sub_cosShortLong hL0, cw]
    have : (1 + w : ℂ) = ((1 + w : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    refine sector_smul (by linarith) ?_
    have hn : 0 < normSq (longRatio r w) := normSq_pos.2 hL0
    have e : (1 + r * μ) / longRatio r w = (((normSq (longRatio r w))⁻¹ : ℝ) : ℂ) *
        ((1 + r * μ) * conj (longRatio r w)) := by
      rw [div_eq_mul_inv, inv_def]
      ring
    rw [e]
    have g₁ : ((1 + r * μ) * conj (longRatio r w)).re =
        1 + (r.re * μ + r.re * w) + (r.re ^ 2 + r.im ^ 2) * (μ * w) := by
      rw [mul_re, conj_re, conj_im, longRatio_re, longRatio_im, add_re, add_im, one_re, one_im,
        re_mul_ofReal, im_mul_ofReal]
      ring
    have g₂ : ((1 + r * μ) * conj (longRatio r w)).im = r.im * μ - r.im * w := by
      rw [mul_im, conj_re, conj_im, longRatio_re, longRatio_im, add_re, add_im, one_re, one_im,
        re_mul_ofReal, im_mul_ofReal]
      ring
    have g₃ : 0 ≤ r.im * w := by positivity
    have g₄ : r.im * w ≤ r.im * μ := by gcongr; linarith
    refine sector_smul (inv_pos.2 hn).le (mem_long_sector ?_ ?_ ?_)
    · rw [g₁]
      have : 0 ≤ (r.re ^ 2 + r.im ^ 2) * (μ * w) := by positivity
      linarith
    · rw [g₂]; linarith
    · rw [g₂]; linarith

theorem core_long_ge {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {r : ℂ} (hr : CoreRatio a r)
    {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : 41 / 50 ≤ ‖longRatio r w‖ := by
  obtain ⟨p₁, -⟩ := hr.scaled ha ha₁ h₀ h₁
  refine le_trans ?_ (re_le_norm _)
  rw [longRatio_re]
  linarith

theorem core_disc {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {r : ℂ} (hr : CoreRatio a r)
    {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    ‖r ^ 2 * (1 - (w : ℂ) ^ 2) / (2 * longRatio r w)‖ ≤ 17 / 20 := by
  have hLn := core_long_ge ha ha₁ hr h₀ h₁
  have hrn : ‖r‖ ≤ 59 / 50 := by linarith [hr.norm_le]
  have h1w := norm_one_sub_sq_le h₀ h₁
  rw [norm_div, norm_mul, norm_mul, norm_ofNat, norm_pow]
  calc _ ≤ (59 / 50 : ℝ) ^ 2 * 1 / (2 * (41 / 50)) := by gcongr
    _ ≤ _ := by norm_num

/-- The electron cosines are at most two. -/
theorem core_cosines {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) {r : ℂ} (hr : CoreRatio a r)
    {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : ‖cosShortMiddle r w‖ ≤ coreCosine ∧
      ‖cosShortLong r w‖ ≤ coreCosine ∧ ‖cosMiddleLong r w‖ ≤ coreCosine := by
  have hLn := core_long_ge ha ha₁ hr h₀ h₁
  have hrn : ‖r‖ ≤ 59 / 50 := by linarith [hr.norm_le]
  have h1w := norm_one_sub_sq_le h₀ h₁
  have hwn : ‖(w : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg h₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [cosShortMiddle]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_mul, norm_ofNat]
    calc _ ≤ 1 + (59 / 50 : ℝ) * 1 / 2 := by gcongr
      _ ≤ _ := by norm_num [coreCosine]
  · rw [cosShortLong]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_ofNat]
    calc _ ≤ 1 + (59 / 50 : ℝ) * 1 / (2 * (41 / 50)) := by gcongr
      _ ≤ _ := by norm_num [coreCosine]
  · rw [cosMiddleLong]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_one, coreCosine]
    linarith [core_disc ha ha₁ hr h₀ h₁]

theorem decay_ne_zero {Q : ℂ} (h : 0 < Q.re) : decay Q ≠ 0 := by
  obtain ⟨u, v, -, -, -, e⟩ := exists_rapidity_of_re_pos h
  rw [e]
  exact exp_ne_zero _

/-- The denominator of the two long lengths near ratio zero. -/
theorem core_long_denominator {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (ha₁ : a ≤ 1)
    {r : ℂ} (hr : CoreRatio a r) (hi : 0 ≤ r.im) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    coreFactor * (1 - ‖decay M * decay (longRatio r w * M)‖ * v) ^ 2 ≤
      ‖1 - 2 * cosMiddleLong r w * (decay M * decay (longRatio r w * M)) * v +
        (decay M * decay (longRatio r w * M)) ^ 2 * (v : ℂ) ^ 2‖ := by
  have hpi := Real.pi_gt_d2
  have d₀ : 0 < longTurnBound := by norm_num [longTurnBound]
  have d₁ : longTurnBound < Real.pi / 2 := by rw [longTurnBound]; linarith
  have hsum : 2 * longTurnBound + longCosineTurn < Real.pi := by
    rw [longTurnBound, longCosineTurn]
    linarith
  have hδ : 0 < longCosineTurn := by norm_num [longCosineTurn]
  have k₂ : coreFactor ≤ Real.cos ((2 * longTurnBound + longCosineTurn) / 2) :=
    coreFactor_le (by linarith) (by norm_num [longTurnBound, longCosineTurn])
  refine (mul_le_mul_of_nonneg_right k₂ (sq_nonneg _)).trans ?_
  obtain ⟨p₁, p₂⟩ := hr.scaled ha ha₁ h₀ h₁
  have hLre : 0 < (longRatio r w).re := by rw [longRatio_re]; linarith
  have pM : 0 < (M : ℂ).re := by simpa using hM
  have pL : 0 < (longRatio r w * M).re := by rw [re_mul_ofReal]; positivity
  have hL : longRatio r w * M ∈ Sector longTurnBound := by
    rw [mul_comm]
    refine sector_smul hM.le (mem_long_sector ?_ ?_ ?_)
    · rw [longRatio_re]; linarith
    · rw [longRatio_im]; positivity
    · rw [longRatio_im]; exact (le_abs_self _).trans p₂
  obtain ⟨z₁, z₂, z₄⟩ := sector_of_lengths d₀ d₁ pM pL (ofReal_mem_sector _ hM.le) hL
  have hx' : exp (longCosineTurn * I) ∈ Sector longCosineTurn :=
    ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  have hrot : ∀ {x : ℂ}, x ∈ Sector (2 * longTurnBound) →
      exp (longCosineTurn * I) * x ∈ Sector (2 * longTurnBound + longCosineTurn) := by
    intro x hx
    rw [mul_comm (exp (longCosineTurn * I)) x]
    exact sector_mul (by linarith) hδ.le hsum hx hx'
  refine sector_le_norm_denominator (o := exp (longCosineTurn * I)) (by linarith) hsum.le
    (norm_exp_ofReal_mul_I _) (mul_ne_zero (decay_ne_zero pM) (decay_ne_zero pL)) hv.1 hv.2
    (hrot z₁) (hrot z₂) (hrot z₄) ?_
  rw [one_sub_cosMiddleLong]
  refine disc_mem_sector hδ (by norm_num [longTurnBound, longCosineTurn]) hsum
    ((core_disc ha ha₁ hr h₀ h₁).trans ?_)
  have := longTurn_values.2
  rw [ratioBound] at this
  norm_num at this
  linarith

/-- A denominator from the membership in one sector without rotation. -/
theorem core_denominator {z t : ℂ} (hz : z ≠ 0) (h : z⁻¹ ∈ Sector (2 * longTurnBound) ∧
      z⁻¹ - 1 ∈ Sector (2 * longTurnBound) ∧ z + z⁻¹ - 2 ∈ Sector (2 * longTurnBound))
    (ht : 1 - t ∈ Sector longTurnBound) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    coreFactor * (1 - ‖z‖ * v) ^ 2 ≤ ‖1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2‖ := by
  have hpi := Real.pi_gt_d2
  have d₀ : 0 < longTurnBound := by norm_num [longTurnBound]
  have d₁ : 2 * longTurnBound < Real.pi := by rw [longTurnBound]; linarith
  obtain ⟨x₁, x₂, x₃⟩ := h
  refine (mul_le_mul_of_nonneg_right (coreFactor_le (θ := 2 * longTurnBound) (by linarith)
    (by norm_num [longTurnBound])) (sq_nonneg _)).trans ?_
  exact sector_le_norm_denominator (o := 1) (by linarith) d₁.le norm_one hz hv.1 hv.2
    (by rwa [one_mul]) (by rwa [one_mul]) (by rwa [one_mul])
    (by rw [one_mul]; exact sector_mono d₀.le (by linarith) d₁ ht)

/-- Four fields of the estimate give the remainder with the constant of the core domain. -/
theorem core_pair {m : ℝ} (hm₀ : 0 < m) {Q₁ Q₂ t : ℂ}
    (h₁ : ‖1 - decay Q₁ ^ 2‖ ≤ 2) (h₂ : ‖1 - decay Q₂ ^ 2‖ ≤ 2) (h₁' : ‖1 - decay Q₁ ^ 2‖ ≤ 2 * m)
    (hz : ‖decay Q₁ * decay Q₂‖ ≤ 1 - m / 5) (ht : ‖t‖ ≤ coreCosine)
    (hD : ∀ v ∈ Set.Icc (0 : ℝ) 1, coreFactor * (1 - ‖decay Q₁ * decay Q₂‖ * v) ^ 2 ≤
      ‖1 - 2 * t * (decay Q₁ * decay Q₂) * v + (decay Q₁ * decay Q₂) ^ 2 * (v : ℂ) ^ 2‖) :
    PairBound Q₁ Q₂ t coreFactor (m / 5) coreCosine coreRemainder := by
  refine .of_denominator (μ := 4 * m) (by norm_num [coreFactor]) (by positivity) (by positivity)
    h₁ h₂ ?_ hz ht hD ?_
  · rw [norm_mul]
    calc _ ≤ 2 * m * 2 := by gcongr
      _ = _ := by ring
  · rw [coreCosine, coreFactor, coreRemainder]
    field_simp
    norm_num

theorem norm_shrink_middle_le {M : ℝ} (hM : 0 < M) :
    ‖1 - decay (M : ℂ) ^ 2‖ ≤ 2 * min 1 M := by
  have pM : 0 < (M : ℂ).re := by simpa using hM
  have a₂ := norm_decay_le_one pM
  rcases le_total 1 M with h | h
  · rw [min_eq_left h]
    linarith [norm_shrink_le a₂]
  · rw [min_eq_right h]
    refine (norm_shrink_le_norm pM a₂).trans ?_
    rw [norm_real, Real.norm_of_nonneg hM.le]
    linarith

/-- **The electron estimates near ratio zero**, for a ratio in the closed upper half plane. -/
theorem core_pairs_upper {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (ha₁ : a ≤ 1) (haM : a * M ≤ 1)
    {r : ℂ} (hr : CoreRatio a r) (hi : 0 ≤ r.im) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    PairBound (r * M) M (cosShortMiddle r w) coreFactor (min 1 M / 5) coreCosine coreRemainder ∧
      PairBound (r * M) (longRatio r w * M) (cosShortLong r w) coreFactor (min 1 M / 5) coreCosine
        coreRemainder ∧
      PairBound M (longRatio r w * M) (cosMiddleLong r w) coreFactor (min 1 M / 5) coreCosine
        coreRemainder := by
  have hm₀ : 0 < min 1 M := lt_min one_pos hM
  have hm₁ : min 1 M ≤ 1 := min_le_left _ _
  have hmM : min 1 M ≤ M := min_le_right _ _
  have ham : a * M ≤ min 1 M := le_min haM (mul_le_of_le_one_left hM.le ha₁)
  have b₃ := norm_shrink_middle_le hM
  generalize min 1 M = m at *
  have him := (le_abs_self _).trans hr.im_le
  obtain ⟨hw₁, -⟩ := hr.scaled ha ha₁ h₀ h₁
  -- the short length
  have q₁ : -(9 / 50 * m) ≤ (r * M).re := by
    have := mul_le_mul_of_nonneg_right hr.re_ge hM.le
    rw [re_mul_ofReal]; linarith
  have q₂ : 0 ≤ (r * M).im := by rw [im_mul_ofReal]; positivity
  have q₃ : (r * M).im ≤ 23 / 50 * m := by
    have := mul_le_mul_of_nonneg_right him hM.le
    rw [im_mul_ofReal]; linarith
  have q₄ : ‖r * M‖ ≤ 59 / 50 * m := by
    have := mul_le_mul_of_nonneg_right hr.norm_le hM.le
    rw [norm_mul, norm_real, Real.norm_of_nonneg hM.le]
    linarith
  -- the long length
  have l₁ : 41 / 50 * M ≤ (longRatio r w * M).re := by
    rw [re_mul_ofReal, longRatio_re]
    gcongr
    linarith
  have l₂ : 0 ≤ (longRatio r w * M).im := by rw [im_mul_ofReal, longRatio_im]; positivity
  have l₃ : (longRatio r w * M).im ≤ 23 / 50 * m := by
    rw [im_mul_ofReal, longRatio_im]
    calc r.im * w * M ≤ 23 / 50 * a * 1 * M := by gcongr
      _ ≤ _ := by linarith
  have pM : 0 < (M : ℂ).re := by simpa using hM
  have pL : 0 < (longRatio r w * M).re := lt_of_lt_of_le (by positivity) l₁
  obtain ⟨x, x₄, x₅, x₆⟩ := core_rapidity hm₀ hm₁ q₁ q₂ q₃ q₄ (Q₂ := (M : ℂ))
    (by rw [ofReal_re]; linarith) (by simp) (by rw [ofReal_im]; positivity)
  obtain ⟨y, y₄, -, y₆⟩ := core_rapidity hm₀ hm₁ q₁ q₂ q₃ q₄
    (Q₂ := longRatio r w * M) (by linarith) l₂ l₃
  obtain ⟨s₁, s₂⟩ := core_cosine_sectors ha ha₁ hr hi h₀ h₁
  obtain ⟨t₁, t₂, t₃⟩ := core_cosines ha ha₁ hr h₀ h₁
  have b₁ := norm_shrink_le (norm_decay_le_one pM)
  have b₂ := norm_shrink_le (norm_decay_le_one pL)
  have x₅' : ‖1 - decay (r * M) ^ 2‖ ≤ 2 := x₅.trans (by linarith)
  have z₃ : ‖decay (M : ℂ) * decay (longRatio r w * M)‖ ≤ 1 - m / 5 := by
    rw [mul_comm]
    refine norm_product_le pL pM hm₀.le (by rw [ofReal_re]; exact hmM) ?_
    have := mul_le_of_le_one_right hm₀.le hm₁
    linarith
  exact ⟨core_pair hm₀ x₅' b₁ x₅ x₄ t₁ fun v hv ↦ core_denominator x₆ x s₁ hv,
    core_pair hm₀ x₅' b₂ x₅ y₄ t₂ fun v hv ↦ core_denominator y₆ y s₂ hv,
    core_pair hm₀ b₁ b₂ b₃ z₃ t₃ fun v hv ↦ core_long_denominator hM ha ha₁ hr hi h₀ h₁ hv⟩

/-- **The electron estimates near ratio zero.** -/
theorem core_pairs {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (ha₁ : a ≤ 1) (haM : a * M ≤ 1)
    {r : ℂ} (hr : CoreRatio a r) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    PairBound (r * M) M (cosShortMiddle r w) coreFactor (min 1 M / 5) coreCosine coreRemainder ∧
      PairBound (r * M) (longRatio r w * M) (cosShortLong r w) coreFactor (min 1 M / 5) coreCosine
        coreRemainder ∧
      PairBound M (longRatio r w * M) (cosMiddleLong r w) coreFactor (min 1 M / 5) coreCosine
        coreRemainder := by
  rcases le_total 0 r.im with h | h
  · exact core_pairs_upper hM ha ha₁ haM hr h h₀ h₁
  obtain ⟨p₁, p₂, p₃⟩ := core_pairs_upper hM ha ha₁ haM hr.conj (by rw [conj_im]; linarith) h₀ h₁
  have hre := hr.re_ge
  have sM : 1 + (M : ℂ) ^ 2 / 4 ∈ slitPlane := slitPlane_of_re_pos (by simpa using hM)
  have sL : 1 + (longRatio (conj r) w * M) ^ 2 / 4 ∈ slitPlane := by
    refine slitPlane_of_re_pos ?_
    rw [longRatio, re_mul_ofReal, add_re, one_re, re_mul_ofReal, conj_re]
    exact mul_pos (by nlinarith) hM
  have sq : 1 + (conj r * M) ^ 2 / 4 ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    have e : (1 + (conj r * M) ^ 2 / 4).re = 1 + ((r.re * M) ^ 2 - (r.im * M) ^ 2) / 4 := by
      simp [pow_two]
    have b : |r.im * M| ≤ 1 := by
      rw [abs_mul, abs_of_pos hM]
      have := mul_le_mul_of_nonneg_right hr.im_le hM.le
      linarith
    have := (sq_le_one_iff_abs_le_one _).2 b
    rw [e]
    nlinarith [sq_nonneg (r.re * M)]
  have c₁ : conj (longRatio (conj r) w) = longRatio r w := by simp [longRatio]
  have c₂ : conj (cosShortMiddle (conj r) w) = cosShortMiddle r w := by
    simp [cosShortMiddle, conj_two]
  have c₃ : conj (cosShortLong (conj r) w) = cosShortLong r w := by
    simp [cosShortLong, c₁, conj_two]
  have c₄ : conj (cosMiddleLong (conj r) w) = cosMiddleLong r w := by
    simp [cosMiddleLong, c₁, conj_two]
  have o₁ := p₁.conj sq sM
  have o₂ := p₂.conj sq sL
  have o₃ := p₃.conj sM sL
  rw [map_mul, conj_conj, conj_ofReal, c₂] at o₁
  rw [map_mul, map_mul, conj_conj, conj_ofReal, c₁, c₃] at o₂
  rw [map_mul, conj_ofReal, c₁, c₄] at o₃
  exact ⟨o₁, o₂, o₃⟩

end QED.FourLoop.SetFourA.Num.Bound
