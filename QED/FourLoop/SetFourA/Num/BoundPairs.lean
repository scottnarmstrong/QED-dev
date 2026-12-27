/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.BoundCosine
public import QED.FourLoop.SetFourA.Num.BoundValues
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The electron estimates for a complex scale and for a complex ratio

`PairBound Q₁ Q₂ t κ ζ T Ω` collects what the numerators need for one pair of lengths:
`|z| ≤ 1 - ζ`, `|t| ≤ T`, the denominator is at least `κ (1 - |z| v)²`, and the angle remainder is
at most `Ω`. It is proved

* for the lengths `a M` and `b M` with `0 < a`, `1 ≤ b ≤ 2` and a complex scale `M` with
  `ratioFactor ‖M‖ ≤ re M`, and a real cosine (`scale_pair`);
* for the three pairs, for a ratio of argument at most `turnBound` and modulus at most `ratioBound`
  and a real scale `M ≥ 1` (`ratio_pairs`).
-/

@[expose] public section

open Complex ComplexConjugate

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The estimates for one pair of lengths. -/
structure PairBound (Q₁ Q₂ t : ℂ) (κ ζ T Ω : ℝ) : Prop where
  /-- The first shrink factor. -/
  shrink_left : ‖1 - decay Q₁ ^ 2‖ ≤ 2
  /-- The second shrink factor. -/
  shrink_right : ‖1 - decay Q₂ ^ 2‖ ≤ 2
  /-- The product of the decay factors. -/
  product : ‖decay Q₁ * decay Q₂‖ ≤ 1 - ζ
  /-- The cosine. -/
  cosine : ‖t‖ ≤ T
  /-- The denominator. -/
  denominator : ∀ v ∈ Set.Icc (0 : ℝ) 1, κ * (1 - ‖decay Q₁ * decay Q₂‖ * v) ^ 2 ≤
    ‖1 - 2 * t * (decay Q₁ * decay Q₂) * v + (decay Q₁ * decay Q₂) ^ 2 * (v : ℂ) ^ 2‖
  /-- The angle remainder. -/
  remainder : ‖angleRemainder ((1 - decay Q₁ ^ 2) * (1 - decay Q₂ ^ 2)) (decay Q₁ * decay Q₂) t‖ ≤ Ω

theorem norm_shrink_le {Q : ℂ} (h : ‖decay Q‖ ≤ 1) : ‖1 - decay Q ^ 2‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow]
  have := pow_le_one₀ (n := 2) (norm_nonneg _) h
  linarith

/-- The remainder follows from the other fields. -/
theorem PairBound.of_denominator {Q₁ Q₂ t : ℂ} {κ ζ T Ω μ : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ)
    (hμ : 0 ≤ μ) (h₁ : ‖1 - decay Q₁ ^ 2‖ ≤ 2) (h₂ : ‖1 - decay Q₂ ^ 2‖ ≤ 2)
    (h₁₂ : ‖(1 - decay Q₁ ^ 2) * (1 - decay Q₂ ^ 2)‖ ≤ μ)
    (hz : ‖decay Q₁ * decay Q₂‖ ≤ 1 - ζ) (ht : ‖t‖ ≤ T)
    (hD : ∀ v ∈ Set.Icc (0 : ℝ) 1, κ * (1 - ‖decay Q₁ * decay Q₂‖ * v) ^ 2 ≤
      ‖1 - 2 * t * (decay Q₁ * decay Q₂) * v + (decay Q₁ * decay Q₂) ^ 2 * (v : ℂ) ^ 2‖)
    (hΩ : μ * ((4 * T ^ 2 + 1 + 2 * T) / (κ * ζ)) ≤ Ω) : PairBound Q₁ Q₂ t κ ζ T Ω := by
  refine ⟨h₁, h₂, hz, ht, hD, ?_⟩
  have hT : 0 ≤ T := (norm_nonneg t).trans ht
  refine (norm_angleRemainder_le hκ (by linarith) ht hD).trans (le_trans ?_ hΩ)
  have : κ * ζ ≤ κ * (1 - ‖decay Q₁ * decay Q₂‖) := by gcongr; linarith
  have p₁ := mul_pos hκ hζ
  have p₂ := p₁.trans_le this
  gcongr

/-- A shrink factor is at most the modulus of its length. -/
theorem norm_shrink_le_norm {Q : ℂ} (h : 0 < Q.re) (h₁ : ‖decay Q‖ ≤ 1) :
    ‖1 - decay Q ^ 2‖ ≤ ‖Q‖ := by
  rw [decay_sq h, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h₁

theorem norm_decay_le_one {Q : ℂ} (h : 0 < Q.re) : ‖decay Q‖ ≤ 1 := by
  refine (norm_decay_le h).trans ?_
  rw [div_le_one (by positivity)]
  linarith

/-- `|z| ≤ 1 - ζ` when one of the two real parts is at least `β`. -/
theorem norm_product_le {Q₁ Q₂ : ℂ} (h₁ : 0 < Q₁.re) (h₂ : 0 < Q₂.re) {β ζ : ℝ} (hβ : 0 ≤ β)
    (h : β ≤ Q₂.re) (hζ : ζ * (2 + β) ≤ β) : ‖decay Q₁ * decay Q₂‖ ≤ 1 - ζ := by
  have : ‖decay Q₂‖ ≤ 1 / (1 + β / 2) := (norm_decay_le h₂).trans (by gcongr)
  rw [norm_mul]
  calc _ ≤ 1 * (1 / (1 + β / 2)) := by
        gcongr
        exact norm_decay_le_one h₁
    _ ≤ 1 - ζ := by
        rw [one_mul, div_le_iff₀ (by positivity)]
        linarith

/-! ### Constants -/

theorem turnBound_pos : 0 < turnBound := by norm_num [turnBound]

theorem turnBound_lt : turnBound < Real.pi / 2 := by
  have := Real.pi_gt_d2
  rw [turnBound]
  linarith

/-- `cos x ≥ 1/17` for `0 ≤ x ≤ 151/100`. -/
theorem ratioFactor_le_cos {x : ℝ} (h₀ : 0 ≤ x) (h : x ≤ turnBound) :
    ratioFactor ≤ Real.cos x := by
  have hp := Real.pi_gt_d4
  have hp' := Real.pi_lt_d2
  refine le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi h₀ (by linarith [turnBound_lt]) h)
  rw [← Real.sin_pi_div_two_sub, turnBound, ratioFactor]
  have h₁ : (607 : ℝ) / 10000 ≤ Real.pi / 2 - 151 / 100 := by linarith
  refine le_trans ?_ (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h₁)
  refine le_trans ?_ (Real.sin_gt_sub_cube (x := 607 / 10000) (by norm_num)).le
  norm_num

/-! ### The scale -/

/-- The estimates for a complex scale. The two lengths are positive multiples of the scale. -/
theorem scale_pair {M : ℂ} (hM : 0 < ‖M‖) (hre : ratioFactor * ‖M‖ ≤ M.re) {a b t : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hb' : b ≤ 2) (h₀ : -1 ≤ t) (h₁ : t ≤ 1) :
    PairBound (a * M) (b * M) t 1 (min 1 ‖M‖ / 35) 1 scaleRemainder := by
  have hκ : (0 : ℝ) < ratioFactor := by norm_num [ratioFactor]
  have hMr : 0 < M.re := (mul_pos hκ hM).trans_le hre
  have r₁ : 0 < ((a : ℂ) * M).re := by rw [re_ofReal_mul]; positivity
  have r₂ : ratioFactor * min 1 ‖M‖ ≤ ((b : ℂ) * M).re := by
    rw [re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (min_le_right 1 ‖M‖) hκ.le
    nlinarith
  have hm : 0 < min 1 ‖M‖ := lt_min one_pos hM
  have hm₁ : min 1 ‖M‖ ≤ 1 := min_le_left _ _
  have r₂' : 0 < ((b : ℂ) * M).re := (mul_pos hκ hm).trans_le r₂
  have hz : ‖decay (a * M) * decay (b * M)‖ ≤ 1 - min 1 ‖M‖ / 35 := by
    refine norm_product_le r₁ r₂' (mul_pos hκ hm).le r₂ ?_
    rw [ratioFactor]
    nlinarith
  have hz' : ‖decay (a * M) * decay (b * M)‖ < 1 := by linarith
  have s₁ := norm_shrink_le (norm_decay_le_one r₁)
  have s₂ := norm_shrink_le (norm_decay_le_one r₂')
  refine ⟨s₁, s₂, hz, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨h₀, h₁⟩
  · have hx : ‖decay (a * M) * decay (b * M) * (v : ℂ)‖ =
        ‖decay (a * M) * decay (b * M)‖ * v := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hv.1]
    have := (real_le_norm_denominator (x := decay (a * M) * decay (b * M) * v)
      (by rw [hx]; linarith [one_sub_mul_pos (norm_nonneg _) hz' hv]) (Real.arccos t)).1
    rw [Real.cos_arccos h₀ h₁, hx] at this
    rw [one_mul]
    convert this using 2
    ring
  · -- one shrink factor is of the order of the scale
    refine (norm_angleRemainder_real_le hz' h₀ h₁).trans ?_
    have s₃ : ‖1 - decay (b * M) ^ 2‖ ≤ 2 * min 1 ‖M‖ := by
      rcases le_total 1 ‖M‖ with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        refine (norm_shrink_le_norm r₂' (norm_decay_le_one r₂')).trans ?_
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
        gcongr
    rw [norm_mul, div_le_iff₀ (by linarith), scaleRemainder]
    calc _ ≤ 2 * (2 * min 1 ‖M‖) := by gcongr
      _ ≤ _ := by linarith

/-! ### The ratio -/

/-- The real part of an element of a sector below `π/2`. -/
theorem re_nonneg_of_mem_sector {d : ℝ} (hd₀ : 0 < d) (hd : d < Real.pi / 2) {r : ℂ}
    (hr : r ∈ Sector d) : 0 ≤ r.re := by
  obtain ⟨h₁, h₂⟩ := (mem_sector_iff hd₀ (by linarith)).1 hr
  have c := Real.cos_pos_of_mem_Ioo (x := d) ⟨by linarith, hd⟩
  have s := Real.sin_pos_of_pos_of_lt_pi hd₀ (by linarith)
  exact nonneg_of_mul_nonneg_left ((mul_nonneg h₁ c.le).trans h₂) s

/-- The long side has a smaller argument than the ratio. -/
theorem longRatio_mem_sector {d R : ℝ} (hd₀ : 0 < d) (hd : d < Real.pi / 2)
    (hR : R * Real.cos d ≤ Real.sin d) {r : ℂ} (hi : 0 ≤ r.im) (hre : 0 ≤ r.re) (hr : ‖r‖ ≤ R)
    {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : longRatio r w ∈ Sector d := by
  have c := Real.cos_pos_of_mem_Ioo (x := d) ⟨by linarith, hd⟩
  have s := Real.sin_pos_of_pos_of_lt_pi hd₀ (by linarith)
  have a := (im_le_norm r).trans hr
  have hR0 := (norm_nonneg r).trans hr
  rw [mem_sector_iff hd₀ (by linarith), longRatio, add_im, add_re, im_mul_ofReal, re_mul_ofReal,
    one_im, one_re, zero_add]
  refine ⟨by positivity, ?_⟩
  calc r.im * w * Real.cos d ≤ R * 1 * Real.cos d := by gcongr
    _ ≤ 1 * Real.sin d := by linarith
    _ ≤ _ := by
      gcongr
      have := mul_nonneg hre h₀
      linarith

/-- The three denominators for a ratio in the upper half plane, with free parameters. -/
theorem ratio_denominators {d d' δ R : ℝ} (hd₀ : 0 < d) (hd : d < Real.pi / 2) (hd₀' : 0 < d')
    (hd' : d' < Real.pi / 2) (hR : R * Real.cos d' ≤ Real.sin d') (hδ : 0 < δ)
    (hδ' : 2 * δ ≤ 2 * d' + δ) (hsum : 2 * d' + δ < Real.pi) (hdisc : R ^ 2 / 2 ≤ 2 * Real.sin δ)
    {M : ℝ} (hM : 0 < M) {r : ℂ} (hr : r ∈ Sector d) (hre : 0 < r.re) (hrR : ‖r‖ ≤ R)
    {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Real.cos d * (1 - ‖decay (r * M) * decay M‖ * v) ^ 2 ≤
        ‖1 - 2 * cosShortMiddle r w * (decay (r * M) * decay M) * v +
          (decay (r * M) * decay M) ^ 2 * (v : ℂ) ^ 2‖ ∧
      Real.cos d * (1 - ‖decay (r * M) * decay (longRatio r w * M)‖ * v) ^ 2 ≤
        ‖1 - 2 * cosShortLong r w * (decay (r * M) * decay (longRatio r w * M)) * v +
          (decay (r * M) * decay (longRatio r w * M)) ^ 2 * (v : ℂ) ^ 2‖ ∧
      Real.cos (d' + δ / 2) * (1 - ‖decay M * decay (longRatio r w * M)‖ * v) ^ 2 ≤
        ‖1 - 2 * cosMiddleLong r w * (decay M * decay (longRatio r w * M)) * v +
          (decay M * decay (longRatio r w * M)) ^ 2 * (v : ℂ) ^ 2‖ := by
  have hi := ((mem_sector_iff hd₀ (by linarith)).1 hr).1
  have hL := longRatio_mem_sector hd₀' hd' hR hi hre.le hrR h₀ h₁
  have hw : 0 ≤ r.re * w := by positivity
  have hLre : 1 ≤ (longRatio r w).re := by
    rw [longRatio, add_re, one_re, re_mul_ofReal]
    linarith
  have hL0 : longRatio r w ≠ 0 := by
    intro h
    rw [h, zero_re] at hLre
    linarith
  have hLn : 1 ≤ ‖longRatio r w‖ := hLre.trans (re_le_norm _)
  -- the long side in the larger sector
  have hLd : longRatio r w ∈ Sector d := by
    rw [longRatio, mul_comm]
    exact sector_add (by simpa using ofReal_mem_sector d zero_le_one) (sector_smul h₀ hr)
  have mr : r * M ∈ Sector d := by
    rw [mul_comm]
    exact sector_smul hM.le hr
  have mM : ∀ e, (M : ℂ) ∈ Sector e := fun e ↦ ofReal_mem_sector e hM.le
  have mL : longRatio r w * M ∈ Sector d := by
    rw [mul_comm]
    exact sector_smul hM.le hLd
  have mL' : longRatio r w * M ∈ Sector d' := by
    rw [mul_comm]
    exact sector_smul hM.le hL
  have pr : 0 < (r * M).re := by rw [re_mul_ofReal]; positivity
  have pM : 0 < (M : ℂ).re := by simpa using hM
  have pL : 0 < (longRatio r w * M).re := by rw [re_mul_ofReal]; positivity
  have z0 : ∀ {Q : ℂ}, 0 < Q.re → decay Q ≠ 0 := by
    intro Q h
    obtain ⟨u, v, -, -, -, e⟩ := exists_rapidity_of_re_pos h
    rw [e]
    exact exp_ne_zero _
  have hw' : w ≤ (1 + w) / 2 := by linarith
  have up : ∀ {x : ℂ}, x ∈ Sector d → x ∈ Sector (2 * d) := fun h ↦
    sector_mono hd₀.le (by linarith) (by linarith) h
  have cw : ((1 + w) / 2 : ℂ) = (((1 + w) / 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : Real.cos d = Real.cos (2 * d / 2) := by ring_nf
  have main : ∀ {Q₁ Q₂ t : ℂ}, 0 < Q₁.re → 0 < Q₂.re → Q₁ ∈ Sector d → Q₂ ∈ Sector d →
      1 - t ∈ Sector d → Real.cos d * (1 - ‖decay Q₁ * decay Q₂‖ * v) ^ 2 ≤
        ‖1 - 2 * t * (decay Q₁ * decay Q₂) * v + (decay Q₁ * decay Q₂) ^ 2 * (v : ℂ) ^ 2‖ := by
    intro Q₁ Q₂ t p₁ p₂ m₁ m₂ mt
    obtain ⟨x₁, x₂, x₃⟩ := sector_of_lengths hd₀ hd p₁ p₂ m₁ m₂
    rw [e2]
    exact sector_le_norm_denominator (o := 1) (by linarith) (by linarith) norm_one
      (mul_ne_zero (z0 p₁) (z0 p₂)) hv.1 hv.2 (by rwa [one_mul]) (by rwa [one_mul])
      (by rwa [one_mul]) (by rw [one_mul]; exact up mt)
  refine ⟨main pr pM mr (mM d) ?_, main pr pL mr mL ?_, ?_⟩
  · rw [one_sub_cosShortMiddle, cw]
    have : (1 - w : ℂ) = ((1 - w : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    refine sector_smul (by linarith) (sector_add
      (by simpa using ofReal_mem_sector d zero_le_one) ?_)
    rw [mul_comm]
    exact sector_smul (by linarith) hr
  · rw [one_sub_cosShortLong hL0, cw]
    have : (1 + w : ℂ) = ((1 + w : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact sector_smul (by linarith) (quotient_mem_sector hr hre.le h₀ hw')
  · obtain ⟨x₁, x₂, x₃⟩ := sector_of_lengths hd₀' hd' pM pL (mM d') mL'
    have hrot : ∀ {x : ℂ}, x ∈ Sector (2 * d') → exp (δ * I) * x ∈ Sector (2 * d' + δ) := by
      intro x hx
      rw [mul_comm (exp (δ * I)) x]
      have hx' : exp (δ * I) ∈ Sector δ := ⟨0, 1, le_rfl, zero_le_one, by simp⟩
      exact sector_mul (by linarith) hδ.le hsum hx hx'
    have e : Real.cos (d' + δ / 2) = Real.cos ((2 * d' + δ) / 2) := by ring_nf
    rw [e]
    refine sector_le_norm_denominator (o := exp (δ * I)) (by linarith) hsum.le
      (norm_exp_ofReal_mul_I δ) (mul_ne_zero (z0 pM) (z0 pL)) hv.1 hv.2 (hrot x₁) (hrot x₂)
      (hrot x₃) ?_
    rw [one_sub_cosMiddleLong]
    refine disc_mem_sector hδ hδ' hsum (le_trans ?_ hdisc)
    have h1w : ‖(1 - (w : ℂ) ^ 2)‖ ≤ 1 := by
      have : (1 - (w : ℂ) ^ 2) = ((1 - w ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, norm_real, Real.norm_of_nonneg (by nlinarith)]
      nlinarith
    rw [norm_div, norm_mul, norm_pow, norm_mul, norm_ofNat]
    have hR0 := (norm_nonneg r).trans hrR
    calc ‖r‖ ^ 2 * ‖(1 - (w : ℂ) ^ 2)‖ / (2 * ‖longRatio r w‖) ≤ R ^ 2 * 1 / (2 * 1) := by
          gcongr
      _ = R ^ 2 / 2 := by ring

theorem conj_two : conj (2 : ℂ) = 2 := map_ofNat _ 2

theorem conj_four : conj (4 : ℂ) = 4 := map_ofNat _ 4

theorem decay_conj {Q : ℂ} (h : 0 < Q.re) : decay (conj Q) = conj (decay Q) := by
  have hs := (mem_slitPlane_iff_arg.1 (slitPlane_of_re_pos h)).1
  have e : 1 + (conj Q) ^ 2 / 4 = conj (1 + Q ^ 2 / 4) := by simp [conj_four]
  have e' : conj (1 / 2 : ℂ) = 1 / 2 := by simp [conj_two]
  rw [decay, decay, e, conj_cpow _ _ hs, e', map_sub, map_div₀, conj_two]

theorem mem_sector_of_arg {d : ℝ} (hd : d < Real.pi) {r : ℂ} (h₀ : 0 ≤ arg r) (h : arg r ≤ d) :
    r ∈ Sector d := by
  refine sector_mono h₀ h hd ⟨0, ‖r‖, le_rfl, norm_nonneg r, ?_⟩
  rw [ofReal_zero, zero_add, norm_mul_exp_arg_mul_I]

/-- Rational bounds of cosine and sine at `longTurnBound`. -/
theorem longTurn_bounds : Real.cos longTurnBound ≤ 3 / 8 ∧ 9 / 10 ≤ Real.sin longTurnBound := by
  have hp := Real.pi_gt_d2
  have hp' := Real.pi_lt_d2
  constructor
  · rw [← Real.sin_pi_div_two_sub, longTurnBound]
    refine (Real.sin_le ?_).trans ?_ <;> linarith
  · rw [← Real.cos_pi_div_two_sub, longTurnBound]
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - 6 / 5)
    nlinarith

/-- Numerical inequalities for the two long sides. -/
theorem longTurn_values : ratioBound * Real.cos longTurnBound ≤ Real.sin longTurnBound ∧
    ratioBound ^ 2 / 2 ≤ 2 * Real.sin longCosineTurn := by
  obtain ⟨s₁, s₂⟩ := longTurn_bounds
  have s₃ := Real.sin_gt_sub_cube (x := longCosineTurn) (by norm_num [longCosineTurn])
  constructor
  · rw [ratioBound]
    linarith
  · rw [longCosineTurn] at s₃ ⊢
    rw [ratioBound]
    norm_num at s₃ ⊢
    linarith

/-- **The electron estimates for a complex ratio.** The scale is real and at least one, the ratio
has argument at most `turnBound` and modulus at most `ratioBound`. -/
theorem ratio_pairs {M : ℝ} (hM : 1 ≤ M) {r : ℂ} (hr0 : r ≠ 0) (harg : |arg r| ≤ turnBound)
    (hrR : ‖r‖ ≤ ratioBound) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    PairBound (r * M) M (cosShortMiddle r w) ratioFactor (1 / 3) ratioCosine ratioRemainder ∧
      PairBound (r * M) (longRatio r w * M) (cosShortLong r w) ratioFactor (1 / 3) ratioCosine
        ratioRemainder ∧
      PairBound M (longRatio r w * M) (cosMiddleLong r w) ratioFactor (1 / 3) ratioCosine
        ratioRemainder := by
  have hpi := Real.pi_pos
  have hM0 : 0 < M := by linarith
  have ht := turnBound_lt
  have hre : 0 < r.re := by
    rw [← norm_mul_cos_arg]
    exact mul_pos (norm_pos_iff.2 hr0)
      (Real.cos_pos_of_mem_Ioo (abs_lt.1 (harg.trans_lt ht)))
  have hLre : 1 ≤ (longRatio r w).re := by
    have : 0 ≤ r.re * w := by positivity
    rw [longRatio, add_re, one_re, re_mul_ofReal]
    linarith
  have hLn : 1 ≤ ‖longRatio r w‖ := hLre.trans (re_le_norm _)
  have pr : 0 < (r * M).re := by rw [re_mul_ofReal]; positivity
  have pM : 0 < (M : ℂ).re := by simpa using hM0
  have pL : 1 ≤ (longRatio r w * M).re := by rw [re_mul_ofReal]; nlinarith
  have pL' : 0 < (longRatio r w * M).re := by linarith
  -- the three denominators in the upper half plane
  obtain ⟨n₁, n₂⟩ := longTurn_values
  have den : ∀ {s : ℂ}, s ∈ Sector turnBound → 0 < s.re → ‖s‖ ≤ ratioBound →
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        ratioFactor * (1 - ‖decay (s * M) * decay M‖ * v) ^ 2 ≤
          ‖1 - 2 * cosShortMiddle s w * (decay (s * M) * decay M) * v +
            (decay (s * M) * decay M) ^ 2 * (v : ℂ) ^ 2‖ ∧
        ratioFactor * (1 - ‖decay (s * M) * decay (longRatio s w * M)‖ * v) ^ 2 ≤
          ‖1 - 2 * cosShortLong s w * (decay (s * M) * decay (longRatio s w * M)) * v +
            (decay (s * M) * decay (longRatio s w * M)) ^ 2 * (v : ℂ) ^ 2‖ ∧
        ratioFactor * (1 - ‖decay M * decay (longRatio s w * M)‖ * v) ^ 2 ≤
          ‖1 - 2 * cosMiddleLong s w * (decay M * decay (longRatio s w * M)) * v +
            (decay M * decay (longRatio s w * M)) ^ 2 * (v : ℂ) ^ 2‖ := by
    intro s hs hs' hsR v hv
    have hp := Real.pi_gt_d2
    obtain ⟨a₁, a₂, a₃⟩ := ratio_denominators turnBound_pos ht
      (by norm_num [longTurnBound]) (by rw [longTurnBound]; linarith) n₁
      (by norm_num [longCosineTurn]) (by norm_num [longTurnBound, longCosineTurn])
      (by rw [longTurnBound, longCosineTurn]; linarith) n₂ hM0 hs hs' hsR h₀ h₁ hv
    have c₁ := ratioFactor_le_cos turnBound_pos.le le_rfl
    have c₂ : ratioFactor ≤ Real.cos (longTurnBound + longCosineTurn / 2) :=
      ratioFactor_le_cos (by norm_num [longTurnBound, longCosineTurn])
        (by norm_num [longTurnBound, longCosineTurn, turnBound])
    exact ⟨(mul_le_mul_of_nonneg_right c₁ (sq_nonneg _)).trans a₁,
      (mul_le_mul_of_nonneg_right c₁ (sq_nonneg _)).trans a₂,
      (mul_le_mul_of_nonneg_right c₂ (sq_nonneg _)).trans a₃⟩
  -- reflection
  have den' : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        ratioFactor * (1 - ‖decay (r * M) * decay M‖ * v) ^ 2 ≤
          ‖1 - 2 * cosShortMiddle r w * (decay (r * M) * decay M) * v +
            (decay (r * M) * decay M) ^ 2 * (v : ℂ) ^ 2‖ ∧
        ratioFactor * (1 - ‖decay (r * M) * decay (longRatio r w * M)‖ * v) ^ 2 ≤
          ‖1 - 2 * cosShortLong r w * (decay (r * M) * decay (longRatio r w * M)) * v +
            (decay (r * M) * decay (longRatio r w * M)) ^ 2 * (v : ℂ) ^ 2‖ ∧
        ratioFactor * (1 - ‖decay M * decay (longRatio r w * M)‖ * v) ^ 2 ≤
          ‖1 - 2 * cosMiddleLong r w * (decay M * decay (longRatio r w * M)) * v +
            (decay M * decay (longRatio r w * M)) ^ 2 * (v : ℂ) ^ 2‖ := by
    rcases le_total 0 (arg r) with h | h
    · exact den (mem_sector_of_arg (by linarith) h ((le_abs_self _).trans harg)) hre hrR
    · intro v hv
      have ha : arg (conj r) = -arg r := by
        rw [arg_conj, ite_eq_right]
        linarith
      have := den (s := conj r)
        (mem_sector_of_arg (by linarith) (by rw [ha]; linarith)
          (by rw [ha]; exact (neg_le_abs _).trans harg))
        (by rwa [conj_re]) (by rwa [norm_conj]) v hv
      have c₀ : decay (M : ℂ) = conj (decay M) := by rw [← decay_conj pM, conj_ofReal]
      have c₁ : decay (conj r * M) = conj (decay (r * M)) := by
        rw [← decay_conj pr, map_mul, conj_ofReal]
      have c₂ : longRatio (conj r) w = conj (longRatio r w) := by simp [longRatio]
      have c₃ : decay (conj (longRatio r w) * M) = conj (decay (longRatio r w * M)) := by
        rw [← decay_conj pL', map_mul, conj_ofReal]
      have t₁ : cosShortMiddle (conj r) w = conj (cosShortMiddle r w) := by
        simp [cosShortMiddle, conj_two]
      have t₂ : cosShortLong (conj r) w = conj (cosShortLong r w) := by
        simp [cosShortLong, c₂, conj_two]
      have t₃ : cosMiddleLong (conj r) w = conj (cosMiddleLong r w) := by
        simp [cosMiddleLong, c₂, conj_two]
      have flip : ∀ t z : ℂ, ‖1 - 2 * conj t * conj z * v + (conj z) ^ 2 * (v : ℂ) ^ 2‖ =
          ‖1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2‖ := by
        intro t z
        rw [← norm_conj (1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2)]
        simp [conj_two]
      rw [c₂, c₁, c₃, t₁, t₂, t₃, c₀, ← map_mul, ← map_mul, ← map_mul, flip, flip, flip,
        norm_conj, norm_conj, norm_conj] at this
      exact this
  -- the cosines
  have h1w : ‖(1 - (w : ℂ) ^ 2)‖ ≤ 1 := by
    have : (1 - (w : ℂ) ^ 2) = ((1 - w ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_real, Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  have hwn : ‖(w : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg h₀]
  have hR0 : (0 : ℝ) ≤ ratioBound := by norm_num [ratioBound]
  have t₁ : ‖cosShortMiddle r w‖ ≤ ratioCosine := by
    rw [cosShortMiddle]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_mul, norm_ofNat]
    calc _ ≤ 1 + ratioBound * 1 / 2 := by gcongr
      _ ≤ _ := by norm_num [ratioBound, ratioCosine]
  have t₂ : ‖cosShortLong r w‖ ≤ ratioCosine := by
    rw [cosShortLong]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_ofNat]
    calc _ ≤ 1 + ratioBound * 1 / (2 * 1) := by gcongr
      _ ≤ _ := by norm_num [ratioBound, ratioCosine]
  have t₃ : ‖cosMiddleLong r w‖ ≤ ratioCosine := by
    rw [cosMiddleLong]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_one, norm_div, norm_mul, norm_mul, norm_ofNat, norm_pow]
    calc _ ≤ 1 + ratioBound ^ 2 * 1 / (2 * 1) := by gcongr
      _ ≤ _ := by norm_num [ratioBound, ratioCosine]
  have a₁ := norm_decay_le_one pr
  have a₂ := norm_decay_le_one pM
  have a₃ := norm_decay_le_one pL'
  have hκ : (0 : ℝ) < ratioFactor := by norm_num [ratioFactor]
  have hΩ : (4 : ℝ) * ((4 * ratioCosine ^ 2 + 1 + 2 * ratioCosine) / (ratioFactor * (1 / 3))) ≤
      ratioRemainder := by norm_num [ratioCosine, ratioFactor, ratioRemainder]
  have four : ∀ {x y : ℂ}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖(1 - x ^ 2) * (1 - y ^ 2)‖ ≤ 4 := by
    intro x y hx hy
    have k : ∀ {x : ℂ}, ‖x‖ ≤ 1 → ‖1 - x ^ 2‖ ≤ 2 := by
      intro x hx
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      have := pow_le_one₀ (n := 2) (norm_nonneg _) hx
      linarith
    rw [norm_mul]
    calc _ ≤ (2 : ℝ) * 2 := by gcongr <;> [exact k hx; exact k hy]
      _ = 4 := by norm_num
  refine ⟨.of_denominator hκ (by norm_num) (by norm_num) (norm_shrink_le a₁) (norm_shrink_le a₂)
      (four a₁ a₂) (norm_product_le pr pM zero_le_one (by simpa using hM) (by norm_num)) t₁
      (fun v hv ↦ (den' v hv).1) hΩ,
    .of_denominator hκ (by norm_num) (by norm_num) (norm_shrink_le a₁) (norm_shrink_le a₃)
      (four a₁ a₃) (norm_product_le pr pL' zero_le_one pL (by norm_num)) t₂
      (fun v hv ↦ (den' v hv).2.1) hΩ,
    .of_denominator hκ (by norm_num) (by norm_num) (norm_shrink_le a₂) (norm_shrink_le a₃)
      (four a₂ a₃) (norm_product_le pM pL' zero_le_one pL (by norm_num)) t₃
      (fun v hv ↦ (den' v hv).2.2) hΩ⟩

end QED.FourLoop.SetFourA.Num.Bound
