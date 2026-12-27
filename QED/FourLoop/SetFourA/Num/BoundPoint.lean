/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundDomain

/-!
# The integrand at the points of the four domains

For each domain: the points are regular, and the integrand is bounded by an explicit majorant.

* `scale_regular`, `scale_bound`: complex scale;
* `ratio_regular`, `ratio_bound`: complex ratio away from zero, scale at least one;
* `core_regular`, `core_bound`: complex ratio near zero;
* `edge_regular`, `edge_bound`: complex angular variable.

The root of the area factor is any number `s` with `s² = 4 (1 - t²)`, where `t` is the cosine for
the short and the middle side; in the last domain its modulus is a hypothesis.
-/

@[expose] public section

open Complex Equiv

namespace QED.FourLoop.SetFourA.Num.Bound

/-- The square of the root of the area factor. -/
def IsAreaRoot (r w s : ℂ) : Prop := s ^ 2 = 4 * (1 - cosShortMiddle r w ^ 2)

theorem IsAreaRoot.norm_le {r w s : ℂ} (h : IsAreaRoot r w s) {T G : ℝ}
    (ht : ‖cosShortMiddle r w‖ ≤ T) (hG : 0 ≤ G) (hT : 1 + T ^ 2 ≤ G ^ 2) : ‖s‖ ≤ 2 * G := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← norm_pow, h, norm_mul, norm_ofNat]
  have : ‖1 - cosShortMiddle r w ^ 2‖ ≤ 1 + T ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    gcongr
  calc _ ≤ 4 * G ^ 2 := by gcongr; exact this.trans hT
    _ = _ := by ring

theorem growth_exp (x : ℝ) : growth (Real.exp x : ℝ) = logGrowth x := by
  rw [growth, logGrowth, norm_real, Real.norm_of_nonneg (Real.exp_pos x).le, Real.log_exp]

/-- The constant for a complex scale. -/
noncomputable def scaleConst : ℝ := 6 * 10 ^ 13

/-- The constant for a complex ratio. -/
noncomputable def ratioConst : ℝ := 2 * 10 ^ 17

/-- The constant for a ratio near zero. -/
noncomputable def coreConst : ℝ := 2 * 10 ^ 16

/-- The constant for a complex angular variable, for the root of the area factor divided by the
square root of the angular variable. -/
noncomputable def edgeConst : ℝ := 2 * 10 ^ 17

/-! ### Complex scale -/

/-- The conditions for a complex scale. -/
structure ScalePoint (M : ℂ) (r w : ℝ) : Prop where
  /-- The scale does not vanish. -/
  pos : 0 < ‖M‖
  /-- The argument of the scale. -/
  sector : ratioFactor * ‖M‖ ≤ M.re
  /-- The ratio is positive. -/
  hr₀ : 0 < r
  /-- The ratio is at most one. -/
  hr₁ : r ≤ 1
  /-- The angular variable is nonnegative. -/
  hw₀ : 0 ≤ w
  /-- The angular variable is at most one. -/
  hw₁ : w ≤ 1

theorem real_cosines {r w : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    ∃ a b c : ℝ, (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧ (-1 ≤ c ∧ c ≤ 1) ∧
      cosShortMiddle r w = a ∧ cosShortLong r w = b ∧ cosMiddleLong r w = c := by
  have hrw : 0 ≤ r * w := by positivity
  have hL : 0 < 1 + r * w := by linarith
  have w2 : 0 ≤ 1 - w ^ 2 := by linarith [pow_le_one₀ (n := 2) hw₀ hw₁]
  have r2 : r ^ 2 ≤ 1 := pow_le_one₀ hr₀.le hr₁
  have p₁ : 0 ≤ r * (1 - w ^ 2) := by positivity
  have p₂ : r * (1 - w ^ 2) ≤ 1 * (1 - w ^ 2) := by gcongr
  have p₃ : r ^ 2 * (1 - w ^ 2) ≤ 1 * (1 - w ^ 2) := by gcongr
  have p₄ : 0 ≤ r ^ 2 * (1 - w ^ 2) := by positivity
  have q : (1 - w) * (r * w) ≥ 0 := mul_nonneg (by linarith) hrw
  refine ⟨w - r * (1 - w ^ 2) / 2, -w - r * (1 - w ^ 2) / (2 * (1 + r * w)),
    -1 + r ^ 2 * (1 - w ^ 2) / (2 * (1 + r * w)), ⟨?_, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith [sq_nonneg (1 - w), sq_nonneg w]
  · have : r * (1 - w ^ 2) / (2 * (1 + r * w)) ≤ 1 - w := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ (1 - w) * (2 - r * (1 - w)) :=
        mul_nonneg (by linarith) (by
          linarith [(mul_le_of_le_one_right hr₀.le (show 1 - w ≤ 1 by linarith)).trans hr₁])
      linarith
    linarith
  · have : 0 ≤ r * (1 - w ^ 2) / (2 * (1 + r * w)) := by positivity
    linarith
  · have : 0 ≤ r ^ 2 * (1 - w ^ 2) / (2 * (1 + r * w)) := by positivity
    linarith
  · have : r ^ 2 * (1 - w ^ 2) / (2 * (1 + r * w)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [sq_nonneg w]
    linarith
  · rw [cosShortMiddle]; push_cast; rfl
  · rw [cosShortLong, longRatio]; push_cast; rfl
  · rw [cosMiddleLong, longRatio]; push_cast; rfl

variable {M : ℂ} {r w : ℝ}

theorem scale_electron (h : ScalePoint M r w) :
    ElectronBound M r w 1 (min 1 ‖M‖ / 35) ((1 : ℚ) : ℝ) ((140 : ℚ) : ℝ) := by
  obtain ⟨a, b, c, ha, hb, hc, e₁, e₂, e₃⟩ := real_cosines h.hr₀ h.hr₁ h.hw₀ h.hw₁
  have hrw : 0 ≤ r * w := mul_nonneg h.hr₀.le h.hw₀
  have hrw' : r * w ≤ 1 := (mul_le_of_le_one_right h.hr₀.le h.hw₁).trans h.hr₁
  have hΩ : scaleRemainder = ((140 : ℚ) : ℝ) := by norm_num [scaleRemainder]
  have hL : longRatio r w = ((1 + r * w : ℝ) : ℂ) := by rw [longRatio]; push_cast; rfl
  have o : ((1 : ℝ) : ℂ) * M = M := by simp
  have k₁ := scale_pair h.pos h.sector (b := 1) h.hr₀ le_rfl (by norm_num) ha.1 ha.2
  have k₂ := scale_pair h.pos h.sector (b := 1 + r * w) h.hr₀ (by linarith) (by linarith) hb.1 hb.2
  have k₃ := scale_pair h.pos h.sector (a := 1) (b := 1 + r * w) one_pos (by linarith)
    (by linarith) hc.1 hc.2
  rw [o] at k₁ k₃
  rw [hΩ] at k₁ k₂ k₃
  rw [Rat.cast_one]
  exact ⟨by rw [e₁]; exact k₁, by rw [e₂, hL]; exact k₂, by rw [e₃, hL]; exact k₃⟩

theorem scale_regular (h : ScalePoint M r w) : Regular M r w := by
  have hre : 0 < M.re := (mul_pos (by norm_num [ratioFactor]) h.pos).trans_le h.sector
  have hrw : 0 ≤ r * w := mul_nonneg h.hr₀.le h.hw₀
  have hL : longRatio r w = ((1 + r * w : ℝ) : ℂ) := by rw [longRatio]; push_cast; rfl
  refine regular_of_bounds (fun k ↦ Or.inl ?_) ?_ (scale_electron h) one_pos
    (by have := lt_min one_pos h.pos; positivity)
    (scale_loopDomain h.pos h.sector h.hr₀ h.hr₁ h.hw₀ h.hw₁)
  · fin_cases k
    · change 0 < ((r : ℂ) * M).re
      rw [re_ofReal_mul]
      exact mul_pos h.hr₀ hre
    · exact hre
    · change 0 < (longRatio r w * M).re
      rw [hL, re_ofReal_mul]
      positivity
  · rw [hL]
    exact ofReal_ne_zero.2 (by positivity)

/-- **The bound for a complex scale.** -/
theorem scale_bound (h : ScalePoint M r w) {s : ℂ} (hs : IsAreaRoot r w s) :
    ‖weightedC M r w s‖ ≤ scaleConst * growth M ^ 2 *
      min (‖M‖ ^ 2) (1 / (1 + r ^ 2 * ‖M‖ ^ 2)) := by
  obtain ⟨a, b, c, ha, hb, hc, e₁, e₂, e₃⟩ := real_cosines h.hr₀ h.hr₁ h.hw₀ h.hw₁
  have hM : M ≠ 0 := norm_pos_iff.1 h.pos
  have hrw : 0 ≤ r * w := mul_nonneg h.hr₀.le h.hw₀
  have hrw' : r * w ≤ 1 := (mul_le_of_le_one_right h.hr₀.le h.hw₁).trans h.hr₁
  have hLn : ‖longRatio r w‖ = 1 + r * w := by
    have : longRatio r w = ((1 + r * w : ℝ) : ℂ) := by rw [longRatio]; push_cast; rfl
    rw [this, norm_real, Real.norm_of_nonneg (by positivity)]
  have hs' : ‖s‖ ≤ 2 * 1 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have e : (4 * (1 - (a : ℂ) ^ 2)) = ((4 * (1 - a ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    have a2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ha)
    rw [← norm_pow, hs, e₁, e, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [sq_nonneg a]
  have hd := scale_loopDomain h.pos h.sector h.hr₀ h.hr₁ h.hw₀ h.hw₁
  have hS : scaleSquareSum = ((6 : ℚ) : ℝ) := by norm_num [scaleSquareSum]
  have hκ : wideLoopFactor = 1 / 17 := by rw [wideLoopFactor, ratioFactor]
  rw [hS, hκ] at hd
  have hU : ‖M‖ ^ 2 = ((1 : ℚ) : ℝ) * ‖M‖ ^ 2 := by simp
  have k := norm_weightedC_domain (R := 1) (l := 2) hM
    (by have := lt_min one_pos h.pos; positivity) (by norm_num) (by norm_num) (scale_electron h)
    (scale_regular h) le_rfl (by rw [norm_real, Real.norm_of_nonneg h.hr₀.le]; exact h.hr₁)
    one_le_two (by rw [hLn]; linarith) (by rw [hLn]; norm_num; linarith) hs' hd hU one_pos le_rfl
    (by norm_num) (by norm_num) kernelTotal_scale
  obtain ⟨j₁, j₂⟩ := sq_mul_loopIntegralBound_le (q := r * ‖M‖) hM le_rfl h.pos (by simp)
  have hH := one_le_growth M
  have hJ := loopIntegralBound_nonneg ‖M‖ (r * ‖M‖)
  have hm : min 1 ‖M‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (le_min zero_le_one h.pos.le) (min_le_left _ _)
  rw [mul_pow] at j₂
  have main : growth M * min 1 ‖M‖ ^ 2 * (‖M‖ ^ 2 * loopIntegralBound ‖M‖ (r * ‖M‖)) ≤
      64 * growth M ^ 2 * min (‖M‖ ^ 2) (1 / (1 + r ^ 2 * ‖M‖ ^ 2)) := by
    have x₁ : ‖M‖ ^ 2 * loopIntegralBound ‖M‖ (r * ‖M‖) ≤
        64 * growth M * min (‖M‖ ^ 2) (1 / (1 + r ^ 2 * ‖M‖ ^ 2)) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min (j₁.trans ?_) (j₂.trans_eq (by ring))
      have : 1 / 2 ≤ 64 * growth M := by linarith
      calc _ = 1 / 2 * ‖M‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ growth M * 1 *
          (64 * growth M * min (‖M‖ ^ 2) (1 / (1 + r ^ 2 * ‖M‖ ^ 2))) := by gcongr
      _ = _ := by ring
  refine k.trans ((mul_le_mul_of_nonneg_left main ?_).trans ?_)
  · rw [photonConst]; positivity
  · rw [scaleConst, photonConst, ← mul_assoc, ← mul_assoc]
    gcongr ?_ * _ * _
    norm_num

/-! ### Complex ratio -/

/-- **The points with a complex ratio are regular.** -/
theorem ratio_electron {M : ℝ} (hM : 1 ≤ M) {r : ℂ} (hr0 : r ≠ 0) (harg : |arg r| ≤ turnBound)
    (hrR : ‖r‖ ≤ ratioBound) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    ElectronBound M r w ratioFactor (1 / 3) ((21 / 10 : ℚ) : ℝ) ((5000 : ℚ) : ℝ) := by
  obtain ⟨k₁, k₂, k₃⟩ := ratio_pairs hM hr0 harg hrR h₀ h₁
  have hT : ratioCosine = ((21 / 10 : ℚ) : ℝ) := by norm_num [ratioCosine]
  have hΩ : ratioRemainder = ((5000 : ℚ) : ℝ) := by norm_num [ratioRemainder]
  rw [hT, hΩ] at k₁ k₂ k₃
  exact ⟨k₁, k₂, k₃⟩

theorem re_pos_of_arg {r : ℂ} (hr0 : r ≠ 0) (harg : |arg r| ≤ turnBound) : 0 < r.re := by
  exact (abs_arg_lt_pi_div_two_iff.1 (harg.trans_lt turnBound_lt)).resolve_right hr0

theorem ratio_regular {M : ℝ} (hM : 1 ≤ M) {r : ℂ} (hr0 : r ≠ 0) (harg : |arg r| ≤ turnBound)
    (hrR : ‖r‖ ≤ ratioBound) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : Regular M r w := by
  have hre := re_pos_of_arg hr0 harg
  have hM₀ : 0 < M := by linarith
  have hL : 0 < (longRatio r w).re := by
    rw [longRatio_re]
    positivity
  refine regular_of_bounds (fun k ↦ Or.inl ?_) (fun h ↦ ?_) (ratio_electron hM hr0 harg hrR h₀ h₁)
    (by norm_num [ratioFactor]) (by norm_num) (ratio_loopDomain hM harg hrR h₀ h₁)
  · fin_cases k
    · change 0 < (r * M).re
      rw [re_mul_ofReal]
      positivity
    · exact hM₀
    · change 0 < (longRatio r w * M).re
      rw [re_mul_ofReal]
      positivity
  · rw [h, zero_re] at hL
    exact lt_irrefl _ hL

/-- **The bound for a complex ratio.** -/
theorem ratio_bound {M : ℝ} (hM : 1 ≤ M) {r : ℂ} (hr0 : r ≠ 0) (harg : |arg r| ≤ turnBound)
    (hrR : ‖r‖ ≤ ratioBound) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) {s : ℂ} (hs : IsAreaRoot r w s) :
    ‖weightedC M r w s‖ ≤ ratioConst * growth M ^ 2 / (1 + (min 1 ‖r‖ * M) ^ 2) := by
  have hM₀ : 0 < M := by linarith
  have nM : ‖(M : ℂ)‖ = M := by rw [norm_real, Real.norm_of_nonneg hM₀.le]
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM₀.ne'
  have hre := re_pos_of_arg hr0 harg
  have he := ratio_electron hM hr0 harg hrR h₀ h₁
  have hR : ‖r‖ ≤ 147 / 100 := by rwa [ratioBound] at hrR
  have hL₁ : 1 ≤ ‖longRatio r w‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [longRatio_re]
    linarith [mul_nonneg hre.le h₀]
  have hL₂ : ‖longRatio r w‖ ≤ 247 / 100 := by
    have : ‖(w : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg h₀]
    linarith [norm_longRatio_le hR this]
  have hs' : ‖s‖ ≤ 2 * (47 / 20) := by
    refine hs.norm_le he.shortMiddle.cosine (by norm_num) ?_
    norm_num
  have hd := ratio_loopDomain hM harg hrR h₀ h₁
  have hS : ratioSquareSum = ((93 / 10 : ℚ) : ℝ) := by norm_num [ratioSquareSum]
  have hκ : wideLoopFactor = 1 / 17 := by rw [wideLoopFactor, ratioFactor]
  rw [hS, hκ] at hd
  have k := norm_weightedC_domain (R := 147 / 100) (l := 247 / 100) hM' (by norm_num) (by norm_num)
    (by norm_num) he (ratio_regular hM hr0 harg hrR h₀ h₁) (by norm_num) hR (by norm_num) hL₂
    (le_trans (by norm_num) hL₁) hs' hd (by rw [nM]; simp) one_pos le_rfl
    (by norm_num) (by norm_num) kernelTotal_ratio
  have j := (sq_mul_loopIntegralBound_le (q := min 1 ‖r‖ * M) hM' le_rfl hM₀ (by simp)).2
  have hH := one_le_growth (M : ℂ)
  rw [nM] at k j
  rw [min_eq_left hM, one_pow, mul_one] at k
  refine k.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j (by linarith)) ?_).trans
    ?_)
  · rw [photonConst]; positivity
  · have : ∀ a : ℝ, a * (growth M * (64 * 1 * growth M / (1 + (min 1 ‖r‖ * M) ^ 2))) =
        a * 64 * growth M ^ 2 / (1 + (min 1 ‖r‖ * M) ^ 2) := fun a ↦ by ring
    rw [this, ratioConst, photonConst]
    gcongr ?_ * _ / _
    norm_num

/-! ### Ratio near zero -/

theorem core_electron {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (ha₁ : a ≤ 1) (haM : a * M ≤ 1)
    {r : ℂ} (hr : CoreRatio a r) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    ElectronBound M r w coreFactor (min 1 M / 5) ((2 : ℚ) : ℝ) ((10000 : ℚ) : ℝ) := by
  obtain ⟨k₁, k₂, k₃⟩ := core_pairs hM ha ha₁ haM hr h₀ h₁
  have hT : coreCosine = ((2 : ℚ) : ℝ) := by norm_num [coreCosine]
  have hΩ : coreRemainder = ((10000 : ℚ) : ℝ) := by norm_num [coreRemainder]
  rw [hT, hΩ] at k₁ k₂ k₃
  exact ⟨k₁, k₂, k₃⟩

theorem core_regular {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (ha₁ : a ≤ 1) (haM : a * M ≤ 1)
    {r : ℂ} (hr : CoreRatio a r) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) : Regular M r w := by
  have hL : 0 < (longRatio r w).re := by
    rw [longRatio_re]
    linarith [(hr.scaled ha ha₁ h₀ h₁).1]
  refine regular_of_bounds (fun k ↦ ?_) (fun h ↦ ?_) (core_electron hM ha ha₁ haM hr h₀ h₁)
    (by norm_num [coreFactor]) (by have := lt_min one_pos hM; positivity)
    (core_loopDomain hM ha ha₁ haM hr h₀ h₁)
  · fin_cases k
    · right
      change |(r * M).im| ≤ 1
      rw [im_mul_ofReal, abs_mul, abs_of_pos hM]
      have := mul_le_mul_of_nonneg_right hr.im_le hM.le
      linarith
    · left
      exact hM
    · left
      change 0 < (longRatio r w * M).re
      rw [re_mul_ofReal]
      positivity
  · rw [h, zero_re] at hL
    exact lt_irrefl _ hL

/-- **The bound for a ratio near zero.** -/
theorem core_bound {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (ha₁ : a ≤ 1) (haM : a * M ≤ 1)
    {r : ℂ} (hr : CoreRatio a r) {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) {s : ℂ}
    (hs : IsAreaRoot r w s) : ‖weightedC M r w s‖ ≤ coreConst * growth M ^ 2 := by
  have nM : ‖(M : ℂ)‖ = M := by rw [norm_real, Real.norm_of_nonneg hM.le]
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have he := core_electron hM ha ha₁ haM hr h₀ h₁
  have hR : ‖r‖ ≤ 59 / 50 := hr.norm_le.trans (by linarith)
  have hL₁ := core_long_ge ha ha₁ hr h₀ h₁
  have hL₂ : ‖longRatio r w‖ ≤ 109 / 50 := by
    have : ‖(w : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg h₀]
    linarith [norm_longRatio_le hR this]
  have hs' : ‖s‖ ≤ 2 * (9 / 4) := by
    refine hs.norm_le he.shortMiddle.cosine (by norm_num) ?_
    norm_num
  have hd := core_loopDomain hM ha ha₁ haM hr h₀ h₁
  have hS : coreSquareSum = ((29 : ℚ) : ℝ) := by norm_num [coreSquareSum]
  rw [hS, halfLoopFactor] at hd
  have hU : ‖(M : ℂ)‖ ^ 2 = ((4 : ℚ) : ℝ) * (M / 2) ^ 2 := by rw [nM]; push_cast; ring
  have k := norm_weightedC_domain (R := 59 / 50) (l := 109 / 50) hM'
    (by have := lt_min one_pos hM; positivity) (by norm_num)
    (by norm_num) he (core_regular hM ha ha₁ haM hr h₀ h₁) (by norm_num) hR (by norm_num) hL₂
    (le_trans (by norm_num) hL₁) hs' hd hU (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) kernelTotal_core
  have j := (sq_mul_loopIntegralBound_le (q := 0) hM' (by norm_num) (by positivity) hU).2
  have hH := one_le_growth (M : ℂ)
  have hJ := loopIntegralBound_nonneg (M / 2) 0
  have hm : min 1 ‖(M : ℂ)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (le_min zero_le_one (norm_nonneg _)) (min_le_left _ _)
  have main : growth M * min 1 ‖(M : ℂ)‖ ^ 2 * (‖(M : ℂ)‖ ^ 2 * loopIntegralBound (M / 2) 0) ≤
      256 * growth M ^ 2 := by
    calc _ ≤ growth M * 1 * (64 * ((4 : ℚ) : ℝ) * growth M / (1 + 0 ^ 2)) := by gcongr
      _ = _ := by push_cast; ring
  refine k.trans ((mul_le_mul_of_nonneg_left main ?_).trans ?_)
  · rw [photonConst]; positivity
  · rw [coreConst, photonConst, ← mul_assoc]
    gcongr ?_ * _
    norm_num

/-! ### Complex angular variable -/

theorem edge_electron {M : ℝ} (hM : 0 < M) {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 < r)
    (h₁ : r ≤ 1) : ElectronBound M r w edgeFactor (min 1 M / 5) ((6 : ℚ) : ℝ)
      ((20000 : ℚ) : ℝ) := by
  obtain ⟨k₁, k₂, k₃⟩ := edge_pairs hM h h₀ h₁
  have hT : edgeCosine = ((6 : ℚ) : ℝ) := by norm_num [edgeCosine]
  have hΩ : edgeRemainder = ((20000 : ℚ) : ℝ) := by norm_num [edgeRemainder]
  rw [hT, hΩ] at k₁ k₂ k₃
  exact ⟨k₁, k₂, k₃⟩

theorem edge_regular {M : ℝ} (hM : 0 < M) {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 < r)
    (h₁ : r ≤ 1) : Regular M r w := by
  have hL : 0 < (longRatio r w).re := by linarith [h.long_re h₀.le h₁]
  refine regular_of_bounds (fun k ↦ Or.inl ?_) (fun h ↦ ?_) (edge_electron hM h h₀ h₁)
    (by norm_num [edgeFactor]) (by have := lt_min one_pos hM; positivity)
    (edge_loopDomain hM h h₀ h₁)
  · fin_cases k
    · change 0 < ((r : ℂ) * M).re
      rw [re_mul_ofReal, ofReal_re]
      positivity
    · exact hM
    · change 0 < (longRatio r w * M).re
      rw [re_mul_ofReal]
      positivity
  · rw [h, zero_re] at hL
    exact lt_irrefl _ hL

/-- **The bound for a complex angular variable.** -/
theorem edge_bound {M : ℝ} (hM : 0 < M) {w : ℂ} (h : EdgeAngle M w) {r : ℝ} (h₀ : 0 < r)
    (h₁ : r ≤ 1) {s : ℂ} {G : ℝ} (hs : ‖s‖ ≤ 2 * G) :
    ‖weightedC M r w s‖ ≤ edgeConst * (2 * G) * growth M ^ 2 * min 1 M ^ 4 /
      (1 + r ^ 2 * M ^ 2) := by
  have nM : ‖(M : ℂ)‖ = M := by rw [norm_real, Real.norm_of_nonneg hM.le]
  have hM' : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have hG := (norm_nonneg s).trans hs
  have hL₁ := h.long_norm_ge h₀.le h₁
  have hL₂ := h.long_norm_le h₀.le h₁
  have hd := edge_loopDomain hM h h₀ h₁
  have hS : edgeSquareSum = ((38 : ℚ) : ℝ) := by norm_num [edgeSquareSum]
  rw [hS, halfLoopFactor] at hd
  have hU : ‖(M : ℂ)‖ ^ 2 = ((4 : ℚ) : ℝ) * (M / 2) ^ 2 := by rw [nM]; push_cast; ring
  have k := norm_weightedC_domain (R := 1) (l := 27 / 10) hM'
    (by have := lt_min one_pos hM; positivity) (by norm_num) (by norm_num)
    (edge_electron hM h h₀ h₁) (edge_regular hM h h₀ h₁) le_rfl
    (by rw [norm_real, Real.norm_of_nonneg h₀.le]; exact h₁) (by norm_num) hL₂
    (le_trans (by norm_num) hL₁) hs hd hU (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) kernelTotal_edge
  obtain ⟨j₁, j₂⟩ := sq_mul_loopIntegralBound_le (q := r * (M / 2)) hM' (by norm_num)
    (by positivity) hU
  have hH := one_le_growth (M : ℂ)
  rw [nM] at k j₁ j₂
  have hJ := loopIntegralBound_nonneg (M / 2) (r * (M / 2))
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ h₀.le h₁
  have main : growth M * min 1 M ^ 2 * (M ^ 2 * loopIntegralBound (M / 2) (r * (M / 2))) ≤
      1024 * growth M ^ 2 * min 1 M ^ 4 / (1 + r ^ 2 * M ^ 2) := by
    rcases le_total M 1 with hm | hm
    · rw [min_eq_right hm, le_div_iff₀ (by positivity)]
      have m2 : M ^ 2 ≤ 1 := pow_le_one₀ hM.le hm
      have : r ^ 2 * M ^ 2 ≤ 1 := (mul_le_of_le_one_left (by positivity) hr2).trans m2
      calc _ ≤ growth M * M ^ 2 * (M ^ 2 / 2) * (1 + 1) := by gcongr
        _ = 1 * growth M * M ^ 4 := by ring
        _ ≤ 1024 * (growth M * growth M) * M ^ 4 := by
            gcongr
            · norm_num
            · exact le_mul_of_one_le_left (by linarith) hH
        _ = _ := by ring
    · rw [min_eq_left hm, one_pow, one_pow, mul_one, mul_one]
      calc _ ≤ growth M * (64 * ((4 : ℚ) : ℝ) * growth M / (1 + (r * (M / 2)) ^ 2)) := by gcongr
        _ = 256 * growth M ^ 2 / (1 + r ^ 2 * M ^ 2 / 4) := by push_cast; ring
        _ ≤ 256 * growth M ^ 2 / ((1 + r ^ 2 * M ^ 2) / 4) := by
            gcongr
            linarith
        _ = _ := by field_simp; norm_num
  refine k.trans ((mul_le_mul_of_nonneg_left main ?_).trans ?_)
  · rw [photonConst]; positivity
  · have : ∀ a : ℝ, a * (1024 * growth M ^ 2 * min 1 M ^ 4 / (1 + r ^ 2 * M ^ 2)) =
        a * 1024 * growth M ^ 2 * min 1 M ^ 4 / (1 + r ^ 2 * M ^ 2) := fun a ↦ by ring
    rw [this, edgeConst, photonConst]
    have e : 2 * G * (1 ^ 4 * (27 / 10) ^ 2) * ((847793157048 : ℚ) : ℝ) * (1 / 2)⁻¹ ^ 3 / 25 *
        11 * 1024 ≤ 2 * 10 ^ 17 * (2 * G) := by
      have : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * 10 ^ 17 → c * (2 * G) ≤ 2 * 10 ^ 17 * (2 * G) :=
        fun c _ hc ↦ by gcongr
      refine le_trans (le_of_eq ?_) (this ((1 ^ 4 * (27 / 10) ^ 2) * ((847793157048 : ℚ) : ℝ) *
        (1 / 2)⁻¹ ^ 3 / 25 * 11 * 1024) (by positivity) (by norm_num))
      ring
    gcongr

end QED.FourLoop.SetFourA.Num.Bound
