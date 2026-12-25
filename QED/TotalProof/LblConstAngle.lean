/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstAngW
import all QED.TotalProof.LblConstSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The constant of the light-by-light term: the integral over the angle

`angW q` is a quotient `G / sin` with `G` twice continuously differentiable, even about `0` and `π`,
and zero there. Hence it tends to `0` at both ends and its derivative is integrable, so the integral
of `sin² θ · tot` is the integral of `angRest`, which is a sum of six master integrals.
-/

public section

open Real MeasureTheory Set Filter Topology

namespace QED.TotalProof.Lbl

/-! ### Quotients by the sine -/

private theorem even_bounds {G : ℝ → ℝ} {a M r : ℝ} (hG : ContDiff ℝ 2 G) (h0 : G a = 0)
    (he : ∀ x, G (a - x) = G (a + x))
    (hM : ∀ x ∈ Icc (a - r) (a + r), |deriv (deriv G) x| ≤ M) {x : ℝ} (hx : |x - a| ≤ r) :
    |deriv G x| ≤ M * |x - a| ∧ |G x| ≤ M * |x - a| * |x - a| := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv G) := by
    have h : ContDiff ℝ (1 + 1) G := by simpa [one_add_one_eq_two] using hG
    exact (contDiff_succ_iff_deriv.1 h).2.2
  have hd2 : Differentiable ℝ (deriv G) := hd1.differentiable (by norm_num)
  have ha : deriv G a = 0 := by
    have h1 : HasDerivAt (fun x => G (a - x)) (-deriv G a) 0 := by
      have h := (hd (a - 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub a)
      refine HasDerivAt.congr_deriv (f := fun x => G (a - x)) h ?_
      simp
    have h2 : HasDerivAt (fun x => G (a + x)) (deriv G a) 0 := by
      have h := (hd (a + 0)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add a)
      refine HasDerivAt.congr_deriv (f := fun x => G (a + x)) h ?_
      simp
    have h3 := (h1.congr_of_eventuallyEq (.of_forall fun x => (he x).symm)).unique h2
    linarith
  have key : ∀ y, |y - a| ≤ r → |deriv G y| ≤ M * |y - a| := fun y hy => by
    have h := (convex_Icc (a - r) (a + r)).norm_image_sub_le_of_norm_deriv_le (f := deriv G)
      (C := M)
      (fun z _ => hd2 z) (fun z hz => by simpa using hM z hz)
      (show a ∈ Icc (a - r) (a + r) from ⟨by linarith, by linarith⟩)
      (show y ∈ Icc (a - r) (a + r) from
        ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩)
    simpa [ha] using h
  refine ⟨key x hx, ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨by linarith, by linarith⟩)
  have h := (convex_Icc (a - |x - a|) (a + |x - a|)).norm_image_sub_le_of_norm_deriv_le (f := G)
    (C := M * |x - a|) (fun z _ => hd z) (fun z hz => by
      have hz' : |z - a| ≤ |x - a| := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact (key z (hz'.trans hx)).trans (mul_le_mul_of_nonneg_left hz' hM0))
    (show a ∈ Icc (a - |x - a|) (a + |x - a|) from
      ⟨by linarith [abs_nonneg (x - a)], by linarith [abs_nonneg (x - a)]⟩)
    (show x ∈ Icc (a - |x - a|) (a + |x - a|) from
      ⟨by linarith [neg_abs_le (x - a)], by linarith [le_abs_self (x - a)]⟩)
  simpa [h0] using h

/-- A quotient `F = G / sin` on `(0, π)`, with `G` twice continuously differentiable, even about
both ends and zero there: its derivative is integrable with integral zero. -/
theorem integral_deriv_quot_sin {F F' G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (h0 : G 0 = 0) (h1 : G π = 0)
    (e0 : ∀ x, G (-x) = G x) (e1 : ∀ x, G (π - x) = G (π + x))
    (hF : ∀ x ∈ Ioo 0 π, F x = G x / sin x) (hF' : ∀ x ∈ Ioo 0 π, HasDerivAt F (F' x) x) :
    IntervalIntegrable F' volume 0 π ∧ ∫ x in (0 : ℝ)..π, F' x = 0 := by
  have hd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv G) := by
    have h : ContDiff ℝ (1 + 1) G := by simpa [one_add_one_eq_two] using hG
    exact (contDiff_succ_iff_deriv.1 h).2.2
  have hc2 : Continuous (deriv (deriv G)) := hd1.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := 2 * π)).exists_bound_of_continuousOn
    hc2.continuousOn
  have hπ := pi_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, by linarith⟩)
  -- the bounds by the sine
  have hb : ∀ x ∈ Ioo 0 π, |deriv G x| ≤ 2 * M * sin x ∧ |G x| ≤ 4 * M * sin x ^ 2 := by
    intro x hx
    obtain ⟨y, hy0, hy1, hy2, hy3⟩ : ∃ y, 0 ≤ y ∧ y ≤ 2 * sin x ∧ |deriv G x| ≤ M * y ∧
        |G x| ≤ M * y * y := by
      have hp4 := pi_le_four
      have half : ∀ z, 0 ≤ z → z ≤ π / 2 → z ≤ 2 * sin z := fun z hz hz' => by
        have h := mul_le_sin hz hz'
        have h2 : z ≤ 2 * (2 / π * z) := by
          rw [show 2 * (2 / π * z) = 4 / π * z by ring]
          exact le_mul_of_one_le_left hz ((one_le_div hπ).2 hp4)
        linarith
      rcases le_total x (π / 2) with h | h
      · have b := even_bounds (a := 0) (M := M) (r := π) hG h0 (fun z => by simpa using e0 z)
          (fun z hz => hM z ⟨by linarith [hz.1], by linarith [hz.2]⟩) (x := x)
          (by rw [sub_zero, abs_of_pos hx.1]; exact hx.2.le)
        rw [sub_zero, abs_of_pos hx.1] at b
        exact ⟨x, hx.1.le, half x hx.1.le h, b.1, b.2⟩
      · have b := even_bounds (a := π) (M := M) (r := π) hG h1 e1
          (fun z hz => hM z ⟨by linarith [hz.1], by linarith [hz.2]⟩) (x := x)
          (by rw [abs_sub_comm, abs_of_pos (show 0 < π - x by linarith [hx.2])]; linarith [hx.1])
        rw [abs_sub_comm x π, abs_of_pos (show 0 < π - x by linarith [hx.2])] at b
        refine ⟨π - x, by linarith [hx.2], ?_, b.1, b.2⟩
        have := half (π - x) (by linarith [hx.2]) (by linarith)
        rwa [sin_pi_sub] at this
    constructor
    · refine hy2.trans ?_
      nlinarith
    · refine hy3.trans ?_
      have : y * y ≤ (2 * sin x) * (2 * sin x) := mul_self_le_mul_self hy0 hy1
      nlinarith
  have hsin : ∀ x ∈ Ioo 0 π, 0 < sin x := fun x hx => sin_pos_of_pos_of_lt_pi hx.1 hx.2
  -- the derivative is bounded and continuous on the open interval
  have hform : ∀ x ∈ Ioo 0 π, F' x = (deriv G x * sin x - G x * cos x) / sin x ^ 2 := by
    intro x hx
    have h := ((hd x).hasDerivAt.div (hasDerivAt_sin x) (hsin x hx).ne').congr_of_eventuallyEq
      (f₁ := F) (by filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using hF z hz)
    exact (hF' x hx).unique h
  have hbd : ∀ x ∈ Ioo 0 π, ‖F' x‖ ≤ 6 * M := by
    intro x hx
    have hs := hsin x hx
    obtain ⟨b1, b2⟩ := hb x hx
    rw [hform x hx, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hs 2),
      div_le_iff₀ (pow_pos hs 2)]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hs]
    have b3 := abs_cos_le_one x
    nlinarith [mul_le_mul_of_nonneg_right b1 hs.le, mul_le_mul b2 b3 (abs_nonneg _) (by positivity)]
  have hint : IntervalIntegrable F' volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hπ.le]
    have hcont : ContinuousOn F' (Ioo 0 π) := by
      refine ContinuousOn.congr (f := fun x => (deriv G x * sin x - G x * cos x) / sin x ^ 2)
        ?_ hform
      refine ContinuousOn.div ?_ (continuous_sin.pow 2).continuousOn
        fun x hx => (pow_pos (hsin x hx) 2).ne'
      exact ((hd1.continuous.mul continuous_sin).sub (hd.continuous.mul
          continuous_cos)).continuousOn
    refine Integrable.mono' (g := fun _ => 6 * M) (integrableOn_const (by simp))
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hbd)
  have hFb : ∀ x ∈ Ioo 0 π, |F x| ≤ 4 * M * sin x := by
    intro x hx
    have hs := hsin x hx
    rw [hF x hx, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    refine (hb x hx).2.trans (le_of_eq (by ring))
  have lim : ∀ (a : ℝ) (l : Filter ℝ), sin a = 0 → l ≤ 𝓝 a → Ioo 0 π ∈ l → Tendsto F l (𝓝 0) := by
    intro a l ha hl hm
    refine squeeze_zero_norm' (a := fun x => 4 * M * sin x)
      (by filter_upwards [hm] with x hx using hFb x hx) ?_
    have h : Tendsto (fun x => 4 * M * sin x) (𝓝 a) (𝓝 (4 * M * sin a)) :=
      (continuous_const.mul continuous_sin).tendsto a
    rw [ha, mul_zero] at h
    exact h.mono_left hl
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hπ hF' hint
    (lim 0 _ sin_zero nhdsWithin_le_nhds (Ioo_mem_nhdsGT hπ))
    (lim π _ sin_pi nhdsWithin_le_nhds (Ioo_mem_nhdsLT hπ)), sub_zero]

/-! ### The regular quotient at the ends -/

theorem sinRatio_neg (θ : ℝ) : ∀ n : ℕ, sinRatio n (-θ) = sinRatio n θ
  | 0 => rfl
  | 1 => by simp [sinRatio]
  | n + 2 => by rw [sinRatio, sinRatio, sinRatio_neg θ n, mul_neg, cos_neg]

theorem sinRatio_pi (θ : ℝ) : ∀ n : ℕ, sinRatio n (π - θ) = sinRatio n (π + θ)
  | 0 => rfl
  | 1 => by simp [sinRatio, cos_pi_sub, cos_add]
  | n + 2 => by
    rw [sinRatio, sinRatio, sinRatio_pi θ n,
      show ((n : ℝ) + 2) * (π - θ) = ((n + 2 : ℕ) : ℝ) * π - ((n : ℝ) + 2) * θ by push_cast; ring,
      show ((n : ℝ) + 2) * (π + θ) = ((n + 2 : ℕ) : ℝ) * π + ((n : ℝ) + 2) * θ by push_cast; ring,
      cos_sub, cos_add, sin_nat_mul_pi]
    ring

theorem sinRatio_zero_right : ∀ n : ℕ, sinRatio n 0 = (n : ℝ) + 1
  | 0 => by simp [sinRatio]
  | 1 => by simp [sinRatio]; norm_num
  | n + 2 => by rw [sinRatio, sinRatio_zero_right n, mul_zero, cos_zero]; push_cast; ring

theorem sinRatio_pi_right : ∀ n : ℕ, sinRatio n π = (-1) ^ n * ((n : ℝ) + 1)
  | 0 => by simp [sinRatio]
  | 1 => by simp [sinRatio]; norm_num
  | n + 2 => by
    rw [sinRatio, sinRatio_pi_right n,
      show ((n : ℝ) + 2) * π = ((n + 2 : ℕ) : ℝ) * π by push_cast; ring,
      cos_nat_mul_pi, pow_add]
    push_cast; ring

theorem sinQuot_zero {q : ℝ} (hq : |q| < 1) :
    sinQuot q 0 = -log (1 - q) - log q * (q / (1 - q)) := by
  have h1 := hasSum_pow_div_log_of_abs_lt_one hq
  have h2 := (hasSum_geometric_of_abs_lt_one hq).mul_left q
  have h := h1.sub (h2.mul_left (log q))
  unfold sinQuot
  rw [← div_eq_mul_inv] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun n => ?_
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [sinRatio_zero_right]; unfold sinCoef; field_simp; ring

theorem sinQuot_pi {q : ℝ} (hq : |q| < 1) :
    sinQuot q π = log (1 + q) - log q * (q / (1 + q)) := by
  have hq' : |-q| < 1 := by rwa [abs_neg]
  have h1 := (hasSum_pow_div_log_of_abs_lt_one hq').neg
  have h2 := (hasSum_geometric_of_abs_lt_one hq').mul_left q
  have h := h1.sub (h2.mul_left (log q))
  unfold sinQuot
  rw [← div_eq_mul_inv, neg_neg, sub_neg_eq_add] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun n => ?_
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [sinRatio_pi_right, neg_pow q (n + 1), neg_pow q n]; unfold sinCoef; field_simp; ring

/-! ### The antiderivative as a quotient -/

/-- `(c² - 1) angU q c`. -/
noncomputable def redU (q c : ℝ) : ℝ :=
  (-4) * (-32 * c ^ (5 : ℕ) * q ^ (3 : ℕ) - 48 * c ^ (4 : ℕ) * q ^ (4 : ℕ) - 48 * c ^ (4 : ℕ)
    * q ^ (2 : ℕ) + 8 * c ^ (2 : ℕ) * q ^ (6 : ℕ) + 170 * c ^ (2 : ℕ) * q ^ (4 : ℕ) + 170 * c ^
    (2 : ℕ) * q ^ (2 : ℕ) + 8 * c ^ (2 : ℕ) - 17 * c * q ^ (5 : ℕ) - 36 * c * q ^ (3 : ℕ) - 17 *
    c * q - 8 * q ^ (6 : ℕ) - 71 * q ^ (4 : ℕ) - 71 * q ^ (2 : ℕ) - 8) / (q ^ (6 : ℕ) * (-2 * c
    * q + q ^ (2 : ℕ) + 1))

/-- `(c² - 1) angV q c`. -/
noncomputable def redV (q c : ℝ) : ℝ :=
  2 * (-32 * c ^ (5 : ℕ) * q ^ (5 : ℕ) - 32 * c ^ (5 : ℕ) * q ^ (3 : ℕ) - 44 * c ^ (4 : ℕ) * q
    ^ (6 : ℕ) + 272 * c ^ (4 : ℕ) * q ^ (4 : ℕ) - 44 * c ^ (4 : ℕ) * q ^ (2 : ℕ) - 54 * c ^ (3 :
    ℕ) * q ^ (7 : ℕ) + 1582 * c ^ (3 : ℕ) * q ^ (5 : ℕ) + 1582 * c ^ (3 : ℕ) * q ^ (3 : ℕ) - 54
    * c ^ (3 : ℕ) * q + 54 * c ^ (2 : ℕ) * q ^ (8 : ℕ) - 722 * c ^ (2 : ℕ) * q ^ (6 : ℕ) - 1942
    * c ^ (2 : ℕ) * q ^ (4 : ℕ) - 722 * c ^ (2 : ℕ) * q ^ (2 : ℕ) + 54 * c ^ (2 : ℕ) + 54 * c *
    q ^ (7 : ℕ) - 2009 * c * q ^ (5 : ℕ) - 2009 * c * q ^ (3 : ℕ) + 54 * c * q - 54 * q ^ (8 :
    ℕ) + 919 * q ^ (6 : ℕ) + 2282 * q ^ (4 : ℕ) + 919 * q ^ (2 : ℕ) - 54) / (9 * q ^ (7 : ℕ) *
    (-2 * c * q + q ^ (2 : ℕ) + 1))

/-- `(c² - 1) angY q c`. -/
noncomputable def redY (q c : ℝ) : ℝ :=
  (-4) * (64 * c ^ (6 : ℕ) * q ^ (6 : ℕ) - 64 * c ^ (6 : ℕ) * q ^ (4 : ℕ) + 56 * c ^ (5 : ℕ) *
    q ^ (7 : ℕ) - 360 * c ^ (5 : ℕ) * q ^ (5 : ℕ) + 304 * c ^ (5 : ℕ) * q ^ (3 : ℕ) + 64 * c ^
    (4 : ℕ) * q ^ (8 : ℕ) - 1192 * c ^ (4 : ℕ) * q ^ (6 : ℕ) - 680 * c ^ (4 : ℕ) * q ^ (4 : ℕ) +
    1808 * c ^ (4 : ℕ) * q ^ (2 : ℕ) - 162 * c ^ (3 : ℕ) * q ^ (9 : ℕ) + 974 * c ^ (3 : ℕ) * q ^
    (7 : ℕ) + 3996 * c ^ (3 : ℕ) * q ^ (5 : ℕ) - 80 * c ^ (3 : ℕ) * q ^ (3 : ℕ) - 2160 * c ^ (3
    : ℕ) * q + 54 * c ^ (2 : ℕ) * q ^ (10 : ℕ) - 230 * c ^ (2 : ℕ) * q ^ (8 : ℕ) + 182 * c ^ (2
    : ℕ) * q ^ (6 : ℕ) - 1226 * c ^ (2 : ℕ) * q ^ (4 : ℕ) - 1948 * c ^ (2 : ℕ) * q ^ (2 : ℕ) +
    600 * c ^ (2 : ℕ) + 162 * c * q ^ (9 : ℕ) - 1642 * c * q ^ (7 : ℕ) - 4095 * c * q ^ (5 : ℕ)
    + 694 * c * q ^ (3 : ℕ) + 2313 * c * q - 54 * q ^ (10 : ℕ) + 319 * q ^ (8 : ℕ) + 1864 * q ^
    (6 : ℕ) + 1511 * q ^ (4 : ℕ) - 472 * q ^ (2 : ℕ) - 600) / (9 * (q - 1) * (q + 1) * q ^ (5 :
    ℕ) * (-2 * c * q + q ^ (2 : ℕ) + 1) ^ (2 : ℕ))

/-- `sin θ` times `angW q θ`. -/
noncomputable def angNum (q θ : ℝ) : ℝ :=
  sin θ ^ 2 * angZ q (cos θ) - (redU q (cos θ) * sinQuot q θ +
    redV q (cos θ) * log (sideSq q θ) + log q * redY q (cos θ))

theorem angW_eq_div {q θ : ℝ} (hq : |q| < 1) (hs : sin θ ≠ 0) : angW q θ = angNum q θ / sin θ := by
  have hsc : sin θ ^ 2 = -((cos θ - 1) * (cos θ + 1)) := by linear_combination sin_sq_add_cos_sq θ
  have h12 : (cos θ - 1) * (cos θ + 1) ≠ 0 := by
    intro h; rw [h, neg_zero] at hsc; exact hs (pow_eq_zero_iff two_ne_zero |>.1 hsc)
  have h1 := left_ne_zero_of_mul h12
  have h2 := right_ne_zero_of_mul h12
  have eU : redU q (cos θ) = -(sin θ ^ 2 * angU q (cos θ)) := by
    rw [hsc]; unfold redU angU; field_simp
  have eV : redV q (cos θ) = -(sin θ ^ 2 * angV q (cos θ)) := by
    rw [hsc]; unfold redV angV; field_simp
  have eY : redY q (cos θ) = -(sin θ ^ 2 * angY q (cos θ)) := by
    rw [hsc]; unfold redY angY; field_simp
  unfold angW angNum
  rw [← sinQuot_mul_sin hq, eU, eV, eY]
  field_simp
  ring

theorem angNum_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : angNum q 0 = 0 := by
  have h1 : 1 - q ≠ 0 := by linarith
  have h2 : q - 1 ≠ 0 := by linarith
  have h3 : q + 1 ≠ 0 := by linarith
  have hs : -2 * 1 * q + q ^ 2 + 1 = (1 - q) ^ 2 := by ring
  have e1 : redU q 1 = 2 * redV q 1 := by unfold redU redV; rw [hs]; field_simp; ring
  have e2 : redY q 1 = redU q 1 * (q / (1 - q)) := by
    unfold redU redY; rw [hs]; field_simp; ring
  unfold angNum
  rw [sin_zero, cos_zero, sinQuot_zero (abs_lt.2 ⟨by linarith, hq1⟩),
    show sideSq q 0 = (1 - q) ^ 2 by unfold sideSq; rw [cos_zero]; ring, log_pow, e2, e1]
  push_cast; ring

theorem angNum_pi {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : angNum q π = 0 := by
  have h1 : 1 + q ≠ 0 := by linarith
  have h2 : q - 1 ≠ 0 := by linarith
  have h3 : q + 1 ≠ 0 := by linarith
  have hs : -2 * (-1) * q + q ^ 2 + 1 = (1 + q) ^ 2 := by ring
  have e1 : redU q (-1) = -2 * redV q (-1) := by unfold redU redV; rw [hs]; field_simp; ring
  have e2 : redY q (-1) = redU q (-1) * (q / (1 + q)) := by
    unfold redU redY; rw [hs]; field_simp; ring
  unfold angNum
  rw [sin_pi, cos_pi, sinQuot_pi (abs_lt.2 ⟨by linarith, hq1⟩),
    show sideSq q π = (1 + q) ^ 2 by unfold sideSq; rw [cos_pi]; ring, log_pow, e2, e1]
  push_cast; ring

theorem contDiff_sideSq (q : ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (sideSq q) := by
  unfold sideSq; fun_prop

theorem contDiff_angNum {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : ContDiff ℝ 2 (angNum q) := by
  have habs : |q| < 1 := abs_lt.2 ⟨by linarith, hq1⟩
  have h2 : q - 1 ≠ 0 := by linarith
  have h3 : q + 1 ≠ 0 := by linarith
  have hs : ∀ θ, -2 * cos θ * q + q ^ 2 + 1 ≠ 0 := fun θ => by
    rw [← sideSq_eq]; exact (sideSq_pos habs θ).ne'
  have hc : ContDiff ℝ 2 cos := contDiff_cos
  have cU : ContDiff ℝ 2 fun θ => redU q (cos θ) := by
    unfold redU
    exact ContDiff.div (by fun_prop) (by fun_prop) fun θ => mul_ne_zero (by positivity) (hs θ)
  have cV : ContDiff ℝ 2 fun θ => redV q (cos θ) := by
    unfold redV
    exact ContDiff.div (by fun_prop) (by fun_prop) fun θ => mul_ne_zero (by positivity) (hs θ)
  have cY : ContDiff ℝ 2 fun θ => redY q (cos θ) := by
    unfold redY
    exact ContDiff.div (by fun_prop) (by fun_prop) fun θ =>
      mul_ne_zero (by positivity) (pow_ne_zero _ (hs θ))
  have cZ : ContDiff ℝ 2 fun θ => angZ q (cos θ) := by
    unfold angZ
    exact ContDiff.div (by fun_prop) (by fun_prop) fun θ =>
      mul_ne_zero (by positivity) (pow_ne_zero _ (hs θ))
  have cl : ContDiff ℝ 2 fun θ => log (sideSq q θ) :=
    (contDiff_sideSq q).log fun θ => (sideSq_pos habs θ).ne'
  exact ((contDiff_sin.pow 2).mul cZ).sub (((cU.mul (contDiff_sinQuot habs)).add (cV.mul cl)).add
    (contDiff_const.mul cY))

theorem angNum_neg (q θ : ℝ) : angNum q (-θ) = angNum q θ := by
  have h : sinQuot q (-θ) = sinQuot q θ := by unfold sinQuot; simp only [sinRatio_neg]
  unfold angNum sideSq
  rw [h, cos_neg, sin_neg, neg_sq]

theorem angNum_pi_sub (q θ : ℝ) : angNum q (π - θ) = angNum q (π + θ) := by
  have h : sinQuot q (π - θ) = sinQuot q (π + θ) := by unfold sinQuot; simp only [sinRatio_pi]
  have hc : cos (π - θ) = cos (π + θ) := by rw [cos_pi_sub, add_comm, cos_add_pi]
  have hs : sin (π - θ) ^ 2 = sin (π + θ) ^ 2 := by rw [sin_pi_sub, add_comm, sin_add_pi, neg_sq]
  unfold angNum sideSq
  rw [h, hc, hs]

/-- The derivative of `angW` is integrable with integral zero. -/
theorem integral_deriv_angW {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hφ : ∀ θ, 0 < θ → θ < π → triPhi (q ^ 2) 1 (sideSq q θ) =
      2 * (sinTwo q θ - log q * sinOne q θ) / (q * sin θ)) :
    IntervalIntegrable (fun θ => sin θ ^ 2 * tot (q ^ 2) 1 (sideSq q θ) - angRest q θ) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, (sin θ ^ 2 * tot (q ^ 2) 1 (sideSq q θ) - angRest q θ) = 0 :=
  integral_deriv_quot_sin (contDiff_angNum hq hq1) (angNum_zero hq hq1) (angNum_pi hq hq1)
    (angNum_neg q) (angNum_pi_sub q)
    (fun _ hx => angW_eq_div (abs_lt.2 ⟨by linarith, hq1⟩) (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne')
    fun θ hx => hasDerivAt_angW hq hq1 hx.1 hx.2 (hφ θ hx.1 hx.2)

/-! ### The remaining integrand -/

/-- The six master integrals over the angle. -/
structure AngMaster (q : ℝ) : Prop where
  inv : ∫ θ in (0 : ℝ)..π, 1 / sideSq q θ = π / (1 - q ^ 2)
  log : ∫ θ in (0 : ℝ)..π, Real.log (sideSq q θ) = 0
  logInv : ∫ θ in (0 : ℝ)..π, Real.log (sideSq q θ) / sideSq q θ =
    2 * π * Real.log (1 - q ^ 2) / (1 - q ^ 2)
  quot : ∫ θ in (0 : ℝ)..π, sinQuot q θ = π * (oddTwo q - Real.log q * oddOne q)
  quotCos : ∫ θ in (0 : ℝ)..π, sinQuot q θ * cos θ =
    π * (Polylog.Li₂ (q ^ 2) / 4 + Real.log q * Real.log (1 - q ^ 2) / 2)
  poisson : ∫ θ in (0 : ℝ)..π,
      (sinTwo q θ - Real.log q * sinOne q θ) * sin θ / sideSq q θ =
    π / (2 * q) * (Polylog.Li₂ (q ^ 2) + Real.log q * Real.log (1 - q ^ 2))

/-- `angRest` without singular quotients. -/
private noncomputable def angReg (q θ : ℝ) : ℝ :=
  mSin q * sinQuot q θ + mCot q * (sinQuot q θ * cos θ) +
    mPoisson q * ((sinTwo q θ - log q * sinOne q θ) * sin θ / sideSq q θ) +
    mLog q * log (sideSq q θ) + mLogPoisson q * (log (sideSq q θ) / sideSq q θ) +
    (mOne q + log q * mLogOne q) + (mOnePoisson q + log q * mLogOnePoisson q) * (1 / sideSq q θ)

private theorem angRest_eq_angReg {q θ : ℝ} (hq : |q| < 1) (hs : sin θ ≠ 0) :
    angRest q θ = angReg q θ := by
  have h := (sideSq_pos hq θ).ne'
  unfold angRest angReg
  rw [← sinQuot_mul_sin hq]
  field_simp
  ring

private theorem master_sum {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    mSin q * (π * (oddTwo q - log q * oddOne q)) +
      mCot q * (π * (Polylog.Li₂ (q ^ 2) / 4 + log q * log (1 - q ^ 2) / 2)) +
      mPoisson q * (π / (2 * q) * (Polylog.Li₂ (q ^ 2) + log q * log (1 - q ^ 2))) +
      mLog q * 0 + mLogPoisson q * (2 * π * log (1 - q ^ 2) / (1 - q ^ 2)) +
      π * (mOne q + log q * mLogOne q) +
      (mOnePoisson q + log q * mLogOnePoisson q) * (π / (1 - q ^ 2)) = angVal q := by
  have h2 : q - 1 ≠ 0 := by linarith
  have h3 : q + 1 ≠ 0 := by linarith
  have hd : (1 : ℝ) - q ^ 2 = -((q - 1) * (q + 1)) := by ring
  have a1 : angOddTwo q = mSin q := rfl
  have a2 : angLogOddOne q = -mSin q := by unfold angLogOddOne mSin; ring
  have a3 : angLi q = mCot q / 4 + mPoisson q / (2 * q) := by
    unfold angLi mCot mPoisson; field_simp; ring
  have a4 : angLogLog q = mCot q / 2 + mPoisson q / (2 * q) := by
    unfold angLogLog mCot mPoisson; field_simp; ring
  have a5 : angLog q = 2 * mLogPoisson q / (1 - q ^ 2) := by
    rw [hd]; unfold angLog mLogPoisson; field_simp; ring
  have a6 : angOne q = mOne q + mOnePoisson q / (1 - q ^ 2) := by
    rw [hd]; unfold angOne mOne mOnePoisson; field_simp; ring
  have a7 : angLogOne q = mLogOne q + mLogOnePoisson q / (1 - q ^ 2) := by
    rw [hd]; unfold angLogOne mLogOne mLogOnePoisson; field_simp; ring
  unfold angVal
  rw [a1, a2, a3, a4, a5, a6, a7]
  ring

theorem integral_angRest {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (hm : AngMaster q) :
    IntervalIntegrable (angRest q) volume 0 π ∧ ∫ θ in (0 : ℝ)..π, angRest q θ = angVal q := by
  have habs : |q| < 1 := abs_lt.2 ⟨by linarith, hq1⟩
  have hsne : ∀ θ, sideSq q θ ≠ 0 := fun θ => (sideSq_pos habs θ).ne'
  have cs : Continuous (sideSq q) := (contDiff_sideSq q (k := 0)).continuous
  have cl : Continuous fun θ => log (sideSq q θ) := cs.log hsne
  have cK : Continuous (sinQuot q) := (contDiff_sinQuot habs).continuous
  have c2 : Continuous (sinTwo q) :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_sinTwo habs θ).continuousAt
  have c1 : Continuous (sinOne q) :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_sinOne habs θ).continuousAt
  have cP : Continuous fun θ => (sinTwo q θ - log q * sinOne q θ) * sin θ / sideSq q θ :=
    ((c2.sub (continuous_const.mul c1)).mul continuous_sin).div cs hsne
  have cR : Continuous (angReg q) := by
    unfold angReg
    exact ((((((continuous_const.mul cK).add (continuous_const.mul (cK.mul continuous_cos))).add
      (continuous_const.mul cP)).add (continuous_const.mul cl)).add
      (continuous_const.mul (cl.div cs hsne))).add continuous_const).add
      (continuous_const.mul (continuous_const.div cs hsne))
  have hae : ∀ θ ∈ Ioo 0 π, angReg q θ = angRest q θ := fun θ h =>
    (angRest_eq_angReg habs (sin_pos_of_pos_of_lt_pi h.1 h.2).ne').symm
  have hπ := pi_pos
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hπ.le]
    have h := cR.intervalIntegrable (μ := volume) 0 π
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hπ.le] at h
    exact h.congr_fun hae measurableSet_Ioo
  · have e : ∫ θ in (0 : ℝ)..π, angRest q θ = ∫ θ in (0 : ℝ)..π, angReg q θ := by
      rw [intervalIntegral.integral_of_le hπ.le, intervalIntegral.integral_of_le hπ.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact (setIntegral_congr_fun measurableSet_Ioo hae).symm
    have i : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 π :=
      fun hf => hf.intervalIntegrable 0 π
    rw [e]
    unfold angReg
    rw [intervalIntegral.integral_add (i (by fun_prop (disch := exact hsne _)))
        (i (by fun_prop (disch := exact hsne _))),
      intervalIntegral.integral_add (i (by fun_prop (disch := exact hsne _))) (i continuous_const),
      intervalIntegral.integral_add (i (by fun_prop (disch := exact hsne _)))
        (i (by fun_prop (disch := exact hsne _))),
      intervalIntegral.integral_add (i (by fun_prop (disch := exact hsne _)))
        (i (by fun_prop (disch := exact hsne _))),
      intervalIntegral.integral_add (i (by fun_prop (disch := exact hsne _)))
        (i (by fun_prop (disch := exact hsne _))),
      intervalIntegral.integral_add (i (by fun_prop (disch := exact hsne _)))
        (i (by fun_prop (disch := exact hsne _)))]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hm.inv, hm.log,
      hm.logInv, hm.quot, hm.quotCos, hm.poisson, smul_eq_mul, sub_zero]
    exact master_sum hq hq1

/-- The integral of `sin² θ · tot` over the angle. -/
theorem integral_sin_sq_mul_tot {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hφ : ∀ θ, 0 < θ → θ < π → triPhi (q ^ 2) 1 (sideSq q θ) =
      2 * (sinTwo q θ - log q * sinOne q θ) / (q * sin θ)) (hm : AngMaster q) :
    ∫ θ in (0 : ℝ)..π, sin θ ^ 2 * tot (q ^ 2) 1 (sideSq q θ) = angVal q := by
  have h1 := integral_deriv_angW hq hq1 hφ
  have h2 := integral_angRest hq hq1 hm
  have h := intervalIntegral.integral_add h1.1 h2.1
  rw [h1.2, h2.2, zero_add] at h
  simpa using h

end QED.TotalProof.Lbl

end
