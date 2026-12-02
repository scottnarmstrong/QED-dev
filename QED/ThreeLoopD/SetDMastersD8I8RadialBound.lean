/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI8RemAnalytic
import QED.ThreeLoopD.SetDMastersI3IdentifyI13Uniform

/-!
# Local domination of the once-subtracted I₈ radial integrand

At positive real part, subtracting only the leading power suffices.
The angular expansion and the massive bubble remainder give an
integrable common bound on compact subsets.
-/

public section

open Complex MeasureTheory Set Metric QED.DimReg

namespace QED.ThreeLoopD

/-- Subtract only the leading large-momentum power on the positive strip. -/
@[expose]
noncomputable def d8I8LeadingSub (t : ℝ) (ε : ℂ) : ℂ :=
  i8RemInt1 t ε - i13Al0 ε ^ 2 * (t : ℂ) ^ (-3 * ε)

private theorem i8Coeff_bound {K : Set ℂ} (hK : IsCompact K)
    (hz : ∀ z ∈ K, ‖z‖ < 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ‖i13Al0 z‖ ≤ B ∧ ‖i13Al1 z‖ ≤ B ∧
      ‖i13Al2 z‖ ≤ B ∧ ‖i13Be0 z‖ ≤ B ∧ ‖i13Be1 z‖ ≤ B ∧
      ‖i8Nrm z‖ ≤ B ∧ ‖i8Kap z‖ ≤ B := by
  let f (z : ℂ) := ‖i13Al0 z‖ + ‖i13Al1 z‖ + ‖i13Al2 z‖ + ‖i13Be0 z‖ +
    ‖i13Be1 z‖ + ‖i8Nrm z‖ + ‖i8Kap z‖
  have hf : ContinuousOn f K := by
    intro z h
    obtain ⟨h0, h1, h2, h3, h4⟩ := differentiableAt_i13_coeffs (hz z h)
    have h5 := differentiableAt_i8Nrm (hz z h)
    have h6 := differentiableAt_i8Kap (hz z h)
    apply ContinuousAt.continuousWithinAt
    unfold f
    exact ((((((h0.continuousAt.norm.add h1.continuousAt.norm).add
      h2.continuousAt.norm).add h3.continuousAt.norm).add h4.continuousAt.norm).add
      h5.continuousAt.norm).add h6.continuousAt.norm)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun z h => ?_⟩
  have H := ((le_abs_self (f z)).trans (by simpa only [Real.norm_eq_abs] using hB z h)).trans
    (le_max_left B 1)
  unfold f at H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [norm_nonneg (i13Al0 z),
    norm_nonneg (i13Al1 z), norm_nonneg (i13Al2 z), norm_nonneg (i13Be0 z),
    norm_nonneg (i13Be1 z), norm_nonneg (i8Nrm z), norm_nonneg (i8Kap z)]

private theorem i8Bubble_leading_bound {ε : ℂ} (hn : ‖ε‖ < 1 / 2) (hs : 0 ≤ ε.re)
    {t B C : ℝ} (ht : 1 ≤ t) (hB : 0 < B) (hC : 0 < C)
    (he : ‖i13Bub ε t - i13BubAsymStrip ε t‖ ≤ C / t ^ 3)
    (h1 : ‖i13Al1 ε‖ ≤ B) (h2 : ‖i13Al2 ε‖ ≤ B) (h3 : ‖i13Be0 ε‖ ≤ B)
    (h4 : ‖i13Be1 ε‖ ≤ B) :
    ‖i13Bub ε t - i13Al0 ε * (t : ℂ) ^ (-ε)‖ ≤ (C + 4 * B) / t := by
  have ht₀ := zero_lt_one.trans_le ht
  have hne : 1 - 2 * ε ≠ 0 := by
    intro h
    have H := congrArg Complex.re h
    norm_num [sub_re, mul_re] at H
    linarith [re_le_norm ε]
  rw [i13BubAsymStrip_eq hne] at he
  let u := (t : ℂ) ^ (-ε)
  have hu : ‖u‖ ≤ 1 := by
    unfold u
    rw [norm_cpow_eq_rpow_re_of_pos ht₀, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr hs)
  have hX {x y : ℂ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x * u + y‖ ≤ 2 * B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul hx hu (norm_nonneg _) hB.le]
  have htp (n : ℕ) : ‖(t : ℂ) ^ n‖ = t ^ n := by
    rw [norm_pow, norm_real, Real.norm_of_nonneg ht₀.le]
  have hdiv {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) : c / t ^ n ≤ c / t :=
    div_le_div_of_nonneg_left hc ht₀ (by simpa only [pow_one] using pow_le_pow_right₀ ht hn)
  have e : i13Bub ε t - i13Al0 ε * u =
      (i13Bub ε t - i13BubAsym ε t) + ((i13Al1 ε * u + i13Be0 ε) / t +
        (i13Al2 ε * u + i13Be1 ε) / (t : ℂ) ^ 2) := by
    unfold i13BubAsym
    dsimp only [u]
    ring
  rw [e]
  have hL : ‖(i13Al1 ε * u + i13Be0 ε) / (t : ℂ)‖ ≤ 2 * B / t := by
    rw [norm_div, norm_real, Real.norm_of_nonneg ht₀.le]
    exact div_le_div_of_nonneg_right (hX h1 h3) ht₀.le
  have hR : ‖(i13Al2 ε * u + i13Be1 ε) / (t : ℂ) ^ 2‖ ≤ 2 * B / t := by
    rw [norm_div, htp]
    exact (div_le_div_of_nonneg_right (hX h2 h4) (by positivity)).trans (hdiv (by positivity)
      (by norm_num))
  calc
    _ ≤ C / t + (2 * B / t + 2 * B / t) :=
      (norm_add_le _ _).trans (add_le_add (he.trans (hdiv hC.le (by norm_num)))
        ((norm_add_le _ _).trans (add_le_add hL hR)))
    _ = _ := by ring

private theorem i8Ang_leading_bound {ε : ℂ} (hn : ‖ε‖ < 1 / 2) {t B : ℝ} (ht : 1 ≤ t)
    (hB : 0 < B) (hN : ‖i8Nrm ε‖ ≤ B) (hK : ‖i8Kap ε‖ ≤ B) :
    ‖i8Ang ε t - 1 / (t : ℂ)‖ ≤ 17 * B / t ^ 2 := by
  have ht₀ := zero_lt_one.trans_le ht
  have hE := norm_i8AngE_le ((re_le_norm ε).trans (le_of_lt hn)) ht₀
  rw [i8Ang_asym hn ht₀, show (1 : ℂ) / t - i8Kap ε / t ^ 2 +
    16 * i8Nrm ε * i8AngE ε t / t ^ 2 - 1 / t =
    -(i8Kap ε / t ^ 2) + 16 * i8Nrm ε * i8AngE ε t / t ^ 2 by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_div, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    norm_pow, norm_real, Real.norm_of_nonneg ht₀.le]
  have he : ‖i8AngE ε t‖ ≤ 1 := hE.trans (inv_le_one_of_one_le₀ ht)
  calc
    _ ≤ B / t ^ 2 + (16 * B * 1) / t ^ 2 := by gcongr
    _ = _ := by ring

/-- Uniform integrable tail for the leading subtraction. -/
theorem d8_norm_i8LeadingSub {K : Set ℂ} (hK : IsCompact K) {a : ℝ} (ha : 0 < a)
    (hε : ∀ z ∈ K, a ≤ z.re ∧ ‖z‖ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t →
      ‖d8I8LeadingSub t z‖ ≤ C * t ^ (-1 - a) := by
  obtain ⟨B, hB, hBs⟩ := i8Coeff_bound hK fun z hz => (hε z hz).2
  obtain ⟨E, hE, hEs⟩ := norm_i13BubSub_strip_le hK
    (by norm_num : (1 / 2 : ℝ) < 1) le_rfl (fun z hz =>
      ⟨ha.le.trans (hε z hz).1, (re_le_norm z).trans (hε z hz).2.le⟩)
  refine ⟨17 * B + (E + 4 * B) * (1 + B), by positivity, fun ε hz t ht => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, hN, hκ⟩ := hBs ε hz
  obtain ⟨hs, hn⟩ := hε ε hz
  have ht₀ := zero_lt_one.trans_le ht
  let u := (t : ℂ) ^ (-ε)
  let b := i13Bub ε t
  let A := i8Ang ε t
  let p := i13Al0 ε * u
  have hu : ‖u‖ ≤ t ^ (-a) := by
    unfold u
    rw [norm_cpow_eq_rpow_re_of_pos ht₀, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have hu' : ‖u‖ ≤ 1 := hu.trans (Real.rpow_le_one_of_one_le_of_nonpos ht (neg_nonpos.mpr ha.le))
  have hb : ‖b‖ ≤ 1 := norm_i13Bub_le_one_of_re_nonneg (ha.le.trans hs) ht₀.le
  have hp : ‖p‖ ≤ B := by
    unfold p
    rw [norm_mul]
    exact (mul_le_mul h0 hu' (norm_nonneg _) hB.le).trans_eq (mul_one _)
  have hbp : ‖b + p‖ ≤ 1 + B := (norm_add_le _ _).trans (add_le_add hb hp)
  have hd := i8Bubble_leading_bound hn (ha.le.trans hs) ht hB hE (hEs ε hz t ht) h1 h2 h3 h4
  have hA := i8Ang_leading_bound hn ht hB hN hκ
  have e : d8I8LeadingSub t ε = (t : ℂ) * u * b ^ 2 * (A - 1 / (t : ℂ)) +
      u * (b - p) * (b + p) := by
    unfold d8I8LeadingSub i8RemInt1
    have h := i13_cpow_lin ht₀ 1 1 ε
    have H := i13_cpow_lin ht₀ 0 3 ε
    simp only [cpow_one, cpow_zero, Nat.cast_one, Nat.cast_ofNat, one_mul, pow_one] at h H
    rw [show 1 - ε = 1 + -ε by ring, h, show -3 * ε = 0 + 3 * -ε by ring, H]
    dsimp only [u, b, A, p]
    field_simp [ofReal_ne_zero.mpr ht₀.ne']
    ring
  rw [e]
  have hL : ‖(t : ℂ) * u * b ^ 2 * (A - 1 / (t : ℂ))‖ ≤ 17 * B * (t ^ (-a) / t) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht₀.le]
    calc
      _ ≤ t * t ^ (-a) * 1 ^ 2 * (17 * B / t ^ 2) := by gcongr
      _ = 17 * B * (t ^ (-a) / t) := by field_simp
  have hR : ‖u * (b - p) * (b + p)‖ ≤ (E + 4 * B) * (1 + B) * (t ^ (-a) / t) := by
    rw [norm_mul, norm_mul]
    calc
      _ ≤ t ^ (-a) * ((E + 4 * B) / t) * (1 + B) := by gcongr
      _ = (E + 4 * B) * (1 + B) * (t ^ (-a) / t) := by ring
  refine (norm_add_le _ _).trans ((add_le_add hL hR).trans_eq ?_)
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht₀,
    show -a + -1 = -1 - a by ring]
  ring

/-- Uniform small-momentum bound on the positive strip. -/
theorem d8_norm_i8_small {K : Set ℂ} (hK : IsCompact K)
    (hε : ∀ z ∈ K, 0 ≤ z.re ∧ ‖z‖ < 1 / 2) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ t ∈ Ioo (0 : ℝ) 1, ‖i8RemInt1 t z‖ ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨B, hB, hA⟩ := i8Coeff_bound hK fun z hz => (hε z hz).2
  refine ⟨B, fun z hz t ht => ?_⟩
  have hn := (re_le_norm z).trans (hε z hz).2.le
  have h1 := norm_i13Bub_le_one_of_re_nonneg (hε z hz).1 ht.1.le
  have h2 : ‖i8Ang z t‖ ≤ B * t⁻¹ := by
    rw [i8Ang_eq, norm_mul]
    exact mul_le_mul (hA z hz).2.2.2.2.2.1 (norm_i8J_le hn ht.1) (norm_nonneg _) hB.le
  unfold i8RemInt1
  rw [norm_mul, norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos ht.1, sub_re, one_re]
  calc
    _ ≤ t ^ (1 - z.re) * 1 ^ 2 * (B * t⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 _)
        (Real.rpow_nonneg ht.1.le _)) h2 (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _))
    _ = B * t ^ (-z.re) := by
      rw [← Real.rpow_neg_one]
      calc
        _ = B * (t ^ (1 - z.re) * t ^ (-1 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add ht.1, show 1 - z.re + -1 = -z.re by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)) hB.le

end QED.ThreeLoopD
