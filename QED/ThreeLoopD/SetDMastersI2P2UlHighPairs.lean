/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlHighAux
import QED.Polylog.DilogPM

/-!
# Products in the angular integral above the threshold

The six pairs of affine logarithms have roots in
`{0, t, 1, 1/t}`. Evaluating their primitives gives a common
alphabet of logarithms and the two dilogarithms of `t` and `-t`.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2Ul_hi_log_inv_sub_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    log (t⁻¹ - 1) = log (1-t) - log t := by
  have he : t⁻¹ - 1 = (1-t)/t := by field_simp [ht.1.ne']
  rw [he, log_div (sub_pos.mpr ht.2).ne' ht.1.ne']

private theorem i2P2Ul_hi_log_inv_sub_self {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    log (t⁻¹-t) = log (1-t) + log (1+t) - log t := by
  have he : t⁻¹ - t = ((1-t)*(1+t))/t := by field_simp [ht.1.ne']; ring
  have ha := (sub_pos.mpr ht.2).ne'
  have hb : 1+t ≠ 0 := by linarith [ht.1]
  rw [he, log_div (mul_ne_zero ha hb) ht.1.ne', log_mul ha hb]

private theorem i2P2Ul_hi_log_neg_sub (a b : ℝ) : log (a-b) = log (b-a) := by
  rw [← log_neg_eq_log (a-b), neg_sub]

/-- Angular interval integral for the roots `0` and `t`. -/
theorem i2P2Ul_high_pair_zero_self {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let L := log t
    let M := -log (1-t)
    (∫ x in t..1, log x * log (x-t)) =
    ((-1 * 1/2 * (L ^ 2) * t) + (L * t) + (M * (1 + (-1 * t))) + (-1 * (π^2/6) * t) + ((Li₂ t) *
      t) + (-1 * 2 * t) + 2) := by
  have h0 := ht.1
  have h1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ h0).2 h1
  have hp : 0 < 1+t := by positivity
  have harg (y : ℝ) (hy : y ∈ Ioo t 1) :
      (y - t) / (0 - t) < 1 := by
    have hd : 0 > (0 - t) := by linarith
    rw [div_lt_one_of_neg hd]
    linarith [hy.1, hy.2]
  have hv := integral_i2P2Ul_log_pair (a := 0) (b := t) (by linarith) h1
    (by intro h; linarith [h.1, h.2]) (by intro h; linarith [h.1, h.2]) harg
  simp only [sub_zero] at hv
  rw [hv]
  unfold i2P2Ul_logPairPrim i2P2Ul_logAffine
  have eleft : (t - t) / (0 - t) = 0 := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  have eright : (1 - t) / (0 - t) = -(1-t)/t := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  rw [eleft, eright]
  rw [i2P2Ul_dilog_at_zero]
  rw [i2P2Ul_dilog_neg_one_sub_div ht]
  dsimp only
  simp only [sub_self, zero_mul, sub_zero, log_one]
  field_simp [h0.ne']
  ring

/-- Angular interval integral for the roots `0` and `t⁻¹`. -/
theorem i2P2Ul_high_pair_zero_inv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let L := log t
    let M := -log (1-t)
    let N := log (1+t)
    (∫ x in t..1, log x * log (x-t⁻¹)) =
    ((t⁻¹) * (((L ^ 2) * (t ^ 2)) + (L * ((M * (t ^ 2)) + (-1 * M) + (-1 * N * (t ^ 2)) + N +
      t)) + (M * ((-1 * (t ^ 2)) + t)) + (N * ((t ^ 2) + -1)) + (Li₂ t) + (2 * (Li₂ (-t))) + (-1
      * 2 * (t ^ 2)) + (2 * t))) := by
  have h0 := ht.1
  have h1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ h0).2 h1
  have hp : 0 < 1+t := by positivity
  have harg (y : ℝ) (hy : y ∈ Ioo t 1) :
      (y - t⁻¹) / (0 - t⁻¹) < 1 := by
    have hd : 0 > (0 - t⁻¹) := by linarith
    rw [div_lt_one_of_neg hd]
    linarith [hy.1, hy.2]
  have hv := integral_i2P2Ul_log_pair (a := 0) (b := t⁻¹) (by linarith) h1
    (by intro h; linarith [h.1, h.2]) (by intro h; linarith [h.1, h.2]) harg
  simp only [sub_zero] at hv
  rw [hv]
  unfold i2P2Ul_logPairPrim i2P2Ul_logAffine
  have eleft : (t - t⁻¹) / (0 - t⁻¹) = 1-t^2 := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  have eright : (1 - t⁻¹) / (0 - t⁻¹) = 1-t := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  rw [eleft, eright]
  rw [i2P2Ul_dilog_one_sub_sq ht]
  rw [i2P2Ul_dilog_one_sub ht]
  have eselfinv : log (t - t⁻¹) = log (1-t) + log (1+t) - log t := by
    rw [i2P2Ul_hi_log_neg_sub]
    exact i2P2Ul_hi_log_inv_sub_self ht
  have eoneinv : log (1 - t⁻¹) = log (1-t) - log t := by
    rw [i2P2Ul_hi_log_neg_sub]
    exact i2P2Ul_hi_log_inv_sub_one ht
  dsimp only
  simp only [log_inv, eselfinv, eoneinv, sub_zero, log_one]
  field_simp [h0.ne']
  ring

/-- Angular interval integral for the roots `0` and `1`. -/
theorem i2P2Ul_high_pair_zero_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let L := log t
    let M := -log (1-t)
    (∫ x in t..1, log x * log (x-1)) =
    ((L * ((M * t) + (-1 * M) + t)) + (M * (1 + (-1 * t))) + (-1 * (π^2/6)) + (Li₂ t) + (-1 * 2
      * t) + 2) := by
  have h0 := ht.1
  have h1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ h0).2 h1
  have hp : 0 < 1+t := by positivity
  have harg (y : ℝ) (hy : y ∈ Ioo t 1) :
      (y - 1) / (0 - 1) < 1 := by
    have hd : (0 : ℝ) - 1 < 0 := by norm_num
    rw [div_lt_one_of_neg hd]
    linarith [hy.1, hy.2]
  have hv := integral_i2P2Ul_log_pair (a := 0) (b := 1) (by linarith) h1
    (by intro h; linarith [h.1, h.2]) (by intro h; linarith [h.1, h.2]) harg
  simp only [sub_zero] at hv
  rw [hv]
  unfold i2P2Ul_logPairPrim i2P2Ul_logAffine
  have eleft : (t - 1) / ((0 : ℝ) - 1) = 1-t := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  have eright : (1 - 1) / ((0 : ℝ) - 1) = 0 := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  rw [eleft, eright]
  rw [i2P2Ul_dilog_one_sub ht]
  rw [i2P2Ul_dilog_at_zero]
  have eselfone : log (t - 1) = log (1-t) := by
    rw [i2P2Ul_hi_log_neg_sub]
  dsimp only
  simp only [eselfone, sub_self, zero_mul, sub_zero, log_one]
  field_simp [h0.ne']
  ring

/-- Angular interval integral for the roots `t` and `t⁻¹`. -/
theorem i2P2Ul_high_pair_self_inv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let L := log t
    let M := -log (1-t)
    let N := log (1+t)
    (∫ x in t..1, log (x-t) * log (x-t⁻¹)) =
    (1/2 * (t⁻¹) * ((L * ((-1 * 2 * M * (t ^ 2)) + (2 * M * t) + (-1 * 2 * (t ^ 2)) + (2 * t)))
      + ((M ^ 2) * ((-1 * 2 * (t ^ 2)) + (2 * t))) + (M * ((2 * N * (t ^ 2)) + (-1 * 2 * N) +
      (-1 * 4 * (t ^ 2)) + (4 * t))) + ((N ^ 2) * (1 + (-1 * (t ^ 2)))) + (N * ((2 * (t ^ 2)) +
      -2)) + ((Li₂ (-t)) * (2 + (-1 * 2 * (t ^ 2)))) + (-1 * 4 * (t ^ 2)) + (4 * t))) := by
  have h0 := ht.1
  have h1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ h0).2 h1
  have hp : 0 < 1+t := by positivity
  have harg (y : ℝ) (hy : y ∈ Ioo t 1) :
      (y - t⁻¹) / (t - t⁻¹) < 1 := by
    have hd : 0 > (t - t⁻¹) := by linarith
    rw [div_lt_one_of_neg hd]
    linarith [hy.1, hy.2]
  have hv := integral_i2P2Ul_log_pair (a := t) (b := t⁻¹) (by linarith) h1
    (by intro h; linarith [h.1, h.2]) (by intro h; linarith [h.1, h.2]) harg
  rw [hv]
  unfold i2P2Ul_logPairPrim i2P2Ul_logAffine
  have eleft : (t - t⁻¹) / (t - t⁻¹) = 1 := div_self (by linarith)
  have eright : (1 - t⁻¹) / (t - t⁻¹) = 1/(1+t) := by
    have hne : t - t⁻¹ ≠ 0 := by linarith
    apply (div_eq_div_iff hne hp.ne').2
    field_simp [h0.ne']
    ring
  rw [eleft, eright]
  rw [i2P2Ul_dilog_at_one]
  rw [i2P2Ul_dilog_inv_one_add ht]
  have eselfinv : log (t - t⁻¹) = log (1-t) + log (1+t) - log t := by
    rw [i2P2Ul_hi_log_neg_sub]
    exact i2P2Ul_hi_log_inv_sub_self ht
  have einvself : log (t⁻¹ - t) = log (1-t) + log (1+t) - log t := by
    exact i2P2Ul_hi_log_inv_sub_self ht
  have eoneinv : log (1 - t⁻¹) = log (1-t) - log t := by
    rw [i2P2Ul_hi_log_neg_sub]
    exact i2P2Ul_hi_log_inv_sub_one ht
  dsimp only
  simp only [eselfinv, einvself, eoneinv, sub_self, zero_mul, sub_zero]
  field_simp [h0.ne']
  ring

/-- Angular interval integral for the roots `t` and `1`. -/
theorem i2P2Ul_high_pair_self_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let M := -log (1-t)
    (∫ x in t..1, log (x-t) * log (x-1)) =
    (((M ^ 2) * (1 + (-1 * t))) + (M * (2 + (-1 * 2 * t))) + ((π^2/6) * t) + (-1 * (π^2/6)) +
      (-1 * 2 * t) + 2) := by
  have h0 := ht.1
  have h1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ h0).2 h1
  have hp : 0 < 1+t := by positivity
  have harg (y : ℝ) (hy : y ∈ Ioo t 1) :
      (y - 1) / (t - 1) < 1 := by
    have hd : 0 > (t - 1) := by linarith
    rw [div_lt_one_of_neg hd]
    linarith [hy.1, hy.2]
  have hv := integral_i2P2Ul_log_pair (a := t) (b := 1) (by linarith) h1
    (by intro h; linarith [h.1, h.2]) (by intro h; linarith [h.1, h.2]) harg
  rw [hv]
  unfold i2P2Ul_logPairPrim i2P2Ul_logAffine
  have eleft : (t - 1) / (t - 1) = 1 := by
    exact div_self (sub_neg.mpr h1).ne
  have eright : (1 - 1) / (t - 1) = 0 := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  rw [eleft, eright]
  rw [i2P2Ul_dilog_at_one]
  rw [i2P2Ul_dilog_at_zero]
  have eselfone : log (t - 1) = log (1-t) := by
    rw [i2P2Ul_hi_log_neg_sub]
  dsimp only
  simp only [eselfone, sub_self, zero_mul, sub_zero]
  field_simp [h0.ne']
  ring

/-- Angular interval integral for the roots `t⁻¹` and `1`. -/
theorem i2P2Ul_high_pair_inv_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let L := log t
    let M := -log (1-t)
    let N := log (1+t)
    (∫ x in t..1, log (x-t⁻¹) * log (x-1)) =
    ((t⁻¹) * ((L * ((-1 * M * (t ^ 2)) + (M * t) + (-1 * (t ^ 2)) + t)) + ((M ^ 2) * ((-1 * (t ^
      2)) + t)) + (M * ((N * (t ^ 2)) + (-1 * N) + (-1 * 2 * (t ^ 2)) + (2 * t))) + (N * ((t ^
      2) + -1)) + ((Li₂ (-t)) * (1 + (-1 * t))) + (-1 * 2 * (t ^ 2)) + (2 * t))) := by
  have h0 := ht.1
  have h1 := ht.2
  have hi : 1 < t⁻¹ := (one_lt_inv₀ h0).2 h1
  have hp : 0 < 1+t := by positivity
  have harg (y : ℝ) (hy : y ∈ Ioo t 1) :
      (y - 1) / (t⁻¹ - 1) < 1 := by
    have hd : 0 < (t⁻¹ - 1) := by linarith
    rw [div_lt_one hd]
    linarith [hy.1, hy.2]
  have hv := integral_i2P2Ul_log_pair (a := t⁻¹) (b := 1) (by linarith) h1
    (by intro h; linarith [h.1, h.2]) (by intro h; linarith [h.1, h.2]) harg
  rw [hv]
  unfold i2P2Ul_logPairPrim i2P2Ul_logAffine
  have eleft : (t - 1) / (t⁻¹ - 1) = -t := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  have eright : (1 - 1) / (t⁻¹ - 1) = 0 := by
    field_simp [h0.ne', (sub_pos.mpr h1).ne', (sub_neg.mpr h1).ne, hp.ne']
    ring
  rw [eleft, eright]
  rw [i2P2Ul_dilog_le_eq (by linarith) (by linarith : -t ≤ 1)]
  rw [i2P2Ul_dilog_at_zero]
  have eselfone : log (t - 1) = log (1-t) := by
    rw [i2P2Ul_hi_log_neg_sub]
  have eselfinv : log (t - t⁻¹) = log (1-t) + log (1+t) - log t := by
    rw [i2P2Ul_hi_log_neg_sub]
    exact i2P2Ul_hi_log_inv_sub_self ht
  have eoneinv : log (1 - t⁻¹) = log (1-t) - log t := by
    rw [i2P2Ul_hi_log_neg_sub]
    exact i2P2Ul_hi_log_inv_sub_one ht
  dsimp only
  simp only [eselfone, eselfinv, eoneinv, sub_self, zero_mul]
  field_simp [h0.ne']
  ring

end QED.ThreeLoopD
