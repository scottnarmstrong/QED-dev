/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7D1Fubini
import QED.ThreeLoopE.SetEMastersI6DerivativeCompact

/-!
# A linear chart for the fiber of the derivative of the dotted I7

At fixed `b` put `s = 1 / p` and `u = (b + s) v / (1 - v)`. All polynomials of the density
become linear in `v` and linear in `p`, and the rational factor is `1 / (1 - v)`.
-/

public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The density of the fiber at `b` in the coordinates `p`, `v`. -/
@[expose] noncomputable def i7d1Density (b p v : ℝ) : ℝ :=
  let M := v + (1 - (1 - b) * v) * p
  let N := (1 + b * p) * (1 + (1 - b) * (1 - (1 - b) * v) * p)
  let q := (1 - v) / N
  let L := log (N / ((1 + b * (1 - b) * p) * M))
  let H := 3 * log (1 + b * p) + log (1 - v) - log v - log p - 2 * log b - 4 * log M
  ((H * L + Li₂ q - log q * L - 2 * L ^ 2) * log (1 + 1 / (b * p * v)) +
    2 * L * (i7BubbleJ ((1 + b * p * v) / (1 + b * p)) - i7BubbleJ v)) / (1 - v)

private theorem i7d1_density_eq {b p v : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hp : 0 < p)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    let s := p⁻¹
    let u := (b + s) * (v / (1 - v))
    (p ^ 2)⁻¹ * ((b + s) * (((1 - v) ^ 2)⁻¹ * i7BubbleFirstMoment b s u)) =
      i7d1Density b p v := by
  dsimp only
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hv0, hv1⟩ := hv
  have hc : 0 < 1 - b := sub_pos.mpr hb1
  have hw : 0 < 1 - v := sub_pos.mpr hv1
  have hx : 0 < 1 - (1 - b) * v := by nlinarith [mul_pos hb0 hv0]
  have hB : 0 < 1 + b * p := by positivity
  have hM : 0 < v + (1 - (1 - b) * v) * p := by positivity
  have hC : 0 < 1 + b * (1 - b) * p := by positivity
  have hN : 0 < 1 + (1 - b) * (1 - (1 - b) * v) * p := by positivity
  have hBv : 0 < 1 + b * p * v := by positivity
  have hu : (b + p⁻¹) * (v / (1 - v)) = (1 + b * p) * v / (p * (1 - v)) := by
    field_simp
    ring
  have hu1 : 1 + (1 + b * p) * v / (p * (1 - v)) =
      (v + (1 - (1 - b) * v) * p) / (p * (1 - v)) := by
    field_simp
    ring
  have hD : b + p⁻¹ + (1 + b * p) * v / (p * (1 - v)) = (1 + b * p) / (p * (1 - v)) := by
    field_simp
    ring
  have hq : p⁻¹ ^ 2 / ((p⁻¹ + b * (1 - b)) * ((v + (1 - (1 - b) * v) * p) / (p * (1 - v))) +
      p⁻¹ ^ 2) = (1 - v) / ((1 + b * p) * (1 + (1 - b) * (1 - (1 - b) * v) * p)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  have hq1 : 1 - (1 - v) / ((1 + b * p) * (1 + (1 - b) * (1 - (1 - b) * v) * p)) =
      ((1 + b * p) * (1 + (1 - b) * (1 - (1 - b) * v) * p) /
        ((1 + b * (1 - b) * p) * (v + (1 - (1 - b) * v) * p)))⁻¹ := by
    rw [inv_div, eq_div_iff (by positivity), sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    ring
  have hI : log (1 + p⁻¹ / b) + log (1 + p⁻¹ / ((1 + b * p) * v / (p * (1 - v)))) =
      log (1 + 1 / (b * p * v)) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hz : (p⁻¹ + (1 + b * p) * v / (p * (1 - v))) / ((1 + b * p) / (p * (1 - v))) =
      (1 + b * p * v) / (1 + b * p) := by
    field_simp
    ring
  have hz' : (1 + b * p) * v / (p * (1 - v)) / ((1 + b * p) / (p * (1 - v))) = v := by
    field_simp
  have hlu : log ((1 + b * p) * v / (p * (1 - v))) =
      log (1 + b * p) + log v - (log p + log (1 - v)) := by
    rw [log_div (by positivity) (by positivity), log_mul hB.ne' hv0.ne',
      log_mul hp.ne' hw.ne']
  have hlM : log ((v + (1 - (1 - b) * v) * p) / (p * (1 - v))) =
      log (v + (1 - (1 - b) * v) * p) - (log p + log (1 - v)) := by
    rw [log_div hM.ne' (by positivity), log_mul hp.ne' hw.ne']
  have hlD : log ((1 + b * p) / (p * (1 - v))) = log (1 + b * p) - (log p + log (1 - v)) := by
    rw [log_div hB.ne' (by positivity), log_mul hp.ne' hw.ne']
  unfold i7BubbleFirstMoment i7d1Density
  dsimp only
  rw [hu, hu1, hD, hq, hI, hz, hz', hlu, hlM, hlD, hq1, log_inv, log_inv]
  generalize log (1 + 1 / (b * p * v)) = Λ
  generalize log ((1 + b * p) * (1 + (1 - b) * (1 - (1 - b) * v) * p) /
        ((1 + b * (1 - b) * p) * (v + (1 - (1 - b) * v) * p))) = L
  generalize i7BubbleJ ((1 + b * p * v) / (1 + b * p)) = J₁
  generalize i7BubbleJ v = J₂
  generalize Li₂ ((1 - v) / ((1 + b * p) * (1 + (1 - b) * (1 - (1 - b) * v) * p))) = K
  generalize log ((1 - v) / ((1 + b * p) * (1 + (1 - b) * (1 - (1 - b) * v) * p))) = Q
  field_simp
  ring

private theorem i7d1_integral_scaled_odds {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) :
    (∫ u in Ioi (0 : ℝ), f u) =
      ∫ v in Ioo (0 : ℝ) 1, k * (((1 - v) ^ 2)⁻¹ * f (k * (v / (1 - v)))) := by
  have h := integral_comp_mul_left_Ioi f 0 hk
  rw [mul_zero, smul_eq_mul] at h
  rw [integral_const_mul]
  have hs := i6_integral_scaleOfUnit fun u => f (k * u)
  unfold i6ScaleOfUnit at hs
  rw [← hs, h, mul_inv_cancel_left₀ hk.ne']

private theorem i7d1_integral_inv (f : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), f s) = ∫ p in Ioi (0 : ℝ), (p ^ 2)⁻¹ * f p⁻¹ := by
  rw [← integral_comp_rpow_Ioi f (by norm_num : (-1 : ℝ) ≠ 0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  have hp0 : 0 < p := hp
  have he : p ^ ((-1 : ℝ) - 1) = (p ^ 2)⁻¹ := by
    rw [show ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hp0.le, rpow_natCast]
  simp only [he, rpow_neg_one, abs_neg, abs_one, one_mul, smul_eq_mul]

/-- The fiber in the linear chart. -/
theorem i7d1_fiber_eq_compact {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    i7d1FiberIntegral b =
      ∫ p in Ioi (0 : ℝ), ∫ v in Ioo (0 : ℝ) 1, i7d1Density b p v := by
  unfold i7d1FiberIntegral
  rw [i7d1_integral_inv]
  refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
  have hp0 : 0 < p := hp
  have hk : 0 < b + p⁻¹ := add_pos hb.1 (inv_pos.mpr hp0)
  change (p ^ 2)⁻¹ * (∫ u in Ioi (0 : ℝ), i7BubbleFirstMoment b p⁻¹ u) = _
  rw [i7d1_integral_scaled_odds hk, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv => i7d1_density_eq hb hp0 hv

end QED.ThreeLoopE
