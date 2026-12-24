/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdAlphabet
public import QED.ThreeLoopE.SetEI1J3Dilog

/-!
# Photon moments with a common dilogarithm argument

The endpoint contribution of a pole at `x = -R` to the integral of an affine logarithm
`log (p x + s)` is rewritten with the dilogarithm at `1 - R p/s`. At a negative root this is
Landen's identity. At the centred root, where `R` can have either sign, it is the reflection
identity; the terms left over there have zero signed sum over the determinant ratio.
-/

public section

open Real
open QED.TwoLoop.UnitXClose (dilogI)

namespace QED.ThreeLoopE

/-- The simple-pole moment `Re Li₂(1 - R/(s/p)) - log |R| log s`. -/
@[expose] noncomputable def i1J3SimpleMoment (p s R : ℝ) : ℝ :=
  dilogI (1 - R / (s / p)) - log R * log s

/-- The double-pole moment `log s / R + log |R/(s/p)| / (R - s/p)`. -/
@[expose] noncomputable def i1J3DoubleMoment (p s R : ℝ) : ℝ :=
  log s / R + log (R / (s / p)) / (R - s / p)

/-- The part of a simple-pole moment that does not depend on the pole. -/
@[expose] noncomputable def i1J3Baseline (p s : ℝ) : ℝ :=
  if p = 0 then dilogI 1 else -(log (s / p) ^ 2) / 2

private theorem i1J3_inv_sub {p s q R : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (h : s + p * -R = q) :
    1 / (R - s / p) = -(p / q) := by
  have hs : s = q + p * R := by linarith
  have he : R - s / p = -(q / p) := by rw [hs]; field_simp; ring
  rw [he]
  field_simp

/-- The moment of a pole at `-R < 0`, up to a baseline that depends on the logarithm only. -/
theorem i1LastPoleMoment_eq_i1J3 {p s R : ℝ} (hp : 0 ≤ p) (hs : 0 < s) (hR : 0 < R) (a b : ℝ)
    (hb : b ≠ 0 → s - p * R ≠ 0) :
    i1LastPoleMoment p s (-R) a b =
      a * (i1J3SimpleMoment p s R - i1J3Baseline p s) + b * i1J3DoubleMoment p s R := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [i1LastPoleMoment, i1J3SimpleMoment, i1J3DoubleMoment, i1J3Baseline]
    ring
  have hp0 := hp.ne'
  have hr : 0 < s / p := div_pos hs hp
  have hL := i1J3_dilogI_landen (div_pos hR hr)
  have he : -((s + p * -R) / (p * R)) = 1 - 1 / (R / (s / p)) := by field_simp; ring
  have hls : log (s / p) = log s - log p := log_div hs.ne' hp0
  have hlR : log (R / (s / p)) = log R - (log s - log p) := by rw [log_div hR.ne' hr.ne', hls]
  rw [hlR] at hL
  have hdbl : b * -(p / (s + p * -R) * log p) - b * i1ThirdDoublePrim p (s + p * -R) R =
      b * i1J3DoubleMoment p s R := by
    by_cases h0 : b = 0
    · simp [h0]
    have hq : s + p * -R ≠ 0 := by simpa [sub_eq_add_neg] using hb h0
    rw [i1ThirdDoublePrim, ite_eq_right hq, i1J3DoubleMoment, hlR,
      show p * R + (s + p * -R) = s by ring]
    rw [div_eq_mul_one_div _ (R - s / p), i1J3_inv_sub hp0 hq rfl]
    ring
  rw [i1LastPoleMoment, ite_eq_right hp0, neg_neg, mul_neg, ← hdbl]
  rw [i1ThirdReciprocalPrim, he, i1J3SimpleMoment, i1J3Baseline, ite_eq_right hp0, hls]
  linear_combination (-a) * hL

/-- The centred moment at `-R`, for either sign of `R ≠ 0`. The last two groups of terms vanish in
the signed sum over the determinant ratio. -/
theorem i1LastCenteredMoment_eq_i1J3 {p s R : ℝ} (hp : 0 < p) (hs : 0 < s) (hR : R ≠ 0)
    (hq : 0 < s + p * -R) (a b : ℝ) :
    i1LastCenteredMoment p s (-R) a b =
      a * (i1J3SimpleMoment p s R - i1J3Baseline p s) + b * i1J3DoubleMoment p s R +
        (a * log R - b / R) * log (s + p * -R) + b * log R * (p / (s + p * -R)) := by
  obtain ⟨q, he⟩ : ∃ q, s + p * -R = q := ⟨_, rfl⟩
  have hc := fun h => i1J3_inv_sub (q := q) hp.ne' h he
  have hsq : s = q + p * R := by linarith
  rw [i1LastCenteredMoment, he]
  rw [he] at hq
  replace hc := hc hq.ne'
  have hp0 := hp.ne'
  have hr : 0 < s / p := div_pos hs hp
  have hx0 : R / (s / p) ≠ 0 := div_ne_zero hR hr.ne'
  have h1 : 1 - R / (s / p) = q / s := by field_simp; linarith
  have hx1 : R / (s / p) < 1 := by
    have := div_pos hq hs
    linarith
  have hF := i1J3_dilogI_reflection hx0 hx1
  have hls : log (s / p) = log s - log p := log_div hs.ne' hp0
  have hlR : log (R / (s / p)) = log R - (log s - log p) := by rw [log_div hR hr.ne', hls]
  have hl1 : log (1 - R / (s / p)) = log q - log s := by
    rw [h1, log_div hq.ne' hs.ne']
  rw [hl1, hlR] at hF
  have hk : log (p / q) = log p - log q := log_div hp0 hq.ne'
  have hkR : 1 + p / q * R = s / q := by rw [hsq]; field_simp
  have hlk : log (1 + p / q * R) = log s - log q := by
    rw [hkR, log_div hs.ne' hq.ne']
  have hk0 : p / q ≠ 0 := div_ne_zero hp0 hq.ne'
  have hz : 1 - 1 / (s / q) = R / (s / p) := by field_simp; linarith
  have hL := i1J3_dilogI_landen (div_pos hs hq)
  rw [hz, log_div hs.ne' hq.ne', ← hkR, show 1 - (1 + p / q * R) =
    -(p / q * R) by ring] at hL
  have hS : i1LogSlope (p / q * R) =
      (log s - log q) / (p / q * R) := by
    rw [i1LogSlope, dslope_of_ne _ (mul_ne_zero hk0 hR)]
    simp only [slope_def_field, sub_zero, add_zero, log_one, hlk]
  have hS' : p / q * i1LogSlope (p / q * R) =
      (log s - log q) / R := by
    rw [hS]
    field_simp
  simp only [neg_neg, i1ThirdCenteredOne, i1ThirdCenteredTwo, hlk, hk,
    i1J3SimpleMoment, i1J3DoubleMoment, i1J3Baseline, ite_eq_right hp0, hls, hlR]
  rw [div_eq_mul_one_div _ (R - s / p), hc]
  linear_combination a * hL - a * hF + b * hS'

end QED.ThreeLoopE
