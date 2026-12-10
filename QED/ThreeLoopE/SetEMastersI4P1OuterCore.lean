/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterDilog
public import QED.ThreeLoopE.SetEMastersI4P1ScaleValue

/-!
# Set (e), master I₄: the linear scale value for outer integration

Collecting the scale partial fractions leaves only logarithms and
dilogarithms of rational functions of the reciprocal coordinate.
The two coefficients `p` and `d = 1 - z(1-z)/p` coincide at the two
section boundaries.
-/

@[expose] public section

open MeasureTheory Set Real
open QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- The endpoint expression for a mixed scale logarithm multiplied by its pole coefficient. -/
noncomputable def i4ScaleMixedEndpoint (a b : ℝ) : ℝ :=
  if a = b then -log (1 - a) ^ 2 / 2 else
    -log (1 - b / a) * log (1 - a) +
      i4RealDilog (b / (b - a) * (1 - a)) - i4RealDilog (b / (b - a))

private theorem i4_scale_mixed_endpoint {a b : ℝ} (ha : a < 1) (hb : b < 1) (ha0 : a ≠ 0) :
    a * i4ScaleMixedValue a b = i4ScaleMixedEndpoint a b := by
  by_cases h : a = b
  · subst b
    have hh : 0 < a * a := mul_self_pos.mpr ha0
    simp only [i4ScaleMixedValue, i4ScaleMixedPrim, i4ScaleMixedEndpoint, ite_eq_right ha0,
      ite_eq_left hh, ite_true, div_self ha0, mul_one, mul_zero, sub_zero, sub_self, zero_div,
      log_one, zero_pow (by decide : (2 : ℕ) ≠ 0), dilogI_zero, zero_mul, zero_add, add_zero,
      neg_zero]
    field_simp
  · rw [i4ScaleMixedEndpoint, ite_eq_right h]
    exact i4_scale_mixed_uniform ha hb ha0 h

private theorem i4_scale_inv_mul (a : ℝ) : a * i4ScaleInvValue a = -log (1 - a) := by
  by_cases h : a = 0
  · subst a
    simp
  · rw [i4ScaleInvValue, ite_eq_right h, mul_div_cancel₀ _ h]

private theorem i4_scale_pair_endpoint {a b : ℝ} (h : a ≠ b) :
    i4ScalePairValue a b = (log (1 - b) - log (1 - a)) / (a - b) := by
  rw [i4ScalePairValue, ite_eq_right h, i4_scale_inv_mul, i4_scale_inv_mul]
  ring

private theorem i4_scale_log_mul {a : ℝ} (h : a ≠ 0) :
    a * i4ScaleLogValue a = -dilogI a := by
  rw [i4ScaleLogValue, ite_eq_right h, mul_div_cancel₀ _ h]

/-- The scale value with its mixed logarithms expressed uniformly at the endpoints. -/
noncomputable def i4P1ScaleEndpointCore (z p : ℝ) : ℝ :=
  let c := 1 - z
  let K := z * c
  let d := 1 - K / p
  let lo := max 0 (1 - c / p)
  let hi := min 1 (z / p)
  let L := log (1 - d) - log (1 - p)
  let E := i4ScaleMixedEndpoint
  let U := E p z + E p c - E p d
  let V := E d z + E d c - E d d
  let A := -2 * (dilogI p - dilogI d) + (2 * log (K / p) + 4) * L +
    E p p - E d p - 3 * (U - V)
  let B := -dilogI z - dilogI c + dilogI d + U + log p / (1 - p) +
    z * (log (1 - z) - log (1 - p)) / (p - z) +
    c * (log (1 - c) - log (1 - p)) / (p - c) - d * L / (p - d)
  K⁻¹ * ((hi - lo) * A / (p - d) + (3 * (hi - lo) * p / K) * B -
    i4P2SectionLog lo hi * L / (p - d))

theorem i4P1_scale_endpoint_core_eq {z p : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hzp : p ≠ z) (hcp : p ≠ 1 - z) (hK : p ≠ z * (1 - z)) :
    i4P1ScaleValue z p = i4P1ScaleEndpointCore z p := by
  let c := 1 - z
  let K := z * c
  let d := 1 - K / p
  have hc : 0 < c := sub_pos.mpr hz.2
  have hc1 : c < 1 := sub_lt_self 1 hz.1
  have hK0 : 0 < K := mul_pos hz.1 hc
  have hd : d < 1 := sub_lt_self 1 (div_pos hK0 hp.1)
  have hd0 : d ≠ 0 := by
    intro h
    apply hK
    have e : K / p = 1 := by unfold d at h; linarith
    have e' := (div_eq_iff hp.1.ne').1 e
    simpa only [one_mul] using e'.symm
  have hp0 := hp.1.ne'
  have hpd : p ≠ d := by
    intro he
    have e : p * p = p - K := by
      calc
        p * p = d * p := congrArg (· * p) he
        _ = p - K := by unfold d; rw [sub_mul, one_mul, div_mul_cancel₀ _ hp0]
    have h : (p - z) * (p - c) = 0 := by
      dsimp only [K, c] at e ⊢
      linear_combination e
    exact (mul_eq_zero.mp h).elim ((sub_ne_zero.mpr hzp) ·) ((sub_ne_zero.mpr hcp) ·)
  have hlog : log (1 - z) + log (1 - c) - log (1 - d) = log p := by
    have e₁ : 1 - c = z := sub_sub_cancel 1 z
    have e₂ : 1 - d = K / p := sub_sub_cancel 1 (K / p)
    rw [e₁, e₂, log_div hK0.ne' hp0]
    unfold K
    rw [log_mul hz.1.ne' hc.ne']
    unfold c
    ring
  have hv : (i4ScalePoleValue p z + i4ScalePoleValue p c - i4ScalePoleValue p d) =
      -dilogI z - dilogI c + dilogI d +
        (i4ScaleMixedEndpoint p z + i4ScaleMixedEndpoint p c - i4ScaleMixedEndpoint p d) +
        log p / (1 - p) + z * (log (1 - z) - log (1 - p)) / (p - z) +
        c * (log (1 - c) - log (1 - p)) / (p - c) - d * (log (1 - d) - log (1 - p)) / (p - d) := by
    unfold i4ScalePoleValue
    rw [i4_scale_mixed_endpoint hp.2 hz.2 hp0, i4_scale_mixed_endpoint hp.2 hc1 hp0,
      i4_scale_mixed_endpoint hp.2 hd hp0, i4_scale_pair_endpoint hzp,
      i4_scale_pair_endpoint hcp, i4_scale_pair_endpoint hpd, ← hlog]
    ring
  unfold i4P1ScaleValue i4P1ScaleEndpointCore
  dsimp only
  change _ = K⁻¹ * _
  rw [hv, i4ScalePairLogValue, i4_scale_log_mul hp0, i4_scale_log_mul hd0]
  simp only [i4ScalePairMixedValue]
  rw [i4_scale_mixed_endpoint hp.2 hp.2 hp0, i4_scale_mixed_endpoint hd hp.2 hd0,
    i4_scale_mixed_endpoint hp.2 hz.2 hp0, i4_scale_mixed_endpoint hd hz.2 hd0,
    i4_scale_mixed_endpoint hp.2 hc1 hp0, i4_scale_mixed_endpoint hd hc1 hd0,
    i4_scale_mixed_endpoint hp.2 hd hp0, i4_scale_mixed_endpoint hd hd hd0,
    i4_scale_pair_endpoint hpd]
  ring

end QED.ThreeLoopE

end
