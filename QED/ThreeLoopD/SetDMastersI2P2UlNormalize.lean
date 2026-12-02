/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlPhoton
import QED.ThreeLoopD.SetDMastersI2P1FRect
import QED.ThreeLoopD.SetDMastersI2P1FSub
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Electron-line substitution in the mixed moment

After `q = s + C`, the electron line is transformed by `z = q / (q + y)`.
This leaves a factor `1 / q` and places the electron variable on the unit
interval, independently of the angular variable.
-/

public section

open Set Real MeasureTheory Function
open scoped ENNReal

namespace QED.ThreeLoopD

private theorem i2P2Ul_inv_shift (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t)^2) * f t =
      ∫⁻ z in Ioo (0 : ℝ) 1, f ((1 - z) / z) := by
  let ψ (z : ℝ) := z⁻¹ - 1
  have he (z : ℝ) (hz : z ≠ 0) : ψ z = (1 - z) / z := by
    unfold ψ
    field_simp
  have hi : ψ '' Ioo 0 1 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      change 0 < ψ z
      rw [he z hz.1.ne']
      exact div_pos (sub_pos.mpr hz.2) hz.1
    · intro (ht : 0 < t)
      have ht' : 0 < 1 + t := by positivity
      refine ⟨(1 + t)⁻¹, ⟨inv_pos.mpr ht', (inv_lt_one₀ ht').2 (by linarith)⟩, ?_⟩
      simp only [ψ, inv_inv, add_sub_cancel_left]
  have hd (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt ψ (-(1 / z^2)) (Ioo 0 1) z := by
    have h := ((hasDerivAt_id' z).inv hz.1.ne').sub_const 1
    exact (h.congr_deriv (by simp only [one_div, neg_div])).hasDerivWithinAt
  have hinj : Injective ψ := fun a b h =>
    inv_injective (sub_left_inj.mp h)
  conv_lhs => rw [← hi]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  rw [abs_neg, abs_of_pos (by have := hz.1; positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by have := hz.1; positivity)]
  have he' : 1 + ψ z = z⁻¹ := by unfold ψ; ring
  rw [he', show 1 / z^2 * (1 / z⁻¹ ^ 2) = 1 by field_simp [hz.1.ne'],
    ENNReal.ofReal_one, one_mul, he z hz.1.ne']

/-- The transformation `z = q / (q + y)` of the weighted positive electron line. -/
theorem i2P2Ul_yz {q : ℝ} (hq : 0 < q) (G : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioi 0, ENNReal.ofReal (1 / (q + y)^2) * G (q + y) (1 + y^2 / (q + y)) =
      ENNReal.ofReal (1 / q) * ∫⁻ z in Ioo (0 : ℝ) 1,
        G (q / z) (1 + q * (1 - z)^2 / z) := by
  let H (t : ℝ) := G (q * (1 + t)) (1 + q * t^2 / (1 + t))
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 / q) *
        (ENNReal.ofReal (1 / (1 + t)^2) * H t) := by
      rw [i2P1FSub_scale (one_div_pos.mpr hq)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      have ht1 : 0 < 1 + t := by positivity
      rw [one_div_one_div, show t / (1 / q) = t * q by field_simp]
      have hsum : q + t * q = q * (1 + t) := by ring
      rw [hsum]
      unfold H
      rw [show (t * q)^2 / (q * (1 + t)) = q * t^2 / (1 + t) by
        field_simp [hq.ne', ht1.ne']]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hq.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp [hq.ne', ht1.ne']
    _ = ENNReal.ofReal (1 / q) * ∫⁻ z in Ioo (0 : ℝ) 1, H ((1 - z) / z) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, i2P2Ul_inv_shift]
    _ = _ := by
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hsum : 1 + (1 - z) / z = 1 / z := by field_simp [hz.1.ne']; ring
      unfold H
      rw [hsum]
      congr 1
      · ring
      · field_simp [hz.1.ne']

/-- The mixed angular slice after rationalizing the electron-line integral. -/
@[expose] noncomputable def i2P2Ul_qSlice (φ : ℝ → ℝ → ℝ) (A B C q : ℝ) : ℝ≥0∞ :=
  let s := q - C
  ENNReal.ofReal (1 / s) * (ENNReal.ofReal (1 / q) *
    ∫⁻ θ in Ioo (max 0 (1 - s / B)) (min 1 (s / A)), ∫⁻ z in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (φ (q / z * (s / (θ * (1 - θ)))) (1 + q * (1 - z)^2 / z)))

/-- Integration in the angular and electron-line variables at fixed shifted photon variable. -/
theorem i2P2Ul_qz {φ : ℝ → ℝ → ℝ} (hφ : Measurable (uncurry φ))
    {A B C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ y in Ioi 0, ∫⁻ s in Ioi 0, i2P2Ul_slice φ A B C y s =
      ∫⁻ q in Ioi C, i2P2Ul_qSlice φ A B C q := by
  have hm : Measurable (uncurry fun y s => i2P2Ul_slice φ A B C y s) :=
    i2P2Ul_measurable_slice hφ measurable_const measurable_const measurable_const
      measurable_fst measurable_snd
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have heq := i2P1FRect_shift C (fun q => ∫⁻ y in Ioi 0, i2P2Ul_slice φ A B C y (q - C))
  simp only [add_sub_cancel_right] at heq
  rw [heq]
  refine setLIntegral_congr_fun measurableSet_Ioi fun q hq => ?_
  have hq0 : 0 < q := hC.trans_lt hq
  let s := q - C
  have he : s + C = q := by unfold s; ring
  change (∫⁻ y in Ioi 0, i2P2Ul_slice φ A B C y s) = i2P2Ul_qSlice φ A B C q
  simp only [i2P2Ul_slice, he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold i2P2Ul_qSlice
  congr 1
  let G (θ Q : ℝ) (Z : ℝ) := ENNReal.ofReal (φ (Q * (s / (θ * (1 - θ)))) Z)
  have hF : Measurable (uncurry fun y θ : ℝ =>
      ENNReal.ofReal (φ ((q + y) * (s / (θ * (1 - θ)))) (1 + y^2 / (q + y)) /
        (q + y)^2)) :=
    ENNReal.measurable_ofReal.comp ((hφ.comp (Measurable.prodMk (by fun_prop)
      (by fun_prop))).div (by fun_prop))
  rw [lintegral_lintegral_swap hF.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  conv_lhs =>
    congr
    · skip
    · ext y
      rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by positivity)]
  simpa only [one_div, G, s] using i2P2Ul_yz hq0 (G θ)

end QED.ThreeLoopD
