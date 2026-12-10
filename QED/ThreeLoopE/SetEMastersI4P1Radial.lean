/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2Radial
public import QED.ThreeLoopE.SetEMastersI4P1Section
import QED.ThreeLoopE.SetEMastersI4P1Ray
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Set (e), master I₄: the linear coefficient in radial coordinates

The change to `N` followed by the reciprocal substitution of
`QED/ThreeLoopE/SetEMastersI4P2Radial.lean` applies to the linear moment
of the same bounded section.
-/

@[expose] public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

/-- The linear section kernel in the affine coordinate. -/
noncomputable def i4P1NClosed : ℝ → ℝ → ℝ → ℝ := i4NSection i4P1SectionValue

/-- The linear section kernel on the radial cube. -/
noncomputable def i4P1RadialClosed : ℝ → ℝ → ℝ → ℝ := i4RadialSection i4P1SectionValue

/-- The Jacobian-weighted affine kernel at the original chart point. -/
theorem i4P1TauSection_eq_n_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) (τ : ℝ) :
    i4P1TauSection a c τ = (1 - a) * i4P1NClosed a c (c + (1 - a) * τ) := by
  let k := 1 - a
  let N := c + k * τ
  let b := 1 - a - c
  have hk : 0 < k := by dsimp [k]; linarith
  have es : N * (a + c) - a * c = k * (a + c) * τ + c ^ 2 := by dsimp [N]; ring
  have eA : N + b = k * (1 + τ) := by dsimp [N, b, k]; ring
  have eB : N - a * c = k * (c + τ) := by dsimp [N, k]; ring
  have elo : 1 - N / c = -(k * τ / c) := by
    dsimp [N]
    field_simp
    ring
  have eL : (if 0 ≤ τ then 0 else -(k * τ / c)) = max 0 (1 - N / c) := by
    rw [elo]
    by_cases h : 0 ≤ τ
    · rw [ite_eq_left h, max_eq_left]
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg hk.le h) hc.le)
    · rw [ite_eq_right h, max_eq_right]
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_ge h)) hc.le)
  have eH : (if 0 < a - c - k * τ then N / a else 1) = min 1 (N / a) := by
    by_cases h : 0 < a - c - k * τ
    · rw [ite_eq_left h, min_eq_right ((div_le_one ha).mpr (by dsimp [N]; linarith))]
    · rw [ite_eq_right h, min_eq_left ((one_le_div ha).mpr (by dsimp [N]; linarith))]
  unfold i4P1TauSection i4P1NClosed i4NSection
  change (if 0 < k * (a + c) * τ + c ^ 2 then
    ((1 + τ) * (c + τ) * k * N)⁻¹ *
      i4P1SectionValue (log (k * N * (c + τ))) ((c + τ) / (1 + τ))
        (if 0 ≤ τ then 0 else -(k * τ / c))
        (if 0 < a - c - k * τ then N / a else 1) else 0) =
    k * (if a * c < N * (a + c) then
      ((N + b) * (N - a * c) * N)⁻¹ *
        i4P1SectionValue (log (N * (N - a * c))) ((N - a * c) / (N + b))
          (max 0 (1 - N / c)) (min 1 (N / a)) else 0)
  simp only [← es, sub_pos] at eH ⊢
  by_cases hn : a * c < N * (a + c)
  · obtain ⟨hN, hB, hA⟩ := i4P2N_pos ha hc hac hn
    have hτ : 0 < 1 + τ := pos_of_mul_pos_right (eA ▸ hA) hk.le
    have hcτ : 0 < c + τ := pos_of_mul_pos_right (eB ▸ hB) hk.le
    have eR : (N - a * c) / (N + b) = (c + τ) / (1 + τ) := by
      rw [eA, eB, mul_div_mul_left _ _ hk.ne']
    have eLog : N * (N - a * c) = k * N * (c + τ) := by rw [eB]; ring
    rw [ite_eq_left hn, ite_eq_left hn, eL, eH, eR, eLog, eA, eB, ← mul_assoc]
    congr 1
    field_simp
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

/-- Integrating the closed kernel in the new affine coordinate. -/
theorem i4P1_integral_n_closed {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) :
    (∫ τ, i4P1TauSection a c τ) = ∫ N, i4P1NClosed a c N := by
  have hk : 0 < 1 - a := by linarith
  simp_rw [i4P1TauSection_eq_n_mul ha hc hac]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun x => i4P1NClosed a c (c + x)),
    abs_of_pos (inv_pos.mpr hk), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  exact integral_add_left_eq_self (i4P1NClosed a c) c

/-- The first derivative in unit-cube coordinates. -/
theorem i4P1_RadialClosed :
    iteratedDeriv 1 i4PInt 0 =
      ((∫ z in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1,
        ∫ p in Ioo (0 : ℝ) 1, i4P1RadialClosed z s p : ℝ) : ℂ) := by
  obtain ⟨_, hI, hE⟩ := i4P1_TauSection
  have he : (fun q : ℝ × ℝ => ∫ τ, i4P1TauSection q.1 (1 - q.1 - q.2) τ) =ᵐ[
      volume.restrict i4STri] fun q => ∫ N, i4P1NClosed q.1 (1 - q.1 - q.2) N := by
    filter_upwards [ae_restrict_mem measurableSet_i4STri] with q hq
    obtain ⟨ha, hb, hab⟩ := hq
    exact i4P1_integral_n_closed ha (by linarith) (by linarith)
  obtain ⟨_, _, h⟩ := i4R_integral_iter (hI.congr_fun_ae he)
  rw [hE, integral_congr_ae he, h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  dsimp only
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have e : 1 - s * (1 - z) - (1 - s) = s * z := by ring
  dsimp only
  rw [e]
  exact i4_integral_radial_fiber i4P1SectionValue hz hs

end QED.ThreeLoopE

end
