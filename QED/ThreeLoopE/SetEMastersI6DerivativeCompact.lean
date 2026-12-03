/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeLetters
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import QED.DimReg.BetaPrime

/-!
# Compact coordinates for the final two fibers

The scale is compactified by the beta-prime substitution. The outer
share uses its odds. The two scale differential identities account for
the constant and linear parts of the moment numerator.
-/

public section

open MeasureTheory Set Real QED.DimReg

namespace QED.ThreeLoopE

open I6MovingLetter (one negShare negInvShare)

/-- The share expressed in terms of its odds. -/
@[expose] noncomputable def i6ShareOfOdds (s : ℝ) : ℝ := s / (1 + s)

/-- The positive scale expressed in the unit interval. -/
@[expose] noncomputable def i6ScaleOfUnit (t : ℝ) : ℝ := t / (1 - t)

theorem i6_shareOfOdds_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    i6ShareOfOdds s ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hp : 0 < 1 + s := by linarith [hs.1]
  exact ⟨div_pos hs.1 hp, (div_lt_iff₀ hp).2 (by linarith [hs.2])⟩

theorem i6_scaleOfUnit_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < i6ScaleOfUnit t := div_pos ht.1 (sub_pos.mpr ht.2)

theorem i6_odds_mem_inv {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) :
    w / (1 - w) ∈ Ioo (0 : ℝ) 1 ∧ i6ShareOfOdds (w / (1 - w)) = w := by
  have hp : 0 < 1 - w := by linarith [hw.2]
  refine ⟨⟨div_pos hw.1 hp, (div_lt_one hp).2 (by linarith [hw.2])⟩, ?_⟩
  have h : 0 < 1 + w / (1 - w) := add_pos one_pos (div_pos hw.1 hp)
  unfold i6ShareOfOdds
  field_simp
  ring

private theorem i6_shareOfOdds_image :
    i6ShareOfOdds '' Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) := by
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact i6_shareOfOdds_mem hs
  · intro hw
    exact ⟨_, (i6_odds_mem_inv hw).1, (i6_odds_mem_inv hw).2⟩

theorem i6_shareOfOdds_hasDerivAt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i6ShareOfOdds ((1 + s) ^ 2)⁻¹ s := by
  have hp : 0 < 1 + s := by linarith [hs.1]
  refine (((hasDerivAt_id' s).div
    ((hasDerivAt_id' s).const_add 1) hp.ne').congr_deriv ?_)
  rw [show 1 * (1 + s) - s * 1 = 1 by ring]
  exact one_div _

theorem i6_scaleOfUnit_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i6ScaleOfUnit ((1 - t) ^ 2)⁻¹ t := by
  have hp := sub_pos.mpr ht.2
  refine (((hasDerivAt_id' t).div
    ((hasDerivAt_id' t).const_sub 1) hp.ne').congr_deriv ?_)
  rw [show 1 * (1 - t) - t * (-1) = 1 by ring]
  exact one_div _

private theorem i6_shareOfOdds_injOn : InjOn i6ShareOfOdds (Ioo (0 : ℝ) 1) := by
  intro s hs t ht he
  have h1 : 0 < 1 + s := by linarith [hs.1]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  have hh := (div_eq_div_iff h1.ne' h2.ne').mp he
  linarith only [show s + s * t = t + s * t by linear_combination hh]

theorem i6_integral_shareOfOdds (f : ℝ → ℝ) :
    (∫ w in Ioo (0 : ℝ) (1 / 2), f w) =
      ∫ s in Ioo (0 : ℝ) 1, ((1 + s) ^ 2)⁻¹ * f (i6ShareOfOdds s) := by
  rw [← i6_shareOfOdds_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ hs => (i6_shareOfOdds_hasDerivAt hs).hasDerivWithinAt) i6_shareOfOdds_injOn]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h := hs.1
  rw [abs_of_pos (by positivity : 0 < ((1 + s) ^ 2)⁻¹), smul_eq_mul]

theorem i6_integrable_shareOfOdds (f : ℝ → ℝ) :
    IntegrableOn f (Ioo (0 : ℝ) (1 / 2)) ↔
      IntegrableOn (fun s => ((1 + s) ^ 2)⁻¹ * f (i6ShareOfOdds s)) (Ioo 0 1) := by
  rw [← i6_shareOfOdds_image, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (fun _ hs => (i6_shareOfOdds_hasDerivAt hs).hasDerivWithinAt)
    i6_shareOfOdds_injOn]
  apply integrableOn_congr_fun _ measurableSet_Ioo
  intro s hs
  change |((1 + s) ^ 2)⁻¹| • f (i6ShareOfOdds s) = _
  have h := hs.1
  rw [abs_of_pos (by positivity : 0 < ((1 + s) ^ 2)⁻¹), smul_eq_mul]

private theorem i6_scaleOfUnit_is_betaPrime :
    i6ScaleOfUnit = betaPrimeSubst 1 := by
  funext t
  simp [i6ScaleOfUnit, betaPrimeSubst]

theorem i6_integral_scaleOfUnit (f : ℝ → ℝ) :
    (∫ h in Ioi (0 : ℝ), f h) =
      ∫ t in Ioo (0 : ℝ) 1, ((1 - t) ^ 2)⁻¹ * f (i6ScaleOfUnit t) := by
  rw [i6_scaleOfUnit_is_betaPrime, ← image_betaPrimeSubst one_pos,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ ht => hasDerivWithinAt_betaPrimeSubst one_pos ht) (injOn_betaPrimeSubst one_pos)]
  simp [betaPrimeSubstDeriv, abs_inv, abs_pow]

theorem i6_integrable_scaleOfUnit (f : ℝ → ℝ) :
    IntegrableOn f (Ioi (0 : ℝ)) ↔
      IntegrableOn (fun t => ((1 - t) ^ 2)⁻¹ * f (i6ScaleOfUnit t)) (Ioo 0 1) := by
  rw [i6_scaleOfUnit_is_betaPrime, ← image_betaPrimeSubst one_pos,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ ht => hasDerivWithinAt_betaPrimeSubst one_pos ht) (injOn_betaPrimeSubst one_pos)]
  simp [betaPrimeSubstDeriv, abs_inv, abs_pow]

theorem i6_shareOfOdds_density {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 + s) ^ 2)⁻¹ / (i6ShareOfOdds s * (1 - i6ShareOfOdds s)) = s⁻¹ := by
  have h := hs.1
  have h1 : 0 < 1 + s := by positivity
  have h2 : 1 - s / (1 + s) = (1 + s)⁻¹ := by field_simp; ring
  unfold i6ShareOfOdds
  rw [h2]
  field_simp

theorem i6_scaleOfUnit_density {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    let w := i6ShareOfOdds s
    let h := i6ScaleOfUnit t
    ((1 - t) ^ 2)⁻¹ * ((1 - 2 * w) / ((h + w) * (h + 1 - w))) =
      negShare.kernel s t - negInvShare.kernel s t := by
  have hs0 := hs.1
  have ht0 := ht.1
  have hp := sub_pos.mpr ht.2
  have hS : 0 < 1 + s := by positivity
  have H := i6_scaleOfUnit_pos ht
  have W := i6_shareOfOdds_mem hs
  have hN : 0 < t + s := add_pos ht0 hs0
  have hM : 0 < t + s⁻¹ := add_pos ht0 (inv_pos.mpr hs0)
  dsimp only
  unfold I6MovingLetter.kernel I6MovingLetter.location
  rw [sub_neg_eq_add, sub_neg_eq_add]
  have ha : 0 < i6ScaleOfUnit t + i6ShareOfOdds s := add_pos H W.1
  have hb : 0 < i6ScaleOfUnit t + 1 - i6ShareOfOdds s := by linarith [W.2]
  unfold i6ShareOfOdds i6ScaleOfUnit at *
  have htS : 0 < 1 + s * t := by positivity
  field_simp [htS.ne']
  ring_nf
  field_simp [htS.ne']
  ring

theorem i6_scaleOfUnit_linear_density {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    let w := i6ShareOfOdds s
    i6ScaleOfUnit t * (negShare.kernel s t - negInvShare.kernel s t) =
      -w * negShare.kernel s t + (1 - w) * negInvShare.kernel s t +
        (2 * w - 1) * one.kernel s t := by
  have hs0 := hs.1
  have ht0 := ht.1
  have hp := sub_pos.mpr ht.2
  have hS : 0 < 1 + s := by positivity
  have hN : 0 < t + s := add_pos ht0 hs0
  have hM : 0 < t + s⁻¹ := add_pos ht0 (inv_pos.mpr hs0)
  have he : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
  dsimp only
  unfold I6MovingLetter.kernel I6MovingLetter.location i6ShareOfOdds i6ScaleOfUnit
  rw [sub_neg_eq_add, sub_neg_eq_add]
  field_simp
  ring

end QED.ThreeLoopE
