/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The positive-domain Schwinger exchange on projective rays

The product argument includes the angular measure and its weight, so absolute
integrability suffices even for a complex numerator whose angular or momentum
integrals involve cancellation.
-/

public section

open MeasureTheory Set Complex

namespace QED.ChainProof.SetDModel

/-- The normalization of the loop Gaussian on a Schwinger ray at integer dimension four. -/
@[expose] noncomputable def sdModelNormalizedRayMoment {X Y : Type*} [MeasurableSpace Y] (L : ℕ)
    (ν : Measure Y) (D : X → Y → ℝ) (P : X → Y → ℂ) (x : X) (t : ℝ) : ℂ :=
  ((Real.pi : ℂ) ^ (2 * L))⁻¹ * ∫ y, P x y * exp (-(D x y * t : ℝ)) ∂ν

/-- Positive-denominator Schwinger exchange including the angular integral.
The factorial, Wick phase, and loop Gaussian normalization are displayed explicitly. -/
theorem sdModel_integral_normalizedRayMoment_of_pos {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (L n : ℕ) (D : X → Y → ℝ) (P : X → Y → ℂ) (w : X → ℂ)
    (hD : ∀ᵐ q ∂μ.prod ν, 0 < D q.1 q.2)
    (hd : Measurable (fun q : X × Y => D q.1 q.2))
    (hp : Measurable (fun q : X × Y => P q.1 q.2)) (hw : Measurable w)
    (hI : Integrable (fun q : X × Y => w q.1 * (P q.1 q.2 *
      ((D q.1 q.2 : ℂ) ^ (n + 1))⁻¹)) (μ.prod ν)) :
    ((n.factorial : ℂ) * I ^ L) *
        (∫ x, w x * ∫ y, P x y * ((D x y : ℂ) ^ (n + 1))⁻¹ ∂ν ∂μ) =
      (I ^ L * (Real.pi : ℂ) ^ (2 * L)) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n *
          ∫ x, w x * sdModelNormalizedRayMoment L ν D P x t ∂μ := by
  let d : X × Y → ℝ := fun q => D q.1 q.2
  let p : X × Y → ℂ := fun q => w q.1 * P q.1 q.2
  have hQ : Integrable (fun q => p q * ((d q : ℂ) ^ (n + 1))⁻¹) (μ.prod ν) := by
    simpa only [d, p, mul_assoc] using hI
  obtain ⟨hl, he⟩ :=
    sdModel_integral_laplace_moment n d p hD hd ((hw.comp measurable_fst).mul hp) hQ
  rw [← mul_comm (I ^ L) (n.factorial : ℂ), mul_assoc]
  have horig :
      (∫ x, w x * ∫ y, P x y * ((D x y : ℂ) ^ (n + 1))⁻¹ ∂ν ∂μ) =
        ∫ q, p q * ((d q : ℂ) ^ (n + 1))⁻¹ ∂μ.prod ν := by
    rw [integral_prod _ hQ]
    simp only [p, d, mul_assoc, integral_const_mul]
  rw [horig, he]
  let R (t : ℝ) := ∫ x, w x * ∫ y, P x y * exp (-(D x y * t : ℝ)) ∂ν ∂μ
  have hr : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      (∫ q, p q * exp (-(d q * t : ℝ)) ∂μ.prod ν) = R t := by
    filter_upwards [hl.prod_left_ae, ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))]
      with t hlt ht
    let c : ℂ := (t ^ n : ℝ)
    have hc : c ≠ 0 := ofReal_ne_zero.mpr (pow_ne_zero _ (mem_Ioi.mp ht).ne')
    have hlt' := hlt.const_mul c⁻¹
    have hS : Integrable (fun q => p q * exp (-(d q * t : ℝ))) (μ.prod ν) := by
      refine hlt'.congr (Filter.Eventually.of_forall fun q => ?_)
      change c⁻¹ * (p q * ((t ^ n * Real.exp (-(d q * t)) : ℝ) : ℂ)) = _
      rw [ofReal_mul, ofReal_exp, ofReal_neg]
      calc
        _ = (c⁻¹ * c) * (p q * exp (-(d q * t : ℝ))) := by dsimp only [c]; ring
        _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]
    rw [integral_prod _ hS]
    simp only [p, d, R, mul_assoc, integral_const_mul]
  have hinner (t : ℝ) :
      (∫ x, w x * sdModelNormalizedRayMoment L ν D P x t ∂μ) =
        ((Real.pi : ℂ) ^ (2 * L))⁻¹ * R t := by
    simp only [sdModelNormalizedRayMoment, R, mul_left_comm (w _), integral_const_mul]
  simp_rw [hinner]
  have hIoi :
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * ∫ q, p q * exp (-(d q * t : ℝ)) ∂μ.prod ν) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * R t := by
    refine integral_congr_ae ?_
    filter_upwards [hr] with t ht using congrArg ((t : ℂ) ^ n * ·) ht
  rw [hIoi]
  simp_rw [mul_left_comm ((_: ℂ) ^ n), integral_const_mul]
  have hpi : ((Real.pi : ℂ) ^ (2 * L)) ≠ 0 :=
    pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [mul_assoc, ← mul_assoc ((Real.pi : ℂ) ^ (2 * L)), mul_inv_cancel₀ hpi, one_mul]

end QED.ChainProof.SetDModel
