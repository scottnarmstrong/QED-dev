/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelSectorBound
public import QED.ChainProof.SetDPhotonLimEnvelope
import QED.ChainProof.SetDPhotonLimRadial

/-!
# Signed radial estimate at the common set (d) exponents

At the common denominator power fourteen, the radial integration leaves a
positive power of F in the denominator and a signed power of U.
-/

public section

open MeasureTheory
open QED.ChainProof.SetDWard QED.Integration.LoopParam
open QED.Integration.LoopWick (euclQuad)

namespace QED.ChainProof.SetDModel

/-- The lifted unit-mass radial envelope integrates to the signed
parameter ratio controlled by the sector bounds. -/
theorem sdModel_integral_liftedRadialEnvelope (o : Bool) (den center shift : List (Fin 8))
    (hden : den.length = 14) (hk : center.length % 2 = 0) (hdeg : center.length ≤ 14)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 < z i)
    (hA : (symanzikMatrix (sdSoftAlpha o) z).PosDef) :
    Integrable (sdSoftRadialEnvelope o 1 den center shift z) ∧
      (∫ ℓ, sdSoftRadialEnvelope o 1 den center shift z ℓ) =
        sdSoftRadialConstant 1 den.length center.length *
          sdModelSectorRatio o center shift ((center.length : ℝ) + shift.length - 6)
            (8 - center.length / 2) z := by
  let U := symanzikU (sdSoftAlpha o) z
  let F := sdSoftEval (sdSoftFTerms o) z
  let V := sdSoftRadialV o 1 z
  let p := den.length - center.length / 2
  let b := 8 - center.length / 2
  have hU : 0 < U := hA.det_pos
  have hF : 0 < F := sd_softFTerms_eval_pos o z hz
  have hv : V = F / U := by simp only [V, sdSoftRadialV, one_pow, one_mul, F, U]
  have hV : 0 < V := hv ▸ div_pos hF hU
  have hp : 6 < p := by dsimp only [p]; omega
  have hbp : p - 6 = b := by dsimp only [p, b]; omega
  obtain ⟨hi, he⟩ := sd_integrable_radialWick_three hA hV hp
  refine ⟨hi.const_mul _, ?_⟩
  simp only [sdSoftRadialEnvelope, integral_const_mul]
  change sdSoftNumeratorBound o center shift z *
    (∫ ℓ, ((euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ + V) ^ p)⁻¹) = _
  rw [he, hbp]
  have hC :
      (center.map fun i => Real.sqrt (|sdSoftEval (sdSoftHTerms o i) z| / U)).prod =
      (center.map fun i => Real.sqrt |sdSoftEval (sdSoftHTerms o i) z|).prod *
        (U ^ (center.length / 2))⁻¹ := by
    simp_rw [Real.sqrt_div (abs_nonneg _), div_eq_mul_inv]
    rw [List.prod_map_mul, List.map_const', List.prod_replicate, inv_pow]
    have hn : center.length = 2 * (center.length / 2) := by omega
    congr 2
    nth_rw 1 [hn]
    rw [pow_mul, Real.sq_sqrt hU.le]
  have hS :
      (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z| / U).prod =
      (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z|).prod * (U ^ shift.length)⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [List.prod_map_mul, List.map_const', List.prod_replicate, inv_pow]
  let a := (center.length : ℝ) + shift.length - 6
  have ha : U ^ (-a) = U ^ b / (U ^ 2 * U ^ (center.length / 2) * U ^ shift.length) := by
    rw [← pow_add, ← pow_add, ← Real.rpow_natCast U b,
      ← Real.rpow_natCast U (2 + center.length / 2 + shift.length), ← Real.rpow_sub hU]
    congr 1
    have hc : center.length / 2 ≤ 8 := by omega
    have heq : ((center.length : ℝ) = 2 * ((center.length / 2 : ℕ) : ℝ)) := by
      exact_mod_cast (show center.length = 2 * (center.length / 2) by omega)
    rw [show (b : ℝ) = 8 - ((center.length / 2 : ℕ) : ℝ) by
      exact Nat.cast_sub hc]
    simp only [Nat.cast_add, Nat.cast_ofNat, a]
    linarith only [heq]
  unfold sdSoftNumeratorBound sdSoftRadialConstant sdModelSectorRatio
  dsimp only
  rw [← sd_softU_eval]
  rw [hC, hS]
  let C := Real.pi ^ 6 * (Real.Gamma ((p : ℝ) - 6) / Real.Gamma p)
  let H := (center.map fun i => Real.sqrt |sdSoftEval (sdSoftHTerms o i) z|).prod
  let S := (shift.map fun i => |sdSoftEval (sdSoftSTerms o i) z|).prod
  change (H * (U ^ (center.length / 2))⁻¹ * (S * (U ^ shift.length)⁻¹)) *
    (C * (U ^ 2)⁻¹ * (V ^ b)⁻¹) = C * ((1 ^ 2 : ℝ) ^ _)⁻¹ * (H * S * U ^ (-a) / F ^ b)
  rw [ha, hv, div_pow]
  simp only [one_pow, inv_one, mul_one]
  field_simp [hU.ne', hF.ne']

end QED.ChainProof.SetDModel
