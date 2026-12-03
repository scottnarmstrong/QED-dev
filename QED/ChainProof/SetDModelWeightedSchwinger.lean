/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelParamLaplace
public import QED.ChainProof.SetDModelSchwingerScale
public import QED.ChainProof.SetDModelOrthantExchange
public import QED.ChainProof.SetDModelLift
import QED.DimReg.TwoLoopBridgeLP

/-!
# Weighted Schwinger form of the completed-square moment

The integer multiplicities of merged lines enter through the product of their
factorial-normalized powers. The shift in the Wick polynomial is determined by
the same barycentric matrix as the remainder and is independent of ray scale.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Set Filter
open QED.DimReg (posOrthant)
open QED.DimReg.LPChange (simplexPoint_pos)
open QED.Integration.LoopParam
open QED.Integration.LoopWick (euclQuad wickArg)
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.ChengWu (openSimplex simplexSet_ae_eq_openSimplex)
open QED.ChainProof.SetDWard (sdEvenWickNumerator)

namespace QED.ChainProof.SetDModel

variable {L m : ℕ} (a : Fin (m + 1) → Fin L → ℝ)
  (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ)
  (P : MvPolynomial (Fin L × Fin 4) ℂ)

/-- Factorial-weighted orthant Gaussian moment with reflection in the centered loop variables. -/
@[expose] noncomputable def sdModelWeightedSchwingerMoment (b : Fin (m + 1) → ℕ)
    (z : Fin (m + 1) → ℝ) : ℂ :=
  let S := loopMomenta (energyShift a p z) (spatialShift a p z)
  let N := fun ℓ => eval (fun j => wickArg ℓ j - (S j.1 j.2 : ℂ)) P
  sdModelWeight (fun i => b i + 1) z * (((Real.pi : ℂ) ^ (2 * L))⁻¹ *
    ∫ ℓ, ((N ℓ + N (-ℓ)) / 2) *
      exp (-(euclQuad (symanzikMatrix a z) ℓ + symanzikV a p M z : ℝ)))

private theorem modelWeight_ray_smul (b : Fin (m + 1) → ℕ) (t : ℝ) (z : Fin (m + 1) → ℝ) :
    sdModelWeight (fun i => b i + 1) (t • z) =
      (t : ℂ) ^ (∑ i, b i) * sdModelWeight (fun i => b i + 1) z := by
  simp only [sdModelWeight, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_pow]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

/-- Weighted momentum-to-Schwinger exchange for the simplex of distinct lines. -/
theorem sdModel_integral_weightedSchwinger_of_pos (hm : 0 < m) (b : Fin (m + 1) → ℕ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hV : ∀ x ∈ openSimplex m, 0 < symanzikV a p M (simplexPoint x))
    (hI : Integrable (fun q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ) =>
        sdModelWeight (fun i => b i + 1) (simplexPoint q.1) *
          (sdEvenWickNumerator a p P q.1 q.2 *
            ((sdModelParamDenominator a p M q.1 q.2 : ℂ) ^ (m + (∑ i, b i) + 1))⁻¹))
      ((volume.restrict (simplexSet m)).prod volume)) :
    IntegrableOn (sdModelWeightedSchwingerMoment a p M P b) (posOrthant (m + 1)) ∧
      (((m + (∑ i, b i)).factorial : ℂ) * I ^ L) *
        (∫ x in simplexSet m, sdModelWeight (fun i => b i + 1) (simplexPoint x) *
          ∫ ℓ, sdEvenWickNumerator a p P x ℓ *
            ((sdModelParamDenominator a p M x ℓ : ℂ) ^ (m + (∑ i, b i) + 1))⁻¹) =
      (I ^ L * (Real.pi : ℂ) ^ (2 * L)) *
        ∫ z in posOrthant (m + 1), sdModelWeightedSchwingerMoment a p M P b z := by
  let w (x : Fin m → ℝ) := sdModelWeight (fun i => b i + 1) (simplexPoint x)
  obtain ⟨hd, hp⟩ := sdModel_measurable_paramData a p M P
  have hw : Measurable w := by
    have hc : Continuous w := by
      unfold w sdModelWeight
      exact continuous_finsetProd _ fun i _ =>
        ((Complex.continuous_ofReal.comp (QED.Integration.TwoLoop.continuous_simplexPoint i)).pow
          ((b i + 1) - 1)).div_const _
    exact hc.measurable
  have hx : ∀ᵐ x ∂volume.restrict (simplexSet m), x ∈ openSimplex m := by
    rw [Measure.restrict_congr_set (simplexSet_ae_eq_openSimplex ⟨0, hm⟩)]
    exact ae_restrict_mem QED.DimReg.LPChange.measurableSet_openSimplex
  have hD₀ : ∀ᵐ q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂(volume.restrict (simplexSet m)).prod volume, q.1 ∈ openSimplex m :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hx
  have hD : ∀ᵐ q : (Fin m → ℝ) × (Fin L → Fin 4 → ℝ)
      ∂(volume.restrict (simplexSet m)).prod volume, 0 < sdModelParamDenominator a p M q.1 q.2 := by
    filter_upwards [hD₀] with q hq
    have hpd := posDef_symanzikMatrix a (simplexPoint_pos hq) hspan
    exact add_pos_of_nonneg_of_pos (sdModel_euclQuad_nonneg hpd q.2) (hV q.1 hq)
  refine sdModel_integral_orthantMoment_of_pos hm (Nat.le_add_right _ _) L
    (sdModelParamDenominator a p M) (sdEvenWickNumerator a p P) w
    (sdModelWeightedSchwingerMoment a p M P b) hD hd hp hw hI ?_
  intro t ht x hx'
  have ht' : t ≠ 0 := (mem_Ioi.mp ht).ne'
  let z := simplexPoint x
  have hA := (posDef_symanzikMatrix a (simplexPoint_pos hx') hspan).det_pos.ne'
  obtain ⟨hE, hS⟩ := sdModel_shift_ray_smul a p z ht' hA
  dsimp only [z] at hE hS
  simp only [sdModelWeightedSchwingerMoment, sdModelNormalizedRayMoment, w,
    modelWeight_ray_smul, hE, hS, Nat.add_sub_cancel_left, mul_assoc]
  congr 3
  apply integral_congr_ae (Eventually.of_forall fun ℓ => ?_)
  rw [sdModel_euclDenominator_ray_smul a p z M ht' hA, mul_comm t]
  rfl

end QED.ChainProof.SetDModel
