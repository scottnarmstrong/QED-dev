/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelOriginalRay
public import QED.ChainProof.SetDModelCommonWord
import QED.ChainProof.SetDModelSchwingerScale
import QED.ChainProof.SetDModelFamilySquare
import QED.DimReg.TwoLoopBridgeLPChange
import QED.DimReg.TwoLoopBridgeLP

/-!
# The original physical word on the canonical orthant

The integral of the grouped angular ray is exactly the Mellin-free
Schwinger moment. Integrability of the lowered parent justifies the
two-variable cone Fubini exchange.
-/

public section

open Complex Matrix MeasureTheory MvPolynomial Set Filter
open QED.ChainProof.SetDWard QED.ChainProof.SetDNest
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.ChengWu (openSimplex simplexSet_ae_eq_openSimplex)
open QED.DimReg (posOrthant mem_posOrthant)
open QED.DimReg.LPChange (simplexPoint_pos measurableSet_openSimplex coneIntegrand
  integral_posOrthant_eq_prod integrableOn_posOrthant_iff)

namespace QED.ChainProof.SetDModel

private theorem originalCopies_sum (g : Fin 3) (j : Fin 4) (bump : Bool) :
    (∑ i : Fin 8, (sdModelOriginalCopies g j bump).count i) =
      (sdModelOriginalCopies g j bump).length := by
  revert g j bump
  decide +kernel

private theorem original_weight_ray (w : SdSoftWord) (t : ℝ) (z : Fin 8 → ℝ) :
    let l := sdModelOriginalCopies w.g w.j w.bump
    sdModelWeight (fun i => l.count i + 1) (t • z) =
      (t : ℂ) ^ l.length * sdModelWeight (fun i => l.count i + 1) z := by
  intro l
  simp only [sdModelWeight, Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_pow]
  rw [← show (∑ i : Fin 8, l.count i) = l.length from originalCopies_sum w.g w.j w.bump,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

private theorem softWickArg_ray (o : Bool) (z : Fin 8 → ℝ) {t : ℝ}
    (ht : t ≠ 0) (hdet : (symanzikMatrix (sdSoftAlpha o) z).det ≠ 0) (ℓ : Fin 3 → Fin 4 → ℝ) :
    sdModelSoftWickArg o (t • z) ℓ = sdModelSoftWickArg o z ℓ := by
  obtain ⟨hE, hS⟩ := sdModel_shift_ray_smul (sdSoftAlpha o) (sdSoftOffset 1) z ht hdet
  unfold sdModelSoftWickArg sdModelShiftedWickArg
  rw [hE, hS]

private theorem canonical_ray_eq (w : SdSoftWord) (hm : w.m = 1) (hM : w.M = 1)
    (hρ : w.ρ ≠ 0) (K : ℂ) {t : ℝ} (ht : 0 < t) (z : Fin 8 → ℝ) (hz : z ∈ posOrthant 8) :
    ((Real.pi : ℂ) ^ 6)⁻¹ *
        sdModelFamilyGaussianMoment (sdModelOriginalWordPolynomial w K)
          (sdModelFamilyFaceParam w.o (t • z)) =
      sdModelOriginalSoftRay w K t z := by
  let P := sdModelOriginalWordPolynomial w K
  have hz' : t • z ∈ posOrthant 8 :=
    mem_posOrthant.mpr fun i => mul_pos ht (mem_posOrthant.mp hz i)
  have hdet := (sdModel_softMatrix_posDef w.o hz).det_pos.ne'
  rw [sdModel_familyGaussianMoment_eq_softCentered w.o hz' P,
    ← sdModel_integral_softCenteredGaussian_even w.o hz' P]
  unfold sdModelOriginalSoftRay
  congr 1
  apply integral_congr_ae (Eventually.of_forall fun ℓ => ?_)
  rw [sdModel_euclDenominator_ray_smul _ _ z _ ht.ne' hdet ℓ]
  simp only [softWickArg_ray w.o z ht.ne' hdet, P, sdModelOriginalWordPolynomial,
    sdModel_eval_unroutePolynomial_routeComplex,
    sdModel_eval_softWordPolynomial_centered w hm hM hρ, ← mul_add, mul_div_assoc,
    sdModelSoftRawNumerator, sdModelSoftCenteredDen, hm, hM, mul_comm t]

/-- The Schwinger ray of the original word is its canonical weighted orthant
moment with the three-loop Wick phase. -/
theorem sdModel_physicalWordRay_eq_originalMoment (w : SdSoftWord)
    (hm : w.m = 1) (hM : w.M = 1) (hρ : w.ρ ≠ 0) (K : ℂ)
    (hI : IntegrableOn (sdModelFamilyWeightedMoment (sdModelOriginalFamilyWeight w)
      (sdModelOriginalWordPolynomial w K)) (posOrthant 8)) :
    sdModelPhysicalWordRay w K =
      I ^ 3 * ∫ x in posOrthant 8, sdModelFamilyWeightedMoment (sdModelOriginalFamilyWeight w)
        (sdModelOriginalWordPolynomial w K) x := by
  let c := ((Real.pi : ℂ) ^ 6)⁻¹
  let G := sdModelFamilyWeightedMoment (sdModelOriginalFamilyWeight w)
    (sdModelOriginalWordPolynomial w K)
  let F (z : Fin 8 → ℝ) := c * G (sdModelParamPerm w.o z)
  have hmp := (sdModel_paramPerm_measurePreserving w.o)
  have hpre := sdModel_paramPerm_preimage w.o
  have hG : IntegrableOn (G ∘ sdModelParamPerm w.o) (posOrthant 8) := by
    have hh := hmp.integrableOn_comp_preimage (f := G) (s := posOrthant 8)
      (sdModelParamPerm w.o).measurableEmbedding
    rw [hpre] at hh
    exact hh.mpr hI
  have hF : IntegrableOn F (posOrthant 8) := hG.const_mul c
  have hInt : (∫ z in posOrthant 8, F z) = c * ∫ x in posOrthant 8, G x := by
    simp only [F, integral_const_mul]
    congr 1
    calc
      (∫ z in posOrthant 8, G (sdModelParamPerm w.o z)) =
          ∫ z in sdModelParamPerm w.o ⁻¹' posOrthant 8, G (sdModelParamPerm w.o z) := by
        rw [hpre]
      _ = ∫ x in posOrthant 8, G x :=
        hmp.setIntegral_preimage_emb (sdModelParamPerm w.o).measurableEmbedding _ _
  let R (q : ℝ × (Fin 7 → ℝ)) :=
    (q.1 : ℂ) ^ (7 + (sdModelOriginalCopies w.g w.j w.bump).length) *
      (sdModelWeight (fun i => (sdModelOriginalCopies w.g w.j w.bump).count i + 1)
        (simplexPoint q.2) * sdModelOriginalSoftRay w K q.1 (simplexPoint q.2))
  have hR (q : ℝ × (Fin 7 → ℝ)) (hq : q ∈ Ioi 0 ×ˢ openSimplex 7) :
      coneIntegrand F q = R q := by
    have hz : simplexPoint q.2 ∈ posOrthant 8 := mem_posOrthant.mpr (simplexPoint_pos hq.2)
    have ht : 0 < q.1 := hq.1
    simp only [coneIntegrand, F, G, sdModelFamilyWeightedMoment, sdModel_weight_paramPerm,
      sdModel_originalWeight_perm, Complex.real_smul, ofReal_pow, R]
    rw [original_weight_ray w q.1 (simplexPoint q.2), pow_add]
    have hface (z : Fin 8 → ℝ) :
        Fin.snoc (sdModelParamPerm w.o z) 0 = sdModelFamilyFaceParam w.o z := by
      unfold sdModelFamilyFaceParam
      congr 1
      funext i
      change sdModelParamPerm w.o z i = z ((sdModelSoftToFamily w.o).symm i)
      conv_lhs => rw [← (sdModelSoftToFamily w.o).apply_symm_apply i]
      exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
    rw [hface]
    change _ = _ * (_ * sdModelOriginalSoftRay w K q.1 (simplexPoint q.2))
    rw [← canonical_ray_eq w hm hM hρ K ht _ hz]
    dsimp only [c]
    ring
  have hs : MeasurableSet (Ioi (0 : ℝ) ×ˢ openSimplex 7) :=
    measurableSet_Ioi.prod measurableSet_openSimplex
  have hRi := (integrableOn_posOrthant_iff F).mp hF
  have hr : Integrable R ((volume.restrict (Ioi 0)).prod (volume.restrict (openSimplex 7))) := by
    rw [Measure.prod_restrict]
    exact hRi.congr_fun hR hs
  have hC : (∫ z in posOrthant 8, F z) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (7 + (sdModelOriginalCopies w.g w.j w.bump).length) *
        ∫ x in simplexSet 7, sdModelWeight (fun i =>
          (sdModelOriginalCopies w.g w.j w.bump).count i + 1) (simplexPoint x) *
          sdModelOriginalSoftRay w K t (simplexPoint x) := by
    rw [integral_posOrthant_eq_prod, setIntegral_congr_fun hs hR, ← Measure.prod_restrict,
      integral_prod _ hr]
    simp only [R, integral_const_mul]
    rw [Measure.restrict_congr_set (simplexSet_ae_eq_openSimplex (0 : Fin 7))]
  rw [sdModel_physicalWordRay_eq_grouped w hm hM hρ K, ← hC, hInt]
  have hπ : ((Real.pi : ℂ) ^ 6) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, mul_assoc (I ^ 3), show c = ((Real.pi : ℂ) ^ 6)⁻¹ from rfl,
    mul_inv_cancel₀ hπ, mul_one]

end QED.ChainProof.SetDModel
