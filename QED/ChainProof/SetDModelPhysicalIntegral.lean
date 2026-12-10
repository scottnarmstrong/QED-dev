/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelOriginalOrthant
public import QED.ChainProof.SetDPhotonLimProjection
import QED.ChainProof.SetDPhotonLimSpinParity

/-!
# Each physical spin term at the common parent

A zero spin coefficient contributes the zero moment. Every contributing
term has the closed Weyl parity used by the joint integrability proof.
-/

public section

open Complex MeasureTheory MvPolynomial
open QED.ChainProof.SetDWard QED.ChainProof.SetDPauli
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.Integration.LoopParam
open QED.DimReg (posOrthant)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDModel

/-- Each resolved physical term is absolutely integrable at the common
parent and equals its weighted Gaussian integral times the Wick phase. -/
theorem sdModel_physicalSpinWord_eq_common (o : Bool) (g : Fin 3) (j : Fin 4)
    (hj : (sdSlots g j).2 = true) (bump : Bool) (ρ : Fin 4) (hρ : ρ ≠ 0)
    (u : Fin 3 → Fin 4) (μ α β : Fin 4) (a : SdOpenSpin) (b : SdClosedSpin) :
    let K := sdPhotonSpinCoeff o g u (fun _ => false) μ α β a b
    let P := sdModelClearedWord o g j bump ρ (sdParamSpinPairs a b) K
    IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent P) (posOrthant 8) ∧
      sdParamWordValue o g 0 1 1 (restMomentum 1) 0 (sdRaisedDirection ρ)
        false (some bump) j (sdParamSpinPairs a b) K =
        I ^ 3 * ∫ x in posOrthant 8, sdModelFamilyWeightedMoment sdModelSoftParent P x := by
  intro K P
  let w : SdSoftWord := ⟨o, g, j, bump, ρ, 1, 1, sdParamSpinPairs a b⟩
  by_cases hK : K = 0
  · have hP : P = 0 := by
      simp [P, hK, sdModelClearedWord, sdModelUnroutePolynomial, sdProductPoly]
    rw [hP, hK]
    have hw : sdModelFamilyWeightedMoment sdModelSoftParent 0 = 0 := by
      funext x
      simp only [sdModelFamilyWeightedMoment, sdModelFamilyGaussianMoment, map_zero,
        zero_mul, integral_zero, mul_zero, Pi.zero_apply]
    simp only [hw, Pi.zero_apply, integral_zero, mul_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    cases bump <;>
      simp [sdParamWordValue, sdProductPoly, pvL, euclNumeratorKernelLoopParam]
  have hCoeff : sdParamSpinCoeff (fun i => Dirac.gamma (u i))
      (sdParamGammas o g u (Dirac.gamma μ)) α β a b ≠ 0 := by
    intro hz
    exact hK (by simp only [K, sdPhotonSpinCoeff, hz, mul_zero])
  have hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0 := by
    simpa only [w, SdSoftWord.flip, SdSoftWord.closedPair, bne_iff_ne] using
      sd_closed_spin_flip_even o g u μ α β a b hCoeff
  have hc : IntegrableOn (sdModelFamilyWeightedMoment sdModelSoftParent P) (posOrthant 8) :=
    sdModel_commonWord_integrable w rfl rfl hρ hj hFlip K
  obtain ⟨hi, hI⟩ := sdModel_originalParent_eq_common w K hc
  refine ⟨hc, ?_⟩
  rw [sdModel_physicalSpinWord_eq_ray o g j hj bump ρ hρ u μ α β a b]
  change sdModelPhysicalWordRay w K = _
  rw [sdModel_physicalWordRay_eq_originalMoment w rfl rfl hρ K hi, hI]

end QED.ChainProof.SetDModel
