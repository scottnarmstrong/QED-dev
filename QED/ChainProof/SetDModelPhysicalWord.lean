/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelOnShellExchange
public import QED.ChainProof.SetDPhotonLimProjection
import QED.ChainProof.SetDPhotonLimSpinParity

/-!
# Schwinger exchange for each spin term of the physical tensor

The zero-coefficient terms vanish. Every other coefficient selects an even
closed Weyl flip parity, so the unit-mass analytic exchange applies at the
spatial directions used by the Pauli projection.
-/

public section

open Complex MeasureTheory Set
open QED.ChainProof.SetDWard QED.ChainProof.SetDPauli
open QED.ChainProof.SetDNest (sdSlots sdRaisedDirection)
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexSet)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDModel

/-- The regulator-free Schwinger ray moment of one physical spin term. -/
@[expose] noncomputable def sdModelPhysicalWordRay (w : SdSoftWord) (K : ℂ) : ℂ :=
  let a := sdParamAlpha w.o w.g
  let p := sdParamOffsets w.g (restMomentum 1) 0
  let M := sdParamMasses 0 1 1
  let R := sdParamWordPoly 1 1 (sdRaisedDirection w.ρ) false w.g (some w.bump) w.j w.rs
  if w.bump then
    let a' := sdParamRepeat a w.j
    let p' := sdParamRepeat p w.j
    let M' := sdParamRepeat M w.j
    let P := sdProductPoly a' p' (Fin.snoc R 1) K
    (I ^ 3 * (Real.pi : ℂ) ^ 6) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 9 *
        ∫ x in simplexSet 9, sdModelNormalizedRayMoment 3 volume
          (sdModelParamDenominator a' p' M') (sdEvenWickNumerator a' p' P) x t
  else
    let P := sdProductPoly a p R K
    (I ^ 3 * (Real.pi : ℂ) ^ 6) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ 8 *
        ∫ x in simplexSet 8, sdModelNormalizedRayMoment 3 volume
          (sdModelParamDenominator a p M) (sdEvenWickNumerator a p P) x t

/-- Each resolved physical radial term is represented by its Schwinger moment
with no positivity or integrability assumptions. -/
theorem sdModel_physicalSpinWord_eq_ray (o : Bool) (g : Fin 3) (j : Fin 4)
    (hj : (sdSlots g j).2 = true) (bump : Bool) (ρ : Fin 4) (hρ : ρ ≠ 0)
    (u : Fin 3 → Fin 4) (μ α β : Fin 4) (a : SdOpenSpin) (b : SdClosedSpin) :
    let K := sdPhotonSpinCoeff o g u (fun _ => false) μ α β a b
    let w : SdSoftWord := ⟨o, g, j, bump, ρ, 1, 1, sdParamSpinPairs a b⟩
    sdParamWordValue o g 0 1 1 (restMomentum 1) 0 (sdRaisedDirection ρ)
      false (some bump) j (sdParamSpinPairs a b) K = sdModelPhysicalWordRay w K := by
  intro K w
  by_cases hK : K = 0
  · rw [hK]
    cases bump <;>
      simp [w, sdParamWordValue, sdProductPoly, pvL, euclNumeratorKernelLoopParam,
        sdModelPhysicalWordRay, sdModelNormalizedRayMoment, sdEvenWickNumerator]
  have hCoeff : sdParamSpinCoeff (fun i => Dirac.gamma (u i))
      (sdParamGammas o g u (Dirac.gamma μ)) α β a b ≠ 0 := by
    intro hz
    exact hK (by simp only [K, sdPhotonSpinCoeff, hz, mul_zero])
  have hFlip : ((∑ i : Fin 4, if w.flip i then 1 else 0) : ℕ) % 2 = 0 := by
    simpa only [w, SdSoftWord.flip, SdSoftWord.closedPair, bne_iff_ne] using
      sd_closed_spin_flip_even o g u μ α β a b hCoeff
  cases hb : bump
  · have hh := sdModel_nine_eq_normalizedRayMoment w hb rfl rfl hρ hj hFlip K
    simpa only [w, hb, sdModelPhysicalWordRay, sdParamWordValue, Option.some.injEq,
      Bool.false_eq_true, ite_false] using hh
  · have hh := sdModel_ten_eq_normalizedRayMoment w hb rfl rfl hρ hj hFlip K
    simpa only [w, hb, sdModelPhysicalWordRay, sdParamWordValue, Option.some.injEq,
      ite_true] using hh

end QED.ChainProof.SetDModel
