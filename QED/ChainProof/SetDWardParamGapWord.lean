/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamMatrixWord
public import QED.ChainProof.SetDNestDiagonal
import QED.GradedProof.VP2VWard

/-! # The finite photon and spin expansions of a Ward gap word -/

public section

open Complex
open QED.WickModel (Params)
open QED.ChainProof.SetDNest
open QED.Integration.LoopParam
open QED.OneLoop (photonPropagator)
open QED.TwoLoop.Bridge (propDenom photonPropagator_eq_sub)

namespace QED.ChainProof.SetDWard

/-- Select the physical or the Pauli–Villars mass on each photon. -/
@[expose] def sdParamPhotonMass (mγ Λ : ℝ) (s : Fin 3 → Bool) (i : Fin 3) : ℝ :=
  if s i then Λ else mγ

/-- The diagonal photon metric times the sign of the selected reciprocal. -/
@[expose] noncomputable def sdParamPhotonFactor (u : Fin 3 → Fin 4) (i : Fin 3)
    (s : Bool) : ℂ :=
  (Minkowski.metric (u i) (u i) : ℂ) * (if s then -1 else 1)

private theorem sd_paramExteriorMomenta (o : Bool) (g : Fin 3) (p q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 5) :
    lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q) (i.castAdd 4) ℓ =
      (![ℓ 0, ℓ 1, -sdAbsorbed q ℓ 2, p + q - ℓ 0, p + sdAbsorbed q ℓ 2] : Fin 5 → _) i := by
  funext μ
  cases o <;> fin_cases i <;>
    simp [sdParamAlpha, sdParamRows, sdParamClass, sdWardRows, sdParamOffsets, sdAbsorbed,
      lineMomentum, Fin.sum_univ_three, Fin.addCases] <;> abel

private theorem sd_paramLinePhoton (P : Params) (o : Bool) (g : Fin 3) (p q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) (i : Fin 3) :
    photonPropagator P.mγ P.Λ P.ε (-sdAbsorbed q ℓ i) (u i) (u i) =
      ∑ b : Bool, sdParamPhotonFactor u i b *
        (propDenom (if b then P.Λ else P.mγ) P.ε
          (lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q)
            ((i.castLE (by decide : 3 ≤ 5)).castAdd 4) ℓ))⁻¹ := by
  rw [sd_paramExteriorMomenta, photonPropagator_eq_sub, Fintype.sum_bool]
  fin_cases i <;>
    simp [sdParamPhotonFactor, sdAbsorbed, QED.GradedProof.VP2.propDenom_neg'] <;> ring

private theorem sd_paramPhoton_product (P : Params) (o : Bool) (g : Fin 3) (p q : Fin 4 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (u : Fin 3 → Fin 4) :
    (∏ i : Fin 3, photonPropagator P.mγ P.Λ P.ε (-sdAbsorbed q ℓ i) (u i) (u i)) =
      ∑ s : Fin 3 → Bool, (∏ i, sdParamPhotonFactor u i (s i)) *
        ∏ i : Fin 3, (propDenom (sdParamPhotonMass P.mγ P.Λ s i) P.ε
          (lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q)
            ((i.castLE (by decide : 3 ≤ 5)).castAdd 4) ℓ))⁻¹ := by
  simp only [sd_paramLinePhoton P o g p q ℓ u]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib, sdParamPhotonMass]

/-- A Ward gap word expanded over individual photon masses and scalar spin products. -/
@[expose] noncomputable def sdParamGapKernel (o : Bool) (g : Fin 3)
    (mγ Λ m M ε : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (H : Fin 4 → SetDSpinMatrix) (α β : Fin 4) (K : ℂ) : ℂ :=
  ∑ s : Fin 3 → Bool, ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
    sdParamWordKernel o g (sdParamPhotonMass mγ Λ s) m M ε p q v masked mode j
      (sdParamSpinPairs a b) ((K * ∏ i, sdParamPhotonFactor u i (s i)) *
        sdParamSpinCoeff (fun i => Dirac.gamma (u i)) H α β a b) ℓ

/-- The zero-regulator value of a Ward gap word, with every term given by the P2 value. -/
@[expose] noncomputable def sdParamGapValue (o : Bool) (g : Fin 3)
    (mγ Λ m M : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (u : Fin 3 → Fin 4)
    (H : Fin 4 → SetDSpinMatrix) (α β : Fin 4) (K : ℂ) : ℂ :=
  ∑ s : Fin 3 → Bool, ∑ a : SdOpenSpin, ∑ b : SdClosedSpin,
    sdParamWordValue o g (sdParamPhotonMass mγ Λ s) m M p q v masked mode j
      (sdParamSpinPairs a b) ((K * ∏ i, sdParamPhotonFactor u i (s i)) *
        sdParamSpinCoeff (fun i => Dirac.gamma (u i)) H α β a b)

/-- Reassemble the scalar parametric word expansion at the level of the Wick integrand. -/
theorem sd_exterior_paramGap_eq_kernel (P : Params) (o : Bool) (g : Fin 3)
    (m M : ℝ) (p q v : Fin 4 → ℝ) (masked : Bool)
    (mode : Option Bool) (j : Fin 4) (ℓ : Fin 3 → Fin 4 → ℝ)
    (u : Fin 3 → Fin 4) (H : Fin 4 → SetDSpinMatrix) (α β : Fin 4) (K : ℂ) :
    K * sdExterior P m p q ℓ u α β *
      sdSlotTrace H (fun i => sdParamSlotMatrix M P.ε v
        (sdSlotMomentum g (ℓ 2) (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) q i)
        masked g mode j i) =
      sdParamGapKernel o g P.mγ P.Λ m M P.ε p q v masked mode j ℓ u H α β K := by
  unfold sdExterior sdParamGapKernel
  rw [sd_paramPhoton_product P o g p q ℓ u]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  let γ := sdParamPhotonMass P.mγ P.Λ s
  let V := sdParamWordMatrices o g γ m M P.ε p q v masked mode j ℓ
  let C := K * ∏ i, sdParamPhotonFactor u i (s i)
  rw [← sd_paramMatrixWord_eq_atoms o g γ m M P.ε p q v masked mode j ℓ
    (fun i => Dirac.gamma (u i)) H α β C]
  change _ = sdMatrixWord (fun i => Dirac.gamma (u i)) H α β C V
  have he (i : Fin 4) : V (i.natAdd 5) =
      sdParamSlotMatrix M P.ε v
        (sdSlotMomentum g (ℓ 2) (ℓ (if o then 1 else 0)) (ℓ (if o then 0 else 1)) q i)
        masked g mode j i := by
    simp only [V, sdParamWordMatrices, Fin.addCases_right, sd_param_inner_momentum]
  have h₃ : V 3 = QED.OneLoop.electronPropagator m P.ε (p + q - ℓ 0) := by
    change V ((3 : Fin 5).castAdd 4) = _
    simp only [V, sdParamWordMatrices, Fin.addCases_left]
    exact congrArg (QED.OneLoop.electronPropagator m P.ε)
      (sd_paramExteriorMomenta o g p q ℓ 3)
  have h₄ : V 4 = QED.OneLoop.electronPropagator m P.ε (p + sdAbsorbed q ℓ 2) := by
    change V ((4 : Fin 5).castAdd 4) = _
    simp only [V, sdParamWordMatrices, Fin.addCases_left]
    exact congrArg (QED.OneLoop.electronPropagator m P.ε)
      (sd_paramExteriorMomenta o g p q ℓ 4)
  have hph (i : Fin 3) : V ((i.castLE (by decide : 3 ≤ 5)).castAdd 4) 0 0 =
      (propDenom (γ i) P.ε (lineMomentum (sdParamAlpha o g) (sdParamOffsets g p q)
        ((i.castLE (by decide : 3 ≤ 5)).castAdd 4) ℓ))⁻¹ := by
    fin_cases i <;> rfl
  unfold sdMatrixWord
  rw [h₃, h₄]
  change _ = C * V 0 0 0 * V 1 0 0 * V 2 0 0 * _ *
    (H 0 * V ((0 : Fin 4).natAdd 5) * H 1 * V ((1 : Fin 4).natAdd 5) *
      H 2 * V ((2 : Fin 4).natAdd 5) * H 3 * V ((3 : Fin 4).natAdd 5)).trace
  rw [he, he, he, he]
  rw [show V 0 0 0 = _ from hph 0, show V 1 0 0 = _ from hph 1,
    show V 2 0 0 = _ from hph 2]
  dsimp only [C, γ]
  simp only [sdSlotTrace, Fin.prod_univ_three]
  ring

end QED.ChainProof.SetDWard

end
