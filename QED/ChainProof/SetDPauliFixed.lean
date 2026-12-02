/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.RegLink
public import QED.ChainProof.SetAPauliLinkGen

import QED.ChainProof.SetDPauliMirror

/-!
# Assembly of the fixed-regulator set (d) link

The analytic inputs are existence and covariance of the prescription limits and convergence
of the canonical Pauli projection. Charge conjugation gives the mirror relation.
-/

@[expose] public section

open Complex Matrix Filter Topology
open QED.WickModel

namespace QED.ChainProof.SetDPauli

open RegLink CovFamily QED.Dirac QED.TwoLoop.LimitCovariance

/-- The order-seven prescription limit for the set (d) selection. -/
abbrev setDVertexLimit (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) :=
  Graded.IsFamilyVertexLimit P Φ D (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7

/-- Existence and covariance of the set (d) limits give the covariant family. -/
theorem covFamily_setDVertexLimit (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (hm : 0 < P.m)
    (hL : ∀ p' p, IsPairQ P.m p' p → ∃ V, setDVertexLimit P Φ D p' p V)
    (hC : ∀ (L : Matrix (Fin 4) (Fin 4) ℝ) (S T : Matrix (Fin 4) (Fin 4) ℂ),
      IsSpinLift L S T → ∀ p' p, IsPairQ P.m p' p → 0 < (L *ᵥ p') 0 → 0 < (L *ᵥ p) 0 →
      ∀ V W, setDVertexLimit P Φ D p' p V → setDVertexLimit P Φ D (L *ᵥ p') (L *ᵥ p) W →
      ∀ μ, S * W μ * T = vecAct L V μ) :
    CovFamily P.m (setDVertexLimit P Φ D) where
  pos := hm
  exists' := hL
  unique := by
    intro p' p _ V W hV hW
    funext μ
    ext i j
    exact tendsto_nhds_unique (hV μ i j) (hW μ i j)
  cov := hC

/-- Charge conjugation passes to the prescription limits at the two swapped pairs. -/
theorem isMirrorRel_setDVertexLimit (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) :
    IsMirrorRel P.m (setDVertexLimit P Φ D) := by
  intro p' p _ V W hV hW μ
  exact chargeConj_lim_eq_of_eventually (hV μ) (hW μ) (Eventually.of_forall fun ε =>
    chargeConj_familyVertex_setD { P with ε := ε } Φ D p' p μ)

/-- The fixed-regulator link from the covariant prescription limits and the Pauli limit. -/
theorem fixedLink_setD_of_tendsto (P₀ : Params) (he : P₀.e ≠ 0)
    (a : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ M₁ M₂ c₁ c₂ mγ Λ : ℝ, P₀.m < M₁ → P₀.m < M₂ → 1 + c₁ + c₂ = 0 →
      P₀.m ^ 2 + c₁ * M₁ ^ 2 + c₂ * M₂ ^ 2 = 0 → 0 < mγ → 0 < Λ → mγ < Λ → mγ < 2 * P₀.m →
      ∀ D : Graded.Counterterms (Fin 3 ⊕ Fin 0 × Fin 3),
        Graded.IsRenormalizedThrough (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D Graded.leptonRep 2 →
        let Lim := setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
          (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D
        CovFamily P₀.m Lim ∧
          Tendsto (pauliAtCanonical Lim P₀.e P₀.m) (𝓝[>] 0)
            (𝓝 (((P₀.e : ℂ) ^ 6 * (a mγ Λ M₁ M₂ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)))) :
    FixedLink (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) P₀ a := by
  intro M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD η hη
  obtain ⟨H, hb⟩ := h M₁ M₂ c₁ c₂ mγ Λ hM₁ hM₂ hPV₁ hPV₂ hmγ hΛ hmΛ hm2 D hD
  have hM := isMirrorRel_setDVertexLimit (regParams P₀ M₁ M₂ c₁ c₂ mγ Λ)
    (regFlavors P₀ M₁ M₂ c₁ c₂ mγ Λ) D
  obtain ⟨q₀, hq₀, hq⟩ := H.formFactor_pauli_of_tendsto
    (fun _ _ hpq _ hV => H.isMirrorSymmetric_of_mirrorRel hM hpq hV) he hb η hη
  have heC : (P₀.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnorm : 64 * (Real.pi : ℂ) ^ 6 *
      (((P₀.e : ℂ) ^ 6 * (a mγ Λ M₁ M₂ : ℂ)) / (64 * (Real.pi : ℂ) ^ 6)) /
        (P₀.e : ℂ) ^ 6 = (a mγ Λ M₁ M₂ : ℂ) := by
    field_simp
  refine ⟨q₀, hq₀, fun p' p hp' hp hp'₀ hp₀ hpos hsmall => ?_⟩
  have hpq : IsPairQ P₀.m p' p := ⟨hp', hp, hp'₀, hp₀, hpos⟩
  refine ⟨H.exists' p' p hpq, fun V hV => ?_⟩
  simpa only [hnorm] using hq p' p hpq hsmall V hV

end QED.ChainProof.SetDPauli

end
