/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.GradedMirrorConj
public import QED.ChainProof.SetAPauliLinkGen
public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.ThreeLoop.NoLoopRemainder
public import QED.Frozen.Graded.IsFamilyVertexLimit

/-!
# The mirror identity of the set (e) family vertex

Helper level for (HE₆) `QED.ThreeLoop.isFormFactorPair_vertexSetE_pauli_limit`; the set (e)
analogue of `QED/ChainProof/SetCMirror.lean`.

* `isOpenLineOnly_ccC`: the set (e) contractions (Se₁) are closed under charge conjugation
  `QED.ChainProof.Conj.ccC`, since `σ` and `σ⁻¹` have the same cycles.
* `chargeConj_familyVertex_setE`: the fixed-`ε` mirror identity of the set (e) family vertex at
  the level-`1` remainder (Se₂′), for all parameters, momenta, counterterm data and shares.
* `isMirrorRel_setE`: the identity passes to the `ε → 0⁺` limits (Gf₂).
-/

public section

open Complex Matrix Filter Topology
open QED.WickModel (Params Contraction IsOnePI)

namespace QED.ChainProof.SetEMirror

open QED.ChainProof.Conj QED.ChainProof.GradedMirror QED.ChainProof.CovFamily

variable {N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- **The set (e) contractions (Se₁) are closed under charge conjugation.** -/
theorem isOpenLineOnly_ccC {C : Contraction 1 1 κ} (hC : ThreeLoop.IsOpenLineOnly C) :
    ThreeLoop.IsOpenLineOnly (ccC C) := by
  intro t
  obtain ⟨v, hv, h⟩ := hC t
  exact ⟨v, hv, by rwa [ccC_fst, Equiv.Perm.sameCycle_inv]⟩

theorem isOpenLineOnly_ccC_iff (C : Contraction 1 1 κ) :
    ThreeLoop.IsOpenLineOnly (ccC C) ↔ ThreeLoop.IsOpenLineOnly C :=
  ⟨fun h => by simpa using isOpenLineOnly_ccC h, isOpenLineOnly_ccC⟩

/-- **The fixed-`ε` mirror identity of the set (e) family vertex** at the level-`1` remainder:
`C V_ε(p', p)^μᵀ C = Γ V_ε(p, p')^μ Γ`. -/
theorem chargeConj_familyVertex_setE (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : QED.Lepton.Flavors F) (D : Graded.Counterterms F) (s : ℝ × ℝ × ℝ) (p' p : Fin 4 → ℝ)
    (μ : Fin 4) :
    QED.Dirac.chargeConj *
        (Graded.familyVertex P Φ (ThreeLoop.noLoopRemainder D s)
          (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 7 p' p μ)ᵀ *
        QED.Dirac.chargeConj =
      chir * Graded.familyVertex P Φ (ThreeLoop.noLoopRemainder D s)
          (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 7 p p' μ * chir :=
  chargeConj_familyVertex P Φ _ _ (fun _ _ h => ⟨isOnePI_ccC h.1, isOpenLineOnly_ccC h.2⟩)
    (fun _ _ h => h.1) 7 p' p μ

/-- **The mirror relation of the set (e) limits** (Gf₂), at every mass shell `m`. -/
theorem isMirrorRel_setE (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : QED.Lepton.Flavors F) (D : Graded.Counterterms F) (s : ℝ × ℝ × ℝ) (m : ℝ) :
    IsMirrorRel m (fun p' p V => Graded.IsFamilyVertexLimit P Φ (ThreeLoop.noLoopRemainder D s)
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) 7 p' p V) := by
  intro p' p _ V W hV hW μ
  exact chargeConj_lim_eq_of_eventually (hV μ) (hW μ) (Eventually.of_forall fun ε =>
    chargeConj_familyVertex_setE { P with ε := ε } Φ D s p' p μ)

end QED.ChainProof.SetEMirror

end
