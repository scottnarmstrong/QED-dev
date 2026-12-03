/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.IsOpenLineOnly
public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.TwoLoop.JointEnergyFirstIntegrable
public import QED.Frozen.TwoLoop.LineMomentum
public import QED.Frozen.TwoLoop.LoopCount
public import QED.Frozen.Graded.RegulatedAmplitude
public import QED.Frozen.Graded.GradedOrder
import QED.ChainProof.SetELinkIntegrable

/-!
# Provider for `QED.ThreeLoop.jointEnergyFirstIntegrable_setE`

Proves (HE₀) (Phase 5 set (e) and total packet, decision D-64) by the open-line
integrability theorem in `QED/ChainProof/SetELinkIntegrable.lean`. The export follows
the binder convention of decision D-13. Until sealing, only the frozen anchor may
import this module (`scripts/check_frozen_anchors.py`).
-/

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI loopCount lineMomentum₂)

namespace QED.Provider.ThreeLoop

/-- (HE₀), with implicit data binders and `by assumption` hypotheses (decision D-13). -/
theorem jointEnergyFirstIntegrable_setE {P : Params} {F : Type} [Fintype F] [DecidableEq F]
    {Φ : Lepton.Flavors F} {D : Graded.Counterterms F} {rep : F → F}
    (hε : 0 < P.ε := by assumption)
    (_hrep : ∀ f, rep (rep f) = rep f := by assumption)
    (_hPV₁ : ∀ b, rep b = b → ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f = 0 := by
      assumption)
    (_hPV₂ : ∀ b, rep b = b →
      ∑ f ∈ Finset.univ.filter (fun f => rep f = b), Φ.coeff f * Φ.mass f ^ 2 = 0 := by
      assumption)
    (_hD : ∀ f, D.d₁ f 0 = D.d₁ (rep f) 0 ∧ D.d₂ f 0 = D.d₂ (rep f) 0 ∧
      D.dm f 0 = D.dm (rep f) 0 := by assumption)
    {N : ℕ} {κ : Fin N → Wick.VertexKind} {g : Graded.Grading κ}
    (_hg : Graded.gradedOrder κ g = 7 := by assumption) {C : Contraction 1 1 κ}
    (hC₁ : IsOnePI C := by assumption) (hC : QED.ThreeLoop.IsOpenLineOnly C := by assumption)
    {pOut pIn : Fin 1 → Fin 4 → ℝ} {kIn : Fin 1 → Fin 4 → ℝ}
    (_hmom : pOut 0 = pIn 0 + kIn 0 := by assumption)
    {αOut βIn μ : Fin 1 → Fin 4} :
    QED.TwoLoop.jointEnergyFirstIntegrable (loopCount C) fun ℓ =>
      (((2 * Real.pi) ^ (4 * loopCount C) : ℝ) : ℂ)⁻¹ *
        Graded.regulatedAmplitude P Φ D C g pIn kIn (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn
          μ := by
  exact QED.ChainProof.SetELink.jointEnergyFirstIntegrable_openLine_graded P Φ D g hε hC
    hC₁.1 hC₁.2.1 pOut pIn kIn αOut βIn μ _

end QED.Provider.ThreeLoop

end
