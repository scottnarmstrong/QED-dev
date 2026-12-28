/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.ElectronFlavors
public import QED.Frozen.Graded.IsLSZResponseMomentThrough
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.IsVertexResponseMomentThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.GradedProof.Lande.LszVertexLeFour

/-!
# Provider for `QED.Graded.isLSZResponseMomentThrough_iff_vertex`

Proves the frozen theorem `QED.Graded.isLSZResponseMomentThrough_iff_vertex` as
`QED.Provider.Graded.isLSZResponseMomentThrough_iff_vertex`, with the binder convention of decision
D-13, from `QED.GradedProof.Lande.isLSZResponseMomentThrough_iff_vertex_of_le_four`.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.Graded

namespace QED.Provider.Graded

/-- (G-L₆), with implicit data binders and `by assumption` hypotheses (decision D-13). -/
theorem isLSZResponseMomentThrough_iff_vertex {P : Params} (hm : 0 < P.m := by assumption)
    (hmγ : 0 < P.mγ := by assumption) (hΛ : 0 < P.Λ := by assumption)
    (hM₁ : P.m < P.M₁ := by assumption) (hM₂ : P.m < P.M₂ := by assumption)
    (h0 : 1 + P.c₁ + P.c₂ = 0 := by assumption)
    (h2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0 := by assumption) {L : ℕ}
    (hL : L ≤ 4 := by assumption) {D : Counterterms (Fin 3 ⊕ Fin 0 × Fin 3)}
    (hD : IsRenormalizedThrough P (FourLoop.electronFlavors P) D leptonRep L := by assumption)
    {μ : ℝ} :
    IsLSZResponseMomentThrough P (FourLoop.electronFlavors P) D L μ ↔
      IsVertexResponseMomentThrough P (FourLoop.electronFlavors P) D L μ :=
  GradedProof.Lande.isLSZResponseMomentThrough_iff_vertex_of_le_four hm hmγ hΛ hM₁ hM₂ h0 h2 hL hD

end QED.Provider.Graded

end
