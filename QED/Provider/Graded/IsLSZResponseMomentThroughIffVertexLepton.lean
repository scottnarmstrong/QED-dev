/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLSZResponseMomentThrough
public import QED.Frozen.Graded.IsRenormalizedThrough
public import QED.Frozen.Graded.IsVertexResponseMomentThrough
public import QED.Frozen.Graded.LeptonRep
public import QED.Frozen.Lepton.LeptonFlavors
public import QED.GradedProof.LeptonFamilies.MuonTau

/-!
# Provider for `QED.Graded.isLSZResponseMomentThrough_iff_vertex_lepton`

Proves the frozen theorem `QED.Graded.isLSZResponseMomentThrough_iff_vertex_lepton` as
`QED.Provider.Graded.isLSZResponseMomentThrough_iff_vertex_lepton`, with the binder convention of
decision D-13, from `QED.LeptonFamilies.isLSZResponseMomentThrough_iff_vertex_lepton`.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.Graded

namespace QED.Provider.Graded

/-- (G-L₁₁), with implicit data binders and `by assumption` hypotheses (decision D-13). -/
theorem isLSZResponseMomentThrough_iff_vertex_lepton {n : ℕ} {P : Params}
    {H : Fin n → Lepton.HeavyLepton} (hmγ : 0 < P.mγ := by assumption)
    (hΛ : 0 < P.Λ := by assumption)
    (hpos : ∀ f, 0 < (Lepton.leptonFlavors P H).mass f := by assumption)
    (h0 : 1 + P.c₁ + P.c₂ = 0 := by assumption)
    (h2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0 := by assumption)
    (hH0 : ∀ ℓ, 1 + (H ℓ).c₁ + (H ℓ).c₂ = 0 := by assumption)
    (hH2 : ∀ ℓ, (H ℓ).m ^ 2 + (H ℓ).c₁ * (H ℓ).M₁ ^ 2 + (H ℓ).c₂ * (H ℓ).M₂ ^ 2 = 0 :=
      by assumption)
    {L : ℕ} {D : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}
    (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep L := by assumption)
    {μ : ℝ} :
    IsLSZResponseMomentThrough P (Lepton.leptonFlavors P H) D L μ ↔
      IsVertexResponseMomentThrough P (Lepton.leptonFlavors P H) D L μ :=
  LeptonFamilies.isLSZResponseMomentThrough_iff_vertex_lepton hmγ hΛ hpos h0 h2 hH0 hH2 hD

end QED.Provider.Graded

end
