-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import QED.Provider.Graded.IsLSZResponseMomentThroughIffVertexLepton

@[expose] public section

open QED.WickModel (Params)

namespace QED.Graded

/-- (G-L₁₁) **The LSZ amplitude and the renormalized 1PI vertex of the electron have the same
magnetic moment**, with any number of other leptons, heavier or lighter, and through every number
`L` of loops (response definitions (G-L₃) and (G-L₅); decision D-9). The photon mass, the cutoff and
all fermion masses are positive, the two regulator fermions of each lepton satisfy the Pauli–Villars
conditions, and the counterterms (for each lepton one set, shared by its regulators, and one for the
photon) are renormalized through order `e^(2L)`; that such counterterms exist is not asserted. Then
`μ` is the magnetic moment of the LSZ amplitude through `L` loops if and only if it is the magnetic
moment of the 1PI vertex through `L` loops. This contains (G-L₆), the case without other leptons,
with regulators heavier than the electron and `L ≤ 4`. -/
theorem isLSZResponseMomentThrough_iff_vertex_lepton {n : ℕ} {P : Params}
    {H : Fin n → Lepton.HeavyLepton} (hmγ : 0 < P.mγ) (hΛ : 0 < P.Λ)
    (hpos : ∀ f, 0 < (Lepton.leptonFlavors P H).mass f)
    (h0 : 1 + P.c₁ + P.c₂ = 0) (h2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    (hH0 : ∀ ℓ, 1 + (H ℓ).c₁ + (H ℓ).c₂ = 0)
    (hH2 : ∀ ℓ, (H ℓ).m ^ 2 + (H ℓ).c₁ * (H ℓ).M₁ ^ 2 + (H ℓ).c₂ * (H ℓ).M₂ ^ 2 = 0)
    {L : ℕ} {D : Counterterms (Fin 3 ⊕ Fin n × Fin 3)}
    (hD : IsRenormalizedThrough P (Lepton.leptonFlavors P H) D leptonRep L) {μ : ℝ} :
    IsLSZResponseMomentThrough P (Lepton.leptonFlavors P H) D L μ ↔
      IsVertexResponseMomentThrough P (Lepton.leptonFlavors P H) D L μ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.Graded.isLSZResponseMomentThrough_iff_vertex_lepton
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.Graded

end
-- FROZEN_ANCHOR_SUFFIX_END
