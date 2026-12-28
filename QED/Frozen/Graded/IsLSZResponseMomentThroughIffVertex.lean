-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import QED.Provider.Graded.IsLSZResponseMomentThroughIffVertex

@[expose] public section

open QED.WickModel (Params)

namespace QED.Graded

/-- (G-L₆) **The LSZ amplitude and the renormalized 1PI vertex have the same magnetic moment**,
through every number `L ≤ 4` of loops (response definitions (G-L₃) and (G-L₅); decision D-9). Let
the electron theory of mass `m > 0`, without heavy leptons, be regulated by `m_γ > 0`, `Λ > 0` and
two regulator fermions heavier than the electron that satisfy the Pauli–Villars conditions, and let
the counterterms be renormalized through order `e^(2L)`. Then `μ` is the magnetic moment of the LSZ
amplitude through `L` loops if and only if it is the magnetic moment of the 1PI vertex through `L`
loops.

The connected graphs that are not 1PI contain a self-energy insertion on an external electron line
(their sum vanishes on shell), a vacuum-polarization insertion on the external photon line (their
sum contributes `o(q)`), or a tadpole (each has the value `0`). -/
theorem isLSZResponseMomentThrough_iff_vertex (P : Params) (hm : 0 < P.m) (hmγ : 0 < P.mγ)
    (hΛ : 0 < P.Λ) (hM₁ : P.m < P.M₁) (hM₂ : P.m < P.M₂) (h0 : 1 + P.c₁ + P.c₂ = 0)
    (h2 : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0) (L : ℕ) (hL : L ≤ 4)
    (D : Counterterms (Fin 3 ⊕ Fin 0 × Fin 3))
    (hD : IsRenormalizedThrough P (FourLoop.electronFlavors P) D leptonRep L) (μ : ℝ) :
    IsLSZResponseMomentThrough P (FourLoop.electronFlavors P) D L μ ↔
      IsVertexResponseMomentThrough P (FourLoop.electronFlavors P) D L μ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.Graded.isLSZResponseMomentThrough_iff_vertex
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.Graded

end
-- FROZEN_ANCHOR_SUFFIX_END
