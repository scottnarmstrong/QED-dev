/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.Interfaces
public import QED.FourLoop.PowerCounting.FlowPhysical

/-!
# The spectral representation of one photon two-point graph

`GraphSpectrumStatement` says that every one-particle irreducible photon two-point graph of order
`e⁶` with at least two vertices, with the flavours on its closed loops summed, has a spectral
representation for `0 < ε ≤ 1`. It is proved as `graphSpectrumStatement` in
`QED.FourLoop.SetOneC.SpectrumPolarization`.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.Graded
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion (Current HasSpectrum)

namespace QED.FourLoop.DressedLoop

noncomputable section

/-- The value of one photon two-point graph, as a function of `ε` and of the photon momentum. The
flavours on the closed loops are summed. The fermion sign is not included. -/
def graphCurrent (X : Params) (E : Ct) {N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 0 2 κ) (g : Grading κ) : Current := fun ε k μ ν =>
  Graded.contractionValue { X with ε } (flavors X) E C g ![] ![] ![k, -k] ![] ![] ![μ, ν]

/-- **The spectral representation of one graph**, for any counterterm data that agree on the
flavours of each closed loop. This is proved as `graphSpectrumStatement`. -/
def GraphSpectrumStatement : Prop :=
  ∀ (X : Params) (E : Ct) {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ)
    (g : Grading κ), Physical X → IsOnePI C → 2 ≤ N → gradedOrder κ g = 6 →
      PowerCounting.Shared (flavors X) E g C → HasSpectrum X 1 (graphCurrent X E C g)

end

end QED.FourLoop.DressedLoop

end
