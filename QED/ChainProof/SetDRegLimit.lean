/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPauliValue
public import QED.Frozen.ThreeLoop.A1SixSetD
import QED.ChainProof.SetDPhotonLim

/-!
# The set (d) regulator limit from its two remaining inputs

The joint photon limit `tendsto_sdPauliFlavour` holds at every closed-loop mass `M ≥ m`.
The Pauli–Villars limit of the fixed-regulator value then follows from the value of `Ainf`
at the electron mass and its log-Lipschitz decay at large mass. Both are hypotheses here.
-/

public section

open Filter Topology
open QED.ChainProof.RegLink (RegLimitPV)

namespace QED.ChainProof.SetDPauli

/-- The set (d) regulator limit, conditional on the electron-mass value and heavy-loop decay. -/
theorem regLimitPV_sdPauliValue_of_value_of_decay {e m M₀ : ℝ} {ω : ℝ → ℝ}
    (he : e ≠ 0) (hm : 0 < m)
    (hval : Ainf (m := m) m = ThreeLoop.a1SixSetD)
    (hB : Tendsto (Ainf (m := m)) atTop (𝓝 0)) (hω : Tendsto ω atTop (𝓝 0))
    (hL : ∀ M₁ M₂ : ℝ, M₀ < M₁ → M₁ ≤ M₂ →
      |Ainf (m := m) M₂ - Ainf (m := m) M₁| ≤ ω M₁ * Real.log (M₂ / M₁)) :
    RegLimitPV ThreeLoop.a1SixSetD (sdPauliValue e m) :=
  RegDecouple.regLimitPV_pvValue_of_logLipschitz
    (fun _ hM => tendsto_sdPauliFlavour hm hM he) hval hB hω hL

end QED.ChainProof.SetDPauli
