/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.SpectrumGraph
public import QED.FourLoop.SetOneC.SpectrumSelected

/-!
# The spectral representation of the dressed polarization

* `graphSpectrumStatement`: every one-particle irreducible photon graph of order `e ^ 6` with at
  least two vertices has a spectral representation for `0 < ε ≤ 1`.
* `spectrumStatement`: so does the dressed polarization with its counterterms.
* `irreducible_spectrum`: the same for every selection of one-particle irreducible graphs of order
  `e ^ 6`, at any share of the photon counterterm.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.Graded
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion (HasSpectrum floor)

namespace QED.FourLoop.DressedLoop

noncomputable section

/-- The electron and its Pauli-Villars copies are at least as heavy as the least mass. -/
theorem floor_le_mass {X : Params} (hX : Regulated X) (f) :
    floor X ≤ (flavors X).mass f :=
  (min_le_left _ _).trans (QED.GradedProof.RPi4.le_leptonFlavors_mass X noHeavy hX.h₁ hX.h₂
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) f)

/-- **The spectral representation of one graph.** -/
theorem graphSpectrumStatement : GraphSpectrumStatement := by
  intro X E N κ C g hX hc hN ho hd
  exact Spectrum.graph_spectrum (flavors X) E g (lt_min hX.hm (lt_min hX.hγ hX.hΛ))
    (PowerCounting.moments hX.ha hX.hb) (floor_le_mass hX.toRegulated) hc hN hd ho.le

/-- **The dressed polarization has a spectral representation for `0 < ε ≤ 1`.** -/
theorem spectrumStatement : SpectrumStatement := spectrumStatement_of_graph graphSpectrumStatement

/-- **Every selection of one-particle irreducible photon graphs of order `e ^ 6` has a spectral
representation for `0 < ε ≤ 1`**, at any share of the photon counterterm. -/
theorem irreducible_spectrum {X : Params} (hX : Physical X) {D : Ct} (hD : lower X D)
    (σ : (ℝ × ℝ × ℝ) × ℝ) (Sel : Shares.Selection 0 2)
    (hS : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ) (g : Grading κ),
      Sel C g → IsOnePI C) :
    HasSpectrum X 1 fun ε =>
      vacuumPolarizationSelPart { X with ε } (flavors X) (withPhotonShare D σ) Sel 3 :=
  hasSpectrum_share graphSpectrumStatement hX hD σ Sel hS

end

end QED.FourLoop.DressedLoop

end
