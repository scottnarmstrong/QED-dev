/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Results.GroupLimitD
public import QED.FourLoop.SetOneC.Interfaces

/-!
# Group I(d): the nested form

The propositions `...Statement` below are proved in `QED.FourLoop.SetOneD.Reduced`, as
`nestedVertexStatement` and `spectrumStatement`. They say that group I(d) is, for all small `ε > 0`,
the one-loop vertex whose photon carries the vacuum polarization of order `e⁶` with a single closed
loop, of the electron or of one of its two Pauli-Villars copies, and that this polarization has a
spectral representation for `0 < ε ≤ 1`.

Proved here, at `ε > 0`: for counterterms renormalized through order `e⁶`, the polarizations of the
groups I(c) and I(d) add up to the whole vacuum polarization of order `e⁶`
(`dressedPolarization_add_quenchedPolarization`).
-/

@[expose] public section

open Filter Topology QED.WickModel QED.OrderNine QED.Graded
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion (Current HasSpectrum)

namespace QED.FourLoop

noncomputable section

/-- **The amplitude `Y` is the one-loop vertex whose photon carries the polarization `Pol`**: for
admissible regulators, counterterms renormalized through order `e⁴` and momenta on the mass shell,
both are equal for all small `ε > 0`. -/
def IsNestedVertex (Y : Amplitude) (Pol : Params → Ct → Current) : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → ∀ p' p, ChainProof.IsPairQ X.m p' p →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Y X D p' p ε =
      ChainPilot.Dispersion.vertex X (ChainPilot.Dispersion.dressed X (Pol X D)) p' p ε

/-- For group I(c) this is the statement `DressedLoop.NestedVertexStatement`. -/
theorem isNestedVertex_dressed : IsNestedVertex dressedVertex DressedLoop.dressedPolarization ↔
    DressedLoop.NestedVertexStatement := Iff.rfl

namespace QuenchedLoop

/-- **The polarization with a single closed electron loop and its counterterms**, at fixed `ε`: the
graphs of the photon condition in `IsQuenchedVPShareOnShell`, at the counterterm share. The loop is
summed over the electron and its two Pauli-Villars copies. -/
def quenchedPolarization (X : Params) (D : Ct) : Current := fun ε k =>
  vacuumPolarizationSelPart { X with ε } (flavors X) (withPhotonShare D (quenchedShare X D))
    (fun C _ => IsOnePI C ∧ IsQuenchedPolarization C) 3 k

/-- **The nested form of group I(d)**, as a statement: for all small `ε > 0`, group I(d) at its
counterterm share is the one-loop vertex whose photon carries the polarization with a single closed
electron loop. It is proved as `nestedVertexStatement` in Reduced.lean. -/
def NestedVertexStatement : Prop := IsNestedVertex quenchedVertex quenchedPolarization

/-- **The spectral representation**, as a statement: the polarization with a single closed electron
loop has a spectral representation for `0 < ε ≤ 1`. It is proved as `spectrumStatement` in
Reduced.lean. -/
def SpectrumStatement : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → HasSpectrum X 1 (quenchedPolarization X D)

/-- **The polarizations of the groups I(c) and I(d) add up to the whole vacuum polarization of order
`e⁶`**, for admissible regulators, `ε > 0`, and counterterms renormalized through order `e⁶`. The
whole polarization on the right side also contains the two graphs with two closed loops of three
photon fields each. They are in neither of the two polarizations on the left side, and their sum is
`0` (`Shares.odd_zero`). -/
theorem dressedPolarization_add_quenchedPolarization {X : Params} {D : Ct} (hX : Physical X)
    (hD : through X D) {ε : ℝ} (hε : 0 < ε) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    DressedLoop.dressedPolarization X D ε k μ ν + quenchedPolarization X D ε k μ ν =
      vacuumPolarizationPart { X with ε } (flavors X) D 3 k μ ν := by
  have h := Shares.photon_transfer hX.toRegulated hD.lower (dressedShare X D) k μ ν hε
  rw [← eq_sub_of_add_eq' (dressedShare_add_quenchedShare hX hD)] at h
  exact h.symm

end QuenchedLoop

end

end QED.FourLoop

end
