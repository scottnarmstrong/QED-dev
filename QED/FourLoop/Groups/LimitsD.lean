/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LimitsC

/-!
# The counterterm share of the four-loop group I(d)

Group I(d) is subtracted with the level-`0` counterterms, with the level-`1` electron counterterms
that remain after the share in group I(c), and with a level-`2` photon counterterm that has its own
on-shell condition. This file defines the last two as a condition on a pair `((d₁, d₂, d_m), d₃)`.
-/

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop

/-- **The vacuum polarization with a single closed electron loop**, as a graph with two external
photons: every vertex is in the same element. So the graph is one closed loop, with all inner
photons attached to it, or a `photonCt` alone.

At order `e⁶` and with the 1PI filter this selects 53 relabelling classes (`card_quenched`). They
are the elements of the graphs `IsSetId`, cut from the open line: 15 loops of six `gauge` vertices
with two inner photons, and 38 classes with counterterms. -/
def IsQuenchedPolarization {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 0 2 κ) : Prop :=
  ∀ s t : Fin N, SamePolarizationElement C s t

/-- **The counterterm share of the sixth-order vacuum polarization with a single closed electron
loop**, for flavours that are all the electron or its Pauli–Villars regulators, as in
`electronFlavors`. The pair `τ = ((d₁, d₂, d_m), d₃)` satisfies:
* `(d₁, d₂, d_m)` is what remains of the level-`1` electron counterterms of `D` after the share `s`
  of a second-order vacuum polarization on the photon (`ThreeLoop.IsVPShareOnShell`) is taken away.
  These subtract the electron self-energies and vertices of order `e⁴` without a closed loop;
* with these electron counterterms and the level-`2` photon counterterm `d₃`, the vacuum
  polarization of order `e⁶` with a single closed electron loop satisfies the photon on-shell
  condition: for every momentum `k` with `k² = 0` all its components tend to `0` as `ε → 0+`.

The counterterm `d₃` is defined by its own on-shell condition and not as a remainder of the
level-`2` photon counterterm of `D`, because the group statements use counterterms `D` that are
renormalized through order `e⁴` only, and this says nothing about their level `2`. If `D` is
renormalized through order `e⁶`, the two definitions agree: `τ` is what the share of group I(c)
leaves of the level-`1` electron counterterms and of the level-`2` photon counterterm of `D`
(`Shares.isQuenchedVPShareOnShell_iff_rest`).

The triple of the open-line flavour is used on the loops of every flavour. This is right for the
electron and its regulators, which have the same counterterms. -/
def IsQuenchedVPShareOnShell (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (τ : (ℝ × ℝ × ℝ) × ℝ) : Prop :=
  (∃ s : ℝ × ℝ × ℝ, ThreeLoop.IsVPShareOnShell P Φ D s ∧
    τ.1 = (D.d₁ Φ.openLine 1, D.d₂ Φ.openLine 1, D.dm Φ.openLine 1) - s) ∧
  IsPhotonOnShellSelAt P Φ (withPhotonShare D τ)
    (fun C _ => IsOnePI C ∧ IsQuenchedPolarization C) 3

end QED.FourLoop

end
