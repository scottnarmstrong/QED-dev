/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsOnShellSelAt
public import QED.Frozen.Graded.IsChargeNormalizedSelAt
public import QED.Frozen.Graded.CountertermsWithLevel
public import QED.Frozen.WickModel.IsOnePI
public import QED.Frozen.ThreeLoop.IsSetA
public import QED.Frozen.FourLoop.IsTwoLoopVPSelfEnergy

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop.Shares

/-- **`s = (d₁, d₂, d_m)` is the share of the level-`2` electron counterterms that belongs to the
fourth-order vacuum polarization.** With the level-`2` fermion counterterms of `D` replaced by `s`
(for every flavour, `d₃⁽²⁾` kept):
* the on-shell conditions of order `e⁶`, value and slope at `p̸ = -M`, hold for the self-energy
  graphs `IsTwoLoopVPSelfEnergy` together with the tree graph;
* the charge condition of order `e⁷` at zero momentum transfer holds for the vertex graphs
  `QED.ThreeLoop.IsSetA` together with the tree graph.

The tree graph is the contraction with one vertex (`N = 1`). In a one-particle-irreducible graph
with one vertex, of order `6` or `7`, this vertex has level `2`: it is the `fermionCt` vertex with
`d₂`, `d_m`, respectively the `gaugeCt` vertex with `d₁`. The clause `∀ t, κ t ≠ .gauge` of the
three-loop definition would not do here: at order `6` it also admits the one-loop self-energy with
two level-`0` `gaugeCt` vertices.

The graphs of the family read `D` at the levels `0` and `1` only, so the conditions are affine in
`s`. -/
def IsTwoLoopVPShareOnShell (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (s : ℝ × ℝ × ℝ) : Prop :=
  Graded.IsOnShellSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2))
      (fun {N _} C _ => IsOnePI C ∧ (IsTwoLoopVPSelfEnergy C ∨ N = 1)) Φ.openLine 3 ∧
    Graded.IsChargeNormalizedSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2))
      (fun {N _} C _ => IsOnePI C ∧ (ThreeLoop.IsSetA C ∨ N = 1)) Φ.openLine 3

end QED.FourLoop.Shares

end
