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
public import QED.Frozen.VPChain.IsVPChain
public import QED.Frozen.FourLoop.IsVPChainSelfEnergy

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI)

namespace QED.FourLoop.Shares

/-- **`s = (d₁, d₂, d_m)` is the share of the level-`2` electron counterterms that belongs to the
chain of two second-order vacuum polarizations.** The conditions are those of
`IsTwoLoopVPShareOnShell` for the self-energy graphs `IsVPChainSelfEnergy 2` and the vertex graphs
`QED.VPChain.IsVPChain 2`, again together with the tree graph (`N = 1`). -/
def IsVPChainTwoShareOnShell (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (s : ℝ × ℝ × ℝ) : Prop :=
  Graded.IsOnShellSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2))
      (fun {N _} C _ => IsOnePI C ∧ (IsVPChainSelfEnergy 2 C ∨ N = 1)) Φ.openLine 3 ∧
    Graded.IsChargeNormalizedSelAt P Φ (D.withLevel 2 (fun _ => s) (D.d₃ 2))
      (fun {N _} C _ => IsOnePI C ∧ (VPChain.IsVPChain 2 C ∨ N = 1)) Φ.openLine 3

end QED.FourLoop.Shares

end
