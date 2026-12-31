/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsSingle
public import QED.FourLoop.MuonTau.Final

/-!
# Provider for `QED.FourLoop.MuonTau.IIc_tau`

The statement is a part of `QED.FourLoop.MuonTau.statements`. The binders follow decision D-13.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.FourLoop.MuonTau

namespace QED.Provider.FourLoop.MuonTau

/-- Proof of the frozen theorem `QED.FourLoop.MuonTau.IIc_tau`. -/
theorem IIc_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604 := by assumption) :
    ∃ A ∈ Set.Ioo (-7.17758e-7 : ℝ) (-7.17588e-7),
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .IIc P₀ mτ B ↔ B = A :=
  statements.IIc_tau hτ

end QED.Provider.FourLoop.MuonTau

end
