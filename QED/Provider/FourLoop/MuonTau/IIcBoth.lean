/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsMixed
public import QED.FourLoop.MuonTau.Final

/-!
# Provider for `QED.FourLoop.MuonTau.IIc_both`

The statement is a part of `QED.FourLoop.MuonTau.statements`. The binders follow decision D-13.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.FourLoop.MuonTau

namespace QED.Provider.FourLoop.MuonTau

/-- Proof of the frozen theorem `QED.FourLoop.MuonTau.IIc_both`. -/
theorem IIc_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181 := by assumption)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604 := by assumption) :
    ∃ A ∈ Set.Ioo (-1.18849e-7 : ℝ) (-1.18825e-7),
      ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsMixed .IIc P₀ mμ mτ B ↔ B = A :=
  statements.IIc_both hμ hτ

end QED.Provider.FourLoop.MuonTau

end
