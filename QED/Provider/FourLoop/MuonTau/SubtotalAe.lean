/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsSingle
public import QED.Frozen.FourLoop.MuonTau.IsMixed
public import QED.FourLoop.MuonTau.Final

/-!
# Provider for `QED.FourLoop.MuonTau.subtotal_ae`

The statement is a part of `QED.FourLoop.MuonTau.statements`. The binders follow decision D-13.
This module must never import the frozen anchor.
-/

@[expose] public section

open QED.WickModel (Params)
open QED.FourLoop.MuonTau

namespace QED.Provider.FourLoop.MuonTau

/-- Proof of the frozen theorem `QED.FourLoop.MuonTau.subtotal_ae`. -/
theorem subtotal_ae {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181 := by assumption)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604 := by assumption) :
    ∀ aInv ∈ Set.Icc (137.035999156 : ℝ) 137.035999198,
      ∃ Δ ∈ Set.Ioo (-5.266460e-15 : ℝ) (-5.266450e-15),
        ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
          ∀ d : ℝ, (∃ μOnly τOnly both : Family → ℝ,
            (∀ G, IsSingle G P₀ mμ (μOnly G) ∧ IsSingle G P₀ mτ (τOnly G) ∧
              IsMixed G P₀ mμ mτ (both G)) ∧
            let row := fun G => μOnly G + τOnly G + both G
            d = (1 / (aInv * Real.pi)) ^ 4 *
              (row .Ia + row .Ib + row .IIa + row .IIc)) ↔ d = Δ :=
  statements.subtotal_ae hμ hτ

end QED.Provider.FourLoop.MuonTau

end
