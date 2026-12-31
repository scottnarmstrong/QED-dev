-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.FourLoop.MuonTau.IsSingle
public import QED.Frozen.FourLoop.MuonTau.IsMixed
public import QED.Provider.FourLoop.MuonTau.SubtotalAe

@[expose] public section

open QED.WickModel (Params)

namespace QED.FourLoop.MuonTau

/-- **Muon and tau loops in the groups I(a), I(b), II(a) and II(c): their part of `a_e`.** For the
measured mass ratios `yμ = m/m_μ`, `yτ = m/m_τ` and every inverse coupling `aInv` in the interval
of CODATA 2022, there is one number `Δ` between `-5.266460e-15` and `-5.266450e-15` with the
following property, for all charges `e ≠ 0` and all positive masses with these ratios. Take for
each of the four groups the coefficients of the diagrams with a muon loop and no tau loop, with a
tau loop and no muon loop, and with both. Loops of electrons are allowed in all three. By the
twelve theorems for the groups these coefficients exist and are unique. Their sum times
`(1 / (aInv π))⁴`, which is `(α/π)⁴` for `α = 1/aInv`, is `Δ`. The number `aInv` is independent of
the charge `e` of the model, because the coefficients do not depend on `e`. -/
theorem subtotal_ae {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∀ aInv ∈ Set.Icc (137.035999156 : ℝ) 137.035999198,
      ∃ Δ ∈ Set.Ioo (-5.266460e-15 : ℝ) (-5.266450e-15),
        ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
          ∀ d : ℝ, (∃ μOnly τOnly both : Family → ℝ,
            (∀ G, IsSingle G P₀ mμ (μOnly G) ∧ IsSingle G P₀ mτ (τOnly G) ∧
              IsMixed G P₀ mμ mτ (both G)) ∧
            let row := fun G => μOnly G + τOnly G + both G
            d = (1 / (aInv * Real.pi)) ^ 4 *
              (row .Ia + row .Ib + row .IIa + row .IIc)) ↔ d = Δ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.FourLoop.MuonTau.subtotal_ae
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.FourLoop.MuonTau

end
-- FROZEN_ANCHOR_SUFFIX_END
