module

public import QED.FourLoop.MuonTau.Statement

/-! The thirteen propositions as one conclusion. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open QED.WickModel (Params)

namespace QED.FourLoop.MuonTau

/-- Each field is the complete assertion, including its own mass intervals
and the quantifier over all competing real values. -/
structure Statements : Prop where
  Ia_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (2.264474347e-7 : ℝ) 2.264474556e-7,
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .Ia P₀ mμ B ↔ B = A
  Ia_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (8.0232e-10 : ℝ) 8.0254e-10,
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .Ia P₀ mτ B ↔ B = A
  Ia_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.199341e-12 : ℝ) 1.199660e-12,
      ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsMixed .Ia P₀ mμ mτ B ↔ B = A
  Ib_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (0.00000170415318 : ℝ) 0.00000170415334,
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .Ib P₀ mμ B ↔ B = A
  Ib_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (6.02822e-9 : ℝ) 6.02982e-9,
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .Ib P₀ mτ B ↔ B = A
  Ib_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.40972e-12 : ℝ) 1.41010e-12,
      ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsMixed .Ib P₀ mμ mτ B ↔ B = A
  IIa_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (-0.00008645051961 : ℝ) (-0.00008645051242),
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .IIa P₀ mμ B ↔ B = A
  IIa_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (-4.56716e-7 : ℝ) (-4.56600e-7),
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .IIa P₀ mτ B ↔ B = A
  IIa_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
      ∀ B : ℝ, IsMixed .IIa P₀ mμ mτ B ↔ B = 0
  IIc_muon {yμ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181) :
    ∃ A ∈ Set.Ioo (-0.00009510125070 : ℝ) (-0.00009510124343),
      ∀ (P₀ : Params) (mμ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ →
        ∀ B : ℝ, IsSingle .IIc P₀ mμ B ↔ B = A
  IIc_tau {yτ : ℝ}
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (-7.17758e-7 : ℝ) (-7.17588e-7),
      ∀ (P₀ : Params) (mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsSingle .IIc P₀ mτ B ↔ B = A
  IIc_both {yμ yτ : ℝ}
    (hμ : yμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : yτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (-1.18849e-7 : ℝ) (-1.18825e-7),
      ∀ (P₀ : Params) (mμ mτ : ℝ), P₀.e ≠ 0 → 0 < P₀.m → P₀.m / mμ = yμ → P₀.m / mτ = yτ →
        ∀ B : ℝ, IsMixed .IIc P₀ mμ mτ B ↔ B = A
  subtotal_ae {yμ yτ : ℝ}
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
              (row .Ia + row .Ib + row .IIa + row .IIc)) ↔ d = Δ

end QED.FourLoop.MuonTau

end
