-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.WickModel.IsOnePI
public import QED.Provider.ThreeLoop.ExistsOrderSevenPauliLimitLepton

@[expose] public section

open QED.WickModel (Params IsOnePI)

namespace QED.ThreeLoop

/-- (HM₆) **The sixth-order coefficient of the electron with heavy leptons.** There is one function
`L` of the mass ratio such that for every charge `e ≠ 0`, every electron mass `m > 0` and any number
of heavier leptons:
* the light-by-light diagrams (Sd₁) have the coefficient `A₁⁽⁶⁾(d) + ∑_ℓ L(m/m_ℓ)`, so `L` is the
  light-by-light term of one heavy lepton;
* all 1PI diagrams together have the coefficient `A₁⁽⁶⁾ + ∑_ℓ (A₂⁽⁶⁾(m/m_ℓ, vac) + L(m/m_ℓ)) +
  ∑_{ℓ < ℓ'} A₃⁽⁶⁾(m/m_ℓ, m/m_ℓ')`, with (Mu₄) and (Mu₅).
The two parts determine `L`, and with it the vacuum-polarization term, on `(0, 1)`. No size of `L`
is stated. -/
theorem exists_isOrderSevenPauliLimit_lepton :
    ∃ L : ℝ → ℝ, ∀ (n : ℕ) (P₀ : Params) (mH : Fin n → ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      (∀ ℓ, P₀.m < mH ℓ) →
      IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ IsSetD C)
          (a1SixSetD + ∑ ℓ, L (P₀.m / mH ℓ)) ∧
        IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C)
          (a1SixLR + ∑ ℓ, (a2SixVac (P₀.m / mH ℓ) + L (P₀.m / mH ℓ)) +
            ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, a3Six (P₀.m / mH ℓ) (P₀.m / mH ℓ')) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.ThreeLoop.exists_isOrderSevenPauliLimit_lepton
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.ThreeLoop

end
-- FROZEN_ANCHOR_SUFFIX_END
