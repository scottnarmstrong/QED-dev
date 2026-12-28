-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.Graded.IsLandeFactorThrough
public import QED.Frozen.Lepton.A2Four
public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.ThreeLoop.A1SixSetD
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.ThreeLoop.IsSetD
public import QED.Frozen.TwoLoop.A1Four
public import QED.Frozen.WickModel.IsOnePI
public import QED.Provider.Graded.ExistsLandeFactorLepton

@[expose] public section

open QED.WickModel (Params IsOnePI)

namespace QED.Graded

/-- (G-L₁₀) **The electron's g-factor through three loops with heavier leptons**, from the LSZ
amplitude (G-L₈). There is one function `L` of the mass ratio such that for every charge `e ≠ 0`,
every electron mass `m > 0` and any number of heavier leptons:
* the light-by-light diagrams (Sd₁) have the coefficient `A₁⁽⁶⁾(d) + ∑_ℓ L(m/m_ℓ)`, as in (HM₆), so
  `L` is the light-by-light term of one heavier lepton; this determines `L` on `(0, 1)`;
* `g` through three loops is `2 (1 + α/(2π) + (α/π)² A⁽⁴⁾ + (α/π)³ A⁽⁶⁾)` with `α = e²/(4π)`,
  `A⁽⁴⁾ = A₁⁽⁴⁾ + ∑_ℓ A₂⁽⁴⁾(m/m_ℓ)` and `A⁽⁶⁾` the coefficient of (HM₆),
  `A₁⁽⁶⁾ + ∑_ℓ (A₂⁽⁶⁾(m/m_ℓ, vac) + L(m/m_ℓ)) + ∑_{ℓ < ℓ'} A₃⁽⁶⁾(m/m_ℓ, m/m_ℓ')`.
No size of `L` is stated. -/
theorem exists_landeFactor_lepton :
    ∃ L : ℝ → ℝ, ∀ (n : ℕ) (P₀ : Params) (mH : Fin n → ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      (∀ ℓ, P₀.m < mH ℓ) →
      ThreeLoop.IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C)
          (ThreeLoop.a1SixSetD + ∑ ℓ, L (P₀.m / mH ℓ)) ∧
        IsLandeFactorThrough P₀ mH 3 (2 * (1 + P₀.e ^ 2 / (8 * Real.pi ^ 2) +
          P₀.e ^ 4 / (16 * Real.pi ^ 4) * (TwoLoop.a1Four + ∑ ℓ, Lepton.a2Four (P₀.m / mH ℓ)) +
          P₀.e ^ 6 / (64 * Real.pi ^ 6) * (ThreeLoop.a1SixLR +
            ∑ ℓ, (ThreeLoop.a2SixVac (P₀.m / mH ℓ) + L (P₀.m / mH ℓ)) +
            ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, ThreeLoop.a3Six (P₀.m / mH ℓ) (P₀.m / mH ℓ')))) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact QED.Provider.Graded.exists_landeFactor_lepton
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end QED.Graded

end
-- FROZEN_ANCHOR_SUFFIX_END
