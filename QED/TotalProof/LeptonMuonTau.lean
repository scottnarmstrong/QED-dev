/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Frozen.ThreeLoop.A1SixLR
public import QED.Frozen.ThreeLoop.A2SixVac
public import QED.Frozen.ThreeLoop.A3Six
public import QED.Frozen.ThreeLoop.IsOrderSevenPauliLimit
public import QED.Frozen.WickModel.IsOnePI
import QED.Frozen.ThreeLoop.A1SixLRBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The enclosure with the muon and the tau, from bounds of the parts

The step from (HM₆) to (HMμτ) (decision D-72), conditional on numerical bounds for the
vacuum-polarization and light-by-light terms at the two mass ratios. The tolerances use
`7.8 × 10⁻⁷` of the `9.8 × 10⁻⁷` that the interval allows.
-/

public section

open QED.WickModel (Params IsOnePI)

namespace QED.TotalProof

open QED.ThreeLoop

/-- (HMμτ) from (HM₆) and the five numerical bounds. -/
theorem exists_isOrderSevenPauliLimit_muon_tau_of_bounds (L : ℝ → ℝ)
    (hL : ∀ (n : ℕ) (P₀ : Params) (mH : Fin n → ℝ), P₀.e ≠ 0 → 0 < P₀.m →
      (∀ ℓ, P₀.m < mH ℓ) →
      IsOrderSevenPauliLimit P₀ mH (fun C _ => IsOnePI C)
        (a1SixLR + ∑ ℓ, (a2SixVac (P₀.m / mH ℓ) + L (P₀.m / mH ℓ)) +
          ∑ ℓ, ∑ ℓ' ∈ Finset.Ioi ℓ, a3Six (P₀.m / mH ℓ) (P₀.m / mH ℓ')))
    (hvμ : ∀ y ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181, |a2SixVac y + 2.17684e-5| ≤ 1.0e-7)
    (hvτ : ∀ y ∈ Set.Icc (0.000287566 : ℝ) 0.000287604, |a2SixVac y + 1.1672e-7| ≤ 3e-8)
    (hlμ : ∀ y ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181, |L y - 1.4394e-5| ≤ 5e-7)
    (hlτ : ∀ y ∈ Set.Icc (0.000287566 : ℝ) 0.000287604, |L y| ≤ 1.5e-7)
    (h3 : ∀ y ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181,
      ∀ z ∈ Set.Icc (0.000287566 : ℝ) 0.000287604, 0 ≤ a3Six y z ∧ a3Six y z ≤ 1e-9)
    (P₀ : Params) (mμ mτ : ℝ) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hμ : P₀.m / mμ ∈ Set.Icc (0.00483633159 : ℝ) 0.00483633181)
    (hτ : P₀.m / mτ ∈ Set.Icc (0.000287566 : ℝ) 0.000287604) :
    ∃ A ∈ Set.Ioo (1.181233 : ℝ) 1.181235, IsOrderSevenPauliLimit P₀ ![mμ, mτ]
      (fun C _ => IsOnePI C) A := by
  have mass : ∀ M : ℝ, 0 < P₀.m / M → P₀.m / M < 1 → P₀.m < M := fun M h0 h1 => by
    have hM : 0 < M := by
      by_contra h
      exact absurd h0 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 h)))
    exact (div_lt_one hM).1 h1
  have h := hL 2 P₀ ![mμ, mτ] he hm (fun ℓ => by
    fin_cases ℓ
    · exact mass mμ (lt_of_lt_of_le (by norm_num) hμ.1) (lt_of_le_of_lt hμ.2 (by norm_num))
    · exact mass mτ (lt_of_lt_of_le (by norm_num) hτ.1) (lt_of_le_of_lt hτ.2 (by norm_num)))
  refine ⟨_, ?_, h⟩
  have i0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have i1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [Fin.sum_univ_two, i0, i1, Finset.sum_singleton, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have b1 := abs_le.1 (hvμ _ hμ)
  have b2 := abs_le.1 (hvτ _ hτ)
  have b3 := abs_le.1 (hlμ _ hμ)
  have b4 := abs_le.1 (hlτ _ hτ)
  have b5 := h3 _ hμ _ hτ
  have b6 := a1SixLR_bounds
  norm_num at b1 b2 b3 b4 b5 b6 ⊢
  constructor <;>
    linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]

end QED.TotalProof

end
