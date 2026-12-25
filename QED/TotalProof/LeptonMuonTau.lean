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
public import QED.TotalProof.LeptonAssembly
import QED.Frozen.ThreeLoop.A1SixLRBounds
import QED.TotalProof.LeptonNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The enclosure with the muon and the tau, from bounds of the parts

The theorem (HMμτ) (decision D-72), conditional on the bound `0.5846 y² ≤ L(y) ≤ 0.6466 y²` of the
light-by-light term for mass ratios `y ≤ 1/200`. The vacuum-polarization bounds are proved in
`QED/TotalProof/LeptonNum.lean`.
-/

public section

open QED.WickModel (Params IsOnePI)

namespace QED.TotalProof

open QED.ThreeLoop

/-- (HMμτ) from a bound of the light-by-light term at small mass ratios. -/
theorem exists_isOrderSevenPauliLimit_muon_tau_of_lbl
    (hL : ∀ y : ℝ, 0 < y → y ≤ 1 / 200 →
      0.5846 * y ^ 2 ≤ lblLepton y ∧ lblLepton y ≤ 0.6466 * y ^ 2)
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
  have h := isOrderSevenPauliLimit_lepton P₀ ![mμ, mτ] he hm (fun ℓ => by
    fin_cases ℓ
    · exact mass mμ (lt_of_lt_of_le (by norm_num) hμ.1) (lt_of_le_of_lt hμ.2 (by norm_num))
    · exact mass mτ (lt_of_lt_of_le (by norm_num) hτ.1) (lt_of_le_of_lt hτ.2 (by norm_num)))
  refine ⟨_, ?_, h⟩
  have i0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have i1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [Fin.sum_univ_two, i0, i1, Finset.sum_singleton, Finset.sum_empty,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have b1 := abs_le.1 (VPNum.a2SixVac_muon _ hμ)
  have b2 := abs_le.1 (VPNum.a2SixVac_tau _ hτ)
  have b3 := hL _ (lt_of_lt_of_le (by norm_num) hμ.1) (hμ.2.trans (by norm_num))
  have b4 := hL _ (lt_of_lt_of_le (by norm_num) hτ.1) (hτ.2.trans (by norm_num))
  have l3 := pow_le_pow_left₀ (by norm_num) hμ.1 2
  have u3 := pow_le_pow_left₀ (le_trans (by norm_num) hμ.1) hμ.2 2
  have l4 := pow_le_pow_left₀ (by norm_num) hτ.1 2
  have u4 := pow_le_pow_left₀ (le_trans (by norm_num) hτ.1) hτ.2 2
  have b5 := VPNum.a3Six_muon_tau _ hμ _ hτ
  have b6 := a1SixLR_bounds
  norm_num at b1 b2 b3 b4 b5 b6 l3 u3 l4 u4 ⊢
  constructor <;>
    linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]

end QED.TotalProof

end
