/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDefs

/-!
# The facts about the numerator of f3c used by the domination estimate

The domination estimate uses only which monomials occur in the numerator. `CNumFacts N` lists the
conditions. They are stated for `N = cNum` and for its mirror image `cNumSwap cNum`, so that the
estimate in the second sector is the estimate in the first one for the mirror numerator.

The variables are `s₁, s₂, s₃, c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃, d`. For a corner `(μ, ν)` the second
loop momentum is replaced by `k₂ + μ k₁ + ν k₃`; `cCorner μ ν` writes the covariances in the
covariances of the new momenta. The means are not changed.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3c

open MvPolynomial

/-- The leading part of the numerator at the block `P`; its value is `cMeanP` for the block. -/
noncomputable def cLeadP : MvPolynomial (Fin 10) ℤ :=
  16 * (X 9 - 1) * (X 9 - 2) ^ 2 * (X 9 + 2) * (X 9 + 4) * (X 0 * ((X 9 - 2) * X 0 - 2)) *
    (cGTable.map fun r => cDim r.2.2.2 * (X 6 ^ r.1 * X 7 ^ r.2.1 * X 8 ^ r.2.2.1)).sum

/-- The covariances in the momenta `k₁, k₂ + μ k₁ + ν k₃, k₃`. -/
noncomputable def cCorner (μ ν : ℤ) : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  aeval ![X 0, X 1, X 2, X 3, X 4 - C μ * X 3 - C ν * X 5, X 5,
    X 6 - 2 * C μ * X 4 - 2 * C ν * X 7 + C (μ ^ 2) * X 3 + 2 * C (μ * ν) * X 5 + C (ν ^ 2) * X 8,
    X 7 - C μ * X 5 - C ν * X 8, X 8, X 9]

/-- The reflection of the numerator: the momenta `k₁` and `k₃` are exchanged. -/
noncomputable def cNumSwap : MvPolynomial (Fin 10) ℤ →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  rename ![2, 1, 0, 8, 7, 5, 6, 4, 3, 9]

/-- Bounds for the powers of the three diagonal covariances at a corner. -/
structure CDiag (μ ν : ℤ) (N : MvPolynomial (Fin 10) ℤ) : Prop where
  diag₁ : ∀ m ∈ (cCorner μ ν N).support, m 3 ≤ if μ = 0 then 4 else 3
  diag₂ : ∀ m ∈ (cCorner μ ν N).support, m 6 ≤ 4
  diag₃ : ∀ m ∈ (cCorner μ ν N).support, m 8 ≤ if ν = 0 then 4 else 3

/-- **The facts about the numerator.** -/
structure CNumFacts (N : MvPolynomial (Fin 10) ℤ) : Prop where
  /-- The total degree in the covariances is at most `6`. -/
  deg : ∀ m ∈ N.support, m 3 + m 4 + m 5 + m 6 + m 7 + m 8 ≤ 6
  /-- The part of degree `6` in the covariances of the block `P` is the leading part. -/
  lead : ∀ m ∈ (N - cLeadP).support, m 6 + m 7 + m 8 ≤ 5
  /-- Bounds for the diagonal powers at the four corners. -/
  diag : ∀ μ ∈ ({0, 1} : Set ℤ), ∀ ν ∈ ({0, 1} : Set ℤ), CDiag μ ν N
  /-- Every monomial contains a variable of the momentum `k₁`. -/
  one : ∀ m ∈ N.support, 1 ≤ m 0 + m 3 + m 4 + m 5
  /-- The order in the loop momenta is at least `5`. -/
  soft : ∀ m ∈ N.support, 5 ≤ m 0 + m 1 + m 2 + 2 * (m 3 + m 4 + m 5 + m 6 + m 7 + m 8)

end QED.ThreeLoopE.SetEF3c
