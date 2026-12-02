/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardWordIntegral
import QED.TwoLoop.ClassIntegrableFurry

/-! # Spin indices of the factorized set (d) terms -/

public section

open QED.ChainProof.SetDNest

namespace QED.ChainProof.SetDWard

abbrev SdOpenSpin := Fin 4 × Fin 4 × Fin 4 × Fin 4

abbrev SdClosedSpin := Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Spin row/column pair of each propagator in the nine-line word. -/
@[expose] def sdParamSpinPairs (a : SdOpenSpin) (b : SdClosedSpin) : Fin 9 → Fin 4 × Fin 4 :=
  let (a₄, a₃, a₂, a₁) := a
  let (b₀, b₇, b₆, b₅, b₄, b₃, b₂, b₁) := b
  ![(0, 0), (0, 0), (0, 0), (a₁, a₂), (a₃, a₄), (b₁, b₂), (b₃, b₄), (b₅, b₆), (b₇, b₀)]

/-- Spin coefficient from the undifferentiated gamma matrices. -/
@[expose] noncomputable def sdParamSpinCoeff (G : Fin 3 → SetDSpinMatrix)
    (H : Fin 4 → SetDSpinMatrix) (α β : Fin 4) (a : SdOpenSpin) (b : SdClosedSpin) : ℂ :=
  let (a₄, a₃, a₂, a₁) := a
  let (b₀, b₇, b₆, b₅, b₄, b₃, b₂, b₁) := b
  G 0 α a₁ * G 1 a₂ a₃ * G 2 a₄ β * H 0 b₀ b₁ * H 1 b₂ b₃ * H 2 b₄ b₅ * H 3 b₆ b₇

private theorem sd_matrix_chain_for_spins
    (A B C D E : SetDSpinMatrix) (α β : Fin 4) :
    (A * B * C * D * E) α β =
      ∑ j₄, ∑ j₃, ∑ j₂, ∑ j₁, A α j₁ * B j₁ j₂ * C j₂ j₃ * D j₃ j₄ * E j₄ β := by
  simp only [Matrix.mul_apply, Finset.sum_mul]

private theorem sd_matrix_trace_for_spins (A B C D E F G H : SetDSpinMatrix) :
    (A * B * C * D * E * F * G * H).trace =
      ∑ j₀, ∑ j₇, ∑ j₆, ∑ j₅, ∑ j₄, ∑ j₃, ∑ j₂, ∑ j₁,
        A j₀ j₁ * B j₁ j₂ * C j₂ j₃ * D j₃ j₄ * E j₄ j₅ * F j₅ j₆ * G j₆ j₇ * H j₇ j₀ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]

/-- Expand the spin products in a form that permits separate parametric treatment of each word. -/
theorem sd_matrixWord_eq_sumSpin (G : Fin 3 → SetDSpinMatrix) (H : Fin 4 → SetDSpinMatrix)
    (α β : Fin 4) (K : ℂ) (V : Fin 9 → SetDSpinMatrix) :
    sdMatrixWord G H α β K V =
      ∑ a : SdOpenSpin, ∑ b : SdClosedSpin, (K * sdParamSpinCoeff G H α β a b) *
        ∏ i : Fin 9, V i (sdParamSpinPairs a b i).1 (sdParamSpinPairs a b i).2 := by
  let O : SdOpenSpin → ℂ := fun (a₄, a₃, a₂, a₁) =>
    G 0 α a₁ * V 3 a₁ a₂ * G 1 a₂ a₃ * V 4 a₃ a₄ * G 2 a₄ β
  let T : SdClosedSpin → ℂ := fun (b₀, b₇, b₆, b₅, b₄, b₃, b₂, b₁) =>
    H 0 b₀ b₁ * V 5 b₁ b₂ * H 1 b₂ b₃ * V 6 b₃ b₄ *
      H 2 b₄ b₅ * V 7 b₅ b₆ * H 3 b₆ b₇ * V 8 b₇ b₀
  let D := K * V 0 0 0 * V 1 0 0 * V 2 0 0
  have hO : (G 0 * V 3 * G 1 * V 4 * G 2) α β = ∑ a, O a := by
    rw [sd_matrix_chain_for_spins]
    simp only [Fintype.sum_prod_type, O]
  have hT : (H 0 * V 5 * H 1 * V 6 * H 2 * V 7 * H 3 * V 8).trace = ∑ b, T b := by
    rw [sd_matrix_trace_for_spins]
    simp only [Fintype.sum_prod_type, T]
  have he (a : SdOpenSpin) (b : SdClosedSpin) :
      K * sdParamSpinCoeff G H α β a b *
          (∏ i : Fin 9, V i (sdParamSpinPairs a b i).1 (sdParamSpinPairs a b i).2) =
        D * O a * T b := by
    rcases a with ⟨a₄, a₃, a₂, a₁⟩
    rcases b with ⟨b₀, b₇, b₆, b₅, b₄, b₃, b₂, b₁⟩
    rw [QED.TwoLoop.FurryIntegrable.prod_univ_nine]
    change K * (G 0 α a₁ * G 1 a₂ a₃ * G 2 a₄ β * H 0 b₀ b₁ * H 1 b₂ b₃ *
      H 2 b₄ b₅ * H 3 b₆ b₇) *
        (V 0 0 0 * V 1 0 0 * V 2 0 0 * V 3 a₁ a₂ * V 4 a₃ a₄ *
          V 5 b₁ b₂ * V 6 b₃ b₄ * V 7 b₅ b₆ * V 8 b₇ b₀) =
      D * O (a₄, a₃, a₂, a₁) * T (b₀, b₇, b₆, b₅, b₄, b₃, b₂, b₁)
    dsimp only [D, O, T]
    ring
  simp only [sdMatrixWord, hO, hT, he, ← Finset.mul_sum, ← Finset.sum_mul, D]

end QED.ChainProof.SetDWard

end
