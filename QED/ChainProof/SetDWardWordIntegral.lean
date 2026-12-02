/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardLoop
public import QED.ChainProof.SetALinkIntVRot
import QED.TwoLoop.ClassIntegrableFurry

/-! # Integrability of the scalar expansion of a light-by-light matrix word -/

public section

namespace QED.ChainProof.SetDNest

open QED.ChainProof.SetALinkV
open QED.GradedProof.X0

/-- Multiply the three photon factors, two open propagators and four closed-loop factors.
An identity matrix in the fourth loop slot also gives the triangle word. -/
@[expose] noncomputable def sdMatrixWord (G : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (H : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 4) (K : ℂ)
    (V : Fin 9 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  K * V 0 0 0 * V 1 0 0 * V 2 0 0 * (G 0 * V 3 * G 1 * V 4 * G 2) α β *
    (H 0 * V 5 * H 1 * V 6 * H 2 * V 7 * H 3 * V 8).trace

private theorem sd_matrix_chain_expansion
    (A B C D E : Matrix (Fin 4) (Fin 4) ℂ) (α β : Fin 4) :
    (A * B * C * D * E) α β =
      ∑ j₄, ∑ j₃, ∑ j₂, ∑ j₁, A α j₁ * B j₁ j₂ * C j₂ j₃ * D j₃ j₄ * E j₄ β := by
  simp only [Matrix.mul_apply, Finset.sum_mul]

private theorem sd_matrix_trace_expansion
    (A B C D E F G H : Matrix (Fin 4) (Fin 4) ℂ) :
    (A * B * C * D * E * F * G * H).trace =
      ∑ j₀, ∑ j₇, ∑ j₆, ∑ j₅, ∑ j₄, ∑ j₃, ∑ j₂, ∑ j₁,
        A j₀ j₁ * B j₁ j₂ * C j₂ j₃ * D j₃ j₄ * E j₄ j₅ * F j₅ j₆ * G j₆ j₇ * H j₇ j₀ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]

private theorem sd_joint_mul_sum {ι : Type*} [Fintype ι]
    (A : (Fin 3 → Fin 4 → ℝ) → ℂ) (B : ι → (Fin 3 → Fin 4 → ℝ) → ℂ)
    (h : ∀ i, QED.TwoLoop.jointEnergyFirstIntegrable 3 (fun ℓ => A ℓ * B i ℓ)) :
    QED.TwoLoop.jointEnergyFirstIntegrable 3 (fun ℓ => A ℓ * ∑ i, B i ℓ) := by
  simp only [Finset.mul_sum]
  exact jointEnergyFirstIntegrable_sum' Finset.univ fun i _ => h i

private theorem sd_joint_sandwich_sum {ι : Type*} [Fintype ι]
    (A C : (Fin 3 → Fin 4 → ℝ) → ℂ) (B : ι → (Fin 3 → Fin 4 → ℝ) → ℂ)
    (h : ∀ i, QED.TwoLoop.jointEnergyFirstIntegrable 3 (fun ℓ => A ℓ * B i ℓ * C ℓ)) :
    QED.TwoLoop.jointEnergyFirstIntegrable 3 (fun ℓ => A ℓ * (∑ i, B i ℓ) * C ℓ) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact jointEnergyFirstIntegrable_sum' Finset.univ fun i _ => h i

/-- Expand the two matrix products and apply the three-loop scalar line criterion termwise. -/
theorem sd_joint_matrixWord (G : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
    (H : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (α β : Fin 4) (K : ℂ) {m : ℕ} (a : Fin m → Fin 3 → ℤ) (cls : Fin 9 → Fin m)
    (rows : Fin 9 → Fin 3 → ℤ)
    (hr : ∀ i, rows i = a (cls i) ∨ rows i = -a (cls i))
    (q : Fin 9 → Fin 4 → ℝ) (ms : Fin 9 → List ℝ) (d : Fin 9 → ℕ)
    (N : Fin 9 → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ)
    (hN : ∀ i r s, AffPoly (d i) (fun k => N i k r s))
    (hd : ∀ i, d i ≤ 2 * (ms i).length)
    (hc : BasisCrit a (fun c => ∑ i ∈ Finset.univ.filter (fun i => cls i = c),
      (2 * (ms i).length - d i)) 5)
    {ε : ℝ} (hε : 0 < ε) :
    QED.TwoLoop.jointEnergyFirstIntegrable 3 fun ℓ =>
      sdMatrixWord G H α β K fun i =>
        let p := rowMom3 (rows i) (q i) ℓ
        dProd ε (ms i) p • N i p := by
  let L (i : Fin 9) (ℓ : Fin 3 → Fin 4 → ℝ) (r s : Fin 4) : ℂ :=
    let p := rowMom3 (rows i) (q i) ℓ
    dProd ε (ms i) p * N i p r s
  have hc' (P : Fin 9 → Fin 4 × Fin 4) (z : ℂ) :
      QED.TwoLoop.jointEnergyFirstIntegrable 3
        (fun ℓ => z * ∏ i : Fin 9, L i ℓ (P i).1 (P i).2) := by
    have hh := jef_lines3 rows q ms d (fun i k => N i k (P i).1 (P i).2)
      (fun i => hN i (P i).1 (P i).2) hd a cls hr hc hε z
    simpa only [L, mul_comm] using hh
  change QED.TwoLoop.jointEnergyFirstIntegrable 3
    (fun ℓ => sdMatrixWord G H α β K fun i => Matrix.of (L i ℓ))
  simp only [sdMatrixWord, sd_matrix_chain_expansion, sd_matrix_trace_expansion,
    Matrix.of_apply]
  repeat (apply sd_joint_mul_sum; intro)
  repeat (apply sd_joint_sandwich_sum; intro)
  rename_i b₀ b₇ b₆ b₅ b₄ b₃ b₂ b₁ a₄ a₃ a₂ a₁
  have h := hc' ![(0, 0), (0, 0), (0, 0), (a₁, a₂), (a₃, a₄),
      (b₁, b₂), (b₃, b₄), (b₅, b₆), (b₇, b₀)]
    (K * G 0 α a₁ * G 1 a₂ a₃ * G 2 a₄ β *
      H 0 b₀ b₁ * H 1 b₂ b₃ * H 2 b₄ b₅ * H 3 b₆ b₇)
  refine (congrArg _ (funext fun ℓ => ?_)).mp h
  rw [QED.TwoLoop.FurryIntegrable.prod_univ_nine]
  simp
  ring

end QED.ChainProof.SetDNest

end
