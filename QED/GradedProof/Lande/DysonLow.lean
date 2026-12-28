/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.X1CPeelVFinal

/-!
# The Dyson decompositions of orders `e` and `e³`

The peels of (X₁), piece C, hold at the orders `K ∈ {1, 3, 5}`; `peelV_dysonFive` unwinds them at
order `5`. Here they are unwound at orders `1` and `3`:

* order `1`: the connected three-point function is `i` times the tree vertex;
* order `3`: it is `i` times the vertex of order `3` plus the one-loop photon leg on the tree plus
  the one-loop electron legs on the tree.
-/

@[expose] public section

open Finset
open QED.WickModel (Params Contraction IsOnePI)
open QED.Graded
open Complex

namespace QED.GradedProof.Lande

open QED.GradedProof.X1C

/-- The order-`K` connected three-point function as a matrix in the spinor indices. -/
noncomputable def connMatrixAt (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (K : ℕ) (r' r : Fin 4 → ℝ) (μ : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β => connectedPart P Φ D 1 1 K ![r'] ![r] ![r' - r] ![α] ![β] ![μ]

/-- **Unwinding the three peels at orders `1` and `3`.** -/
theorem unwind_low (G H J V : ℕ → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (X Y : ℕ → Matrix (Fin 4) (Fin 4) ℂ) (Q : ℕ → Fin 4 → Fin 4 → ℂ)
    (hX : ∀ K ≤ 5, K ≠ 2 → K ≠ 4 → X K = 0) (hY : ∀ K ≤ 5, K ≠ 2 → K ≠ 4 → Y K = 0)
    (hQ : ∀ K ≤ 5, K ≠ 2 → K ≠ 4 → Q K = 0)
    (hG : ∀ K ∈ ({1, 3} : Finset ℕ), ∀ μ,
      G K μ = H K μ + ∑ p ∈ antidiagonal K, G p.1 μ * X p.2)
    (hH : ∀ K ∈ ({1, 3} : Finset ℕ), ∀ μ,
      H K μ = J K μ + ∑ p ∈ antidiagonal K, Y p.2 * H p.1 μ)
    (hJ : ∀ K ∈ ({1, 3} : Finset ℕ), ∀ μ,
      J K μ = V K μ + ∑ p ∈ antidiagonal K, ∑ ν, Q p.2 ν μ • J p.1 ν) (μ : Fin 4) :
    G 1 μ = V 1 μ ∧
      G 3 μ = V 3 μ + ∑ ν, Q 2 ν μ • V 1 ν + Y 2 * V 1 μ + V 1 μ * X 2 := by
  have X0 := hX 0 (by norm_num) (by norm_num) (by norm_num)
  have X1 := hX 1 (by norm_num) (by norm_num) (by norm_num)
  have X3 := hX 3 (by norm_num) (by norm_num) (by norm_num)
  have Y0 := hY 0 (by norm_num) (by norm_num) (by norm_num)
  have Y1 := hY 1 (by norm_num) (by norm_num) (by norm_num)
  have Y3 := hY 3 (by norm_num) (by norm_num) (by norm_num)
  have Q0 := hQ 0 (by norm_num) (by norm_num) (by norm_num)
  have Q1 := hQ 1 (by norm_num) (by norm_num) (by norm_num)
  have Q3 := hQ 3 (by norm_num) (by norm_num) (by norm_num)
  have J1 : ∀ μ, J 1 μ = V 1 μ := fun μ => by
    rw [hJ 1 (by simp) μ, countDyson_sum_antidiagonal_one]
    simp [Q0, Q1]
  have J3 : J 3 μ = V 3 μ + ∑ ν, Q 2 ν μ • V 1 ν := by
    rw [hJ 3 (by simp) μ, countDyson_sum_antidiagonal_three]
    simp [Q0, Q1, Q3, J1]
  have H1 : H 1 μ = V 1 μ := by
    rw [hH 1 (by simp) μ, countDyson_sum_antidiagonal_one]
    simp [Y0, Y1, J1]
  have H3 : H 3 μ = J 3 μ + Y 2 * V 1 μ := by
    rw [hH 3 (by simp) μ, countDyson_sum_antidiagonal_three]
    simp [Y0, Y1, Y3, H1]
  have G1 : G 1 μ = V 1 μ := by
    rw [hG 1 (by simp) μ, countDyson_sum_antidiagonal_one]
    simp [X0, X1, H1]
  refine ⟨G1, ?_⟩
  rw [hG 3 (by simp) μ, countDyson_sum_antidiagonal_three]
  simp [X0, X1, X3, G1, H3, J3]

variable {P : Params} {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F}
  {D : Counterterms F} {rep : F → F} {m₀ : ℝ}

/-- **The Dyson decompositions of orders `1` and `3`** at the regulators of `P`. -/
theorem dyson_low (H : T9Hyps P Φ D rep m₀) (r' r : Fin 4 → ℝ) (μ : Fin 4) :
    connMatrixAt P Φ D 1 r' r μ = I • vertexPart P Φ D Φ.openLine 0 r' r μ ∧
    connMatrixAt P Φ D 3 r' r μ = I • (vertexPart P Φ D Φ.openLine 1 r' r μ +
      ∑ ν, photonLeg P Φ D 1 (r' - r) ν μ • vertexPart P Φ D Φ.openLine 0 r' r ν +
      outLeg P Φ D 1 r' * vertexPart P Φ D Φ.openLine 0 r' r μ +
      vertexPart P Φ D Φ.openLine 0 r' r μ * inLeg P Φ D 1 r) := by
  have hK : ∀ K ∈ ({1, 3} : Finset ℕ), K ≤ 5 := by
    intro K hK
    simp only [mem_insert, mem_singleton] at hK
    omega
  set SelG : CountSel 1 1 := peelSelG
  set RedIn : CountSel 1 1 := peelRedIn
  set RedOut : CountSel 1 1 := peelRedOut
  set RedP : CountSel 1 1 := peelRedP
  have hU := unwind_low
    (fun K μ => countDysonSel P Φ D SelG r' r K μ)
    (fun K μ => countDysonSel P Φ D (fun C g => SelG C g ∧ ¬ RedIn C g) r' r K μ)
    (fun K μ => countDysonSel P Φ D (fun C g => (SelG C g ∧ ¬ RedIn C g) ∧ ¬ RedOut C g) r' r K μ)
    (fun K μ => countDysonSel P Φ D (fun C _ => IsOnePI C) r' r K μ)
    (countDysonX P Φ D r) (countDysonY P Φ D r') (countDysonQ P Φ D (r' - r))
    (fun K hK h2 h4 => countDysonX_eq_zero P Φ D r hK h2 h4)
    (fun K hK h2 h4 => countDysonY_eq_zero P Φ D r' hK h2 h4)
    (fun K hK h2 h4 => countDysonQ_eq_zero P Φ D (r' - r) hK h2 h4)
    (fun K hK5 μ => countDyson_matIn P Φ D SelG (fun C g => SelG C g ∧ ¬ RedIn C g) r' r K
      (fun αOut βIn μ => selectedPart_peelIn_t9 H SelG RedIn peel_hG K (hK K hK5)
        (fun κ g hg => peel_hmemI κ g (hg ▸ hK K hK5))
        (fun κ g hg => peel_hinjI κ g (hg ▸ hK K hK5))
        (fun κ g hg => peel_hsurjI κ g (hg ▸ hK K hK5)) (add_sub_cancel r r').symm αOut βIn μ) μ)
    (fun K hK5 μ => countDyson_matOut P Φ D (fun C g => SelG C g ∧ ¬ RedIn C g)
      (fun C g => (SelG C g ∧ ¬ RedIn C g) ∧ ¬ RedOut C g) r' r K
      (fun αOut βIn μ => selectedPart_peelOut_t9 H (fun C g => SelG C g ∧ ¬ RedIn C g) RedOut
        (fun C g h => peel_hG C g h.1) K (hK K hK5)
        (fun κ g hg => peelOut_hmemO κ g (hg ▸ hK K hK5))
        (fun κ g hg => peelOut_hinjO κ g (hg ▸ hK K hK5))
        (fun κ g hg => peelOut_hsurjO κ g (hg ▸ hK K hK5)) (add_sub_cancel r r').symm
        αOut βIn μ) μ)
    (fun K hK5 μ => by
      have hV : countDysonSel P Φ D
          (fun C g => ((SelG C g ∧ ¬ RedIn C g) ∧ ¬ RedOut C g) ∧ ¬ RedP C g) r' r K μ =
          countDysonSel P Φ D (fun C _ => IsOnePI C) r' r K μ := by
        ext α β
        exact countDyson_selectedPart_congr P Φ D
          (fun C g => ((SelG C g ∧ ¬ RedIn C g) ∧ ¬ RedOut C g) ∧ ¬ RedP C g)
          (fun C _ => IsOnePI C) K (fun C g hg => peelV_hV C g (hg ▸ hK K hK5)) _ _ _ _ _ _
      rw [← hV]
      exact countDyson_matP P Φ D (fun C g => (SelG C g ∧ ¬ RedIn C g) ∧ ¬ RedOut C g)
        (fun C g => ((SelG C g ∧ ¬ RedIn C g) ∧ ¬ RedOut C g) ∧ ¬ RedP C g) r' r K
        (fun αOut βIn μ => selectedPart_peelP_t9 H
          (fun C g => (SelG C g ∧ ¬ RedIn C g) ∧ ¬ RedOut C g) RedP
          (fun C g h => peel_hG C g h.1.1) K (hK K hK5)
          (fun κ g hg => peelP_hmemP κ g (hg ▸ hK K hK5))
          (fun κ g hg => peelP_hinjP κ g (hg ▸ hK K hK5))
          (fun κ g hg => peelP_hsurjP κ g (hg ▸ hK K hK5)) (add_sub_cancel r r').symm
          αOut βIn μ) μ) μ
  have hL : ∀ K, connMatrixAt P Φ D K r' r μ = countDysonSel P Φ D SelG r' r K μ := fun K => by
    ext α β
    exact peelTad_connectedPart P Φ D 1 K ![r'] ![r] ![r' - r] (by simp) ![α] ![β] ![μ]
  have hVi : ∀ b ν, countDysonSel P Φ D (fun C _ => IsOnePI C) r' r (2 * b + 1) ν =
      I • vertexPart P Φ D Φ.openLine b r' r ν := fun b ν => by
    rw [countDyson_vertexPart, smul_smul, mul_one_div_cancel I_ne_zero, one_smul]
  have h1 : ∀ ν, countDysonSel P Φ D (fun C _ => IsOnePI C) r' r 1 ν =
      I • vertexPart P Φ D Φ.openLine 0 r' r ν := hVi 0
  have h3 : ∀ ν, countDysonSel P Φ D (fun C _ => IsOnePI C) r' r 3 ν =
      I • vertexPart P Φ D Φ.openLine 1 r' r ν := hVi 1
  refine ⟨by rw [hL, hU.1, h1], ?_⟩
  rw [hL, hU.2, h3]
  simp only [h1, countDyson_photonLeg, countDyson_outLeg, countDyson_inLeg, countDysonPLeg,
    countDysonLeg, smul_add, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  congr 3
  exact sum_congr rfl fun ν _ => smul_comm _ _ _

end QED.GradedProof.Lande

end
