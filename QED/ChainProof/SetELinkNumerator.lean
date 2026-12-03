/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELinkProduct
public import QED.Integration.LoopParamNumerator

/-!
# Polynomial numerators with linewise bounds

The numerator consists of one affine propagator factor and, for a line entering a
fermion counterterm, one more affine factor. Bounding the factors in their own line
momentum preserves the decay in different loop directions.
-/

public section

open Complex MvPolynomial
open QED.Integration.LoopParam

namespace QED.ChainProof.SetELink

variable {L d : ℕ}

private noncomputable def setE_affineNum (a : Fin L → ℝ)
    (u : ℂ) (w : Fin 4 → ℂ) : MvPolynomial (Fin L × Fin 4) ℂ :=
  C u + ∑ j : Fin 4, C (w j) * ∑ s, C (a s : ℂ) * X (s, j)

private theorem setE_affineNum_eval (a : Fin L → ℝ) (u : ℂ) (w : Fin 4 → ℂ)
    (q : Fin L × Fin 4 → ℂ) :
    eval q (setE_affineNum a u w) = u + ∑ j, w j * ∑ s, (a s : ℂ) * q (s, j) := by
  simp [setE_affineNum]

private theorem setE_affineNum_degree (a : Fin L → ℝ) (u : ℂ) (w : Fin 4 → ℂ) :
    (setE_affineNum a u w).totalDegree ≤ 1 := by
  unfold setE_affineNum
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans (by simp)

private theorem setE_affineNum_zero (a : Fin L → ℝ) (u : ℂ) :
    setE_affineNum a u 0 = C u := by simp [setE_affineNum]

private noncomputable def setE_affineBound (u : ℂ) (w : Fin 4 → ℂ) (K : ℝ) : ℝ :=
  ‖u‖ + (∑ j, ‖w j‖) * (K + 1)

private theorem setE_affineBound_nonneg (u : ℂ) (w : Fin 4 → ℂ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ setE_affineBound u w K := by
  unfold setE_affineBound
  exact add_nonneg (norm_nonneg _) (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (by linarith))

private theorem setE_affineNum_bound (a : Fin L → ℝ) (u : ℂ) (w : Fin 4 → ℂ)
    (q : Fin L × Fin 4 → ℂ) {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hq : ∀ j, ‖∑ s, (a s : ℂ) * q (s, j)‖ ≤ K + T) :
    ‖eval q (setE_affineNum a u w)‖ ≤ setE_affineBound u w K * (1 + T) := by
  rw [setE_affineNum_eval]
  calc
    _ ≤ ‖u‖ + ∑ j, ‖w j‖ * (K + T) := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hq j) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      unfold setE_affineBound
      have hw : 0 ≤ ∑ j, ‖w j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      nlinarith [mul_nonneg (norm_nonneg u) hT, mul_nonneg (mul_nonneg hw hK) hT]

variable {F : Type*} [Fintype F]

/-- The product numerator, with two affine factors on each fermion line. -/
noncomputable def setE_lineNumerator (a : F → Fin L → ℝ) (c : ℂ)
    (u v : F → ℂ) (w z : F → Fin 4 → ℂ) : MvPolynomial (Fin L × Fin 4) ℂ :=
  C c * ∏ f, setE_affineNum (a f) (u f) (w f) * setE_affineNum (a f) (v f) (z f)

theorem setE_lineNumerator_degree_le (a : F → Fin L → ℝ) (c : ℂ)
    (u v : F → ℂ) (w z : F → Fin 4 → ℂ) :
    (setE_lineNumerator a c u v w z).totalDegree ≤ 2 * Fintype.card F := by
  unfold setE_lineNumerator
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have h (f : F) := (totalDegree_mul (setE_affineNum (a f) (u f) (w f))
    (setE_affineNum (a f) (v f) (z f))).trans
      (add_le_add (setE_affineNum_degree _ _ _) (setE_affineNum_degree _ _ _))
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun f _ => h f)

theorem setE_lineNumerator_eval (a : F → Fin L → ℝ) (c : ℂ)
    (u v : F → ℂ) (w z : F → Fin 4 → ℂ) (q : Fin L × Fin 4 → ℂ) :
    eval q (setE_lineNumerator a c u v w z) = c *
      ∏ f, (u f + ∑ j, w f j * ∑ s, (a f s : ℂ) * q (s, j)) *
        (v f + ∑ j, z f j * ∑ s, (a f s : ℂ) * q (s, j)) := by
  simp [setE_lineNumerator, setE_affineNum_eval]

/-- A common constant times the linewise growth of the product numerator. -/
theorem exists_setE_lineNumerator_bound [DecidableEq F] (S : Finset F)
    (a : F → Fin L → ℝ) (c : ℂ) (u v : F → ℂ) (w z : F → Fin 4 → ℂ)
    (hz : ∀ f ∈ S, z f = 0) {K : ℝ} (hK : 0 ≤ K) :
    ∃ B ≥ (0 : ℝ), ∀ (q : Fin L × Fin 4 → ℂ) (x : Fin L → Fin d → ℝ),
      (∀ f j, ‖∑ s, (a f s : ℂ) * q (s, j)‖ ≤ K + ‖setE_row (a f) x‖) →
      ‖eval q (setE_lineNumerator a c u v w z)‖ ≤
        B * ∏ f, (1 + ‖setE_row (a f) x‖) ^ (if f ∈ S then 1 else 2 : ℕ) := by
  let A (f : F) := setE_affineBound (u f) (w f) K
  let D (f : F) := setE_affineBound (v f) (z f) K
  have hA (f : F) : 0 ≤ A f := setE_affineBound_nonneg _ _ hK
  have hD (f : F) : 0 ≤ D f := setE_affineBound_nonneg _ _ hK
  refine ⟨‖c‖ * ∏ f, A f * D f,
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun f _ => mul_nonneg (hA f) (hD f)), ?_⟩
  intro q x hq
  simp only [setE_lineNumerator, map_mul, eval_C, map_prod, norm_mul, norm_prod]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun f _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro f _
  let T := ‖setE_row (a f) x‖
  have ha := setE_affineNum_bound (a f) (u f) (w f) q hK (norm_nonneg _) (hq f)
  have hd := setE_affineNum_bound (a f) (v f) (z f) q hK (norm_nonneg _) (hq f)
  change ‖eval q (setE_affineNum (a f) (u f) (w f))‖ *
    ‖eval q (setE_affineNum (a f) (v f) (z f))‖ ≤
    A f * D f * (1 + T) ^ (if f ∈ S then 1 else 2 : ℕ)
  by_cases hf : f ∈ S
  · have hDz : D f = ‖v f‖ := by simp [D, setE_affineBound, hz f hf]
    rw [hz f hf, setE_affineNum_zero, eval_C, hDz, ite_eq_left hf, pow_one]
    rw [mul_right_comm (A f)]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · rw [ite_eq_right hf, sq, mul_mul_mul_comm]
    exact mul_le_mul ha hd (norm_nonneg _) (mul_nonneg (hA f) (by positivity))

end QED.ChainProof.SetELink

end
