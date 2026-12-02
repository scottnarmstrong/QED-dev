/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDCovParam

/-! # Transporting finite matrix identities through the parametric integral -/

public section

open Complex Matrix MeasureTheory MvPolynomial
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.LimitCovariance

namespace QED.ChainProof.SetDCov

variable {l n : ℕ} {L : Matrix (Fin 4) (Fin 4) ℝ}
  {S T : Matrix (Fin 4) (Fin 4) ℂ}

variable (a : Fin (n + 1) → Fin l → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ)

/-- Integrability is preserved by finite combinations of the Euclidean kernels at fixed data. -/
theorem integrable_euclNumerator_sum_cov {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin l × Fin 4) ℂ)
    (hi : ∀ i ∈ s, Integrable (fun z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a p M (P i) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    Integrable (fun z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a p M (∑ i ∈ s, P i) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  convert integrable_finsetSum s hi using 1
  funext z
  simp only [euclNumeratorKernelLoopParam, map_sum, Finset.sum_mul]

private theorem pvL_weighted_sum {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (P : ι → MvPolynomial (Fin l × Fin 4) ℂ)
    (hi : ∀ i, Integrable (fun z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a p M (P i) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    pvL a p M (∑ i, C (c i) * P i) = ∑ i, c i * pvL a p M (P i) := by
  rw [pvL_finsetSum_cov]
  · simp only [pvL_C_mul_cov]
  · intro i _
    simpa only [euclNumeratorKernelLoopParam, map_mul, eval_C, mul_assoc] using
      (hi i).const_mul (c i)

/-- A polynomial identity for two vector indices and a spin matrix passes through pvL. -/
theorem pvL_bimatrix_map_cov (hS : IsSpinLift L S T)
    (P Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → MvPolynomial (Fin l × Fin 4) ℂ)
    (hspan : ∀ y : Fin l → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0)
    (hgap : ∀ x ∈ simplexSet n, symanzikU a (simplexPoint x) ≠ 0 →
      0 < symanzikV a p M (simplexPoint x))
    (d : ℕ) (hdeg : d + 4 * l < 2 * (n + 1))
    (hP : ∀ μ ρ α β, (P μ ρ α β).totalDegree ≤ d)
    (hiP : ∀ μ ρ α β, Integrable (fun z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a (fun i => L *ᵥ p i) M (P μ ρ α β) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume))
    (hiQ : ∀ μ ρ α β, Integrable (fun z : (Fin n → ℝ) × (Fin l → Fin 4 → ℝ) =>
      euclNumeratorKernelLoopParam a p M (Q μ ρ α β) 0 z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume))
    (he : ∀ (k : Fin l → Fin 4 → ℝ) (μ ρ : Fin 4),
      S * Matrix.of (fun α β => loopParamEval (P μ ρ α β) (fun i => L *ᵥ k i)) * T =
        ∑ i, ∑ j, ((L μ i : ℂ) * (L ρ j : ℂ)) •
          Matrix.of (fun α β => loopParamEval (Q i j α β) k))
    (μ ρ : Fin 4) :
    S * Matrix.of (fun α β => pvL a (fun i => L *ᵥ p i) M (P μ ρ α β)) * T =
      ∑ i, ∑ j, ((L μ i : ℂ) * (L ρ j : ℂ)) •
        Matrix.of (fun α β => pvL a p M (Q i j α β)) := by
  ext α β
  let R (ij : Fin 4 × Fin 4) := P μ ρ ij.1 ij.2
  let U (ij : Fin 4 × Fin 4) := Q ij.1 ij.2 α β
  let c (ij : Fin 4 × Fin 4) := S α ij.1 * T ij.2 β
  let v (ij : Fin 4 × Fin 4) := (L μ ij.1 : ℂ) * (L ρ ij.2 : ℂ)
  have heval (k : Fin l → Fin 4 → ℝ) :
      loopParamEval (∑ ij, C (c ij) * R ij) (fun i => L *ᵥ k i) =
        loopParamEval (∑ ij, C (v ij) * U ij) k := by
    have hh := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A α β) (he k μ ρ)
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul] at hh
    simp only [loopParamEval, map_sum, map_mul, eval_C, Fintype.sum_prod_type, c, v, R, U]
    change (∑ i, ∑ j, (S α i * T j β) * loopParamEval (P μ ρ i j) (fun i => L *ᵥ k i)) =
      ∑ i, ∑ j, ((L μ i : ℂ) * (L ρ j : ℂ)) * loopParamEval (Q i j α β) k
    rw [← hh, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hd : (∑ ij, C (c ij) * R ij).totalDegree + 4 * l < 2 * (n + 1) := by
    refine (Nat.add_le_add_right (totalDegree_finsetSum_le fun i _ => ?_) _).trans_lt hdeg
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hP μ ρ i.1 i.2)
  have h := pvL_map_of_eval hS a p M _ _ hspan hgap hd heval
  rw [pvL_weighted_sum a _ M c R (fun ij => hiP μ ρ ij.1 ij.2),
    pvL_weighted_sum a p M v U (fun ij => hiQ ij.1 ij.2 α β)] at h
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simpa only [Fintype.sum_prod_type, c, v, R, U, mul_right_comm] using h

end QED.ChainProof.SetDCov

end
