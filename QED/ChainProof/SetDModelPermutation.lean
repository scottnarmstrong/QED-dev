/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelMerge
import QED.Integration.SimplexMerge

/-! # Permuting the line labels of a model word -/

public section

open MeasureTheory Matrix Complex
open QED.Integration.Feynman
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDModel

private theorem barycentricKernel_comp_perm {L m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) (n : ℕ)
    (z : Fin (m + 1) → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    sdModelBarycentricKernel (α ∘ σ) (p ∘ σ) (M ∘ σ) P n z ℓ =
      sdModelBarycentricKernel α p M P n (z ∘ σ.symm) ℓ := by
  let w := z ∘ σ.symm
  let a := α ∘ σ
  let b := p ∘ σ
  let c := M ∘ σ
  have hsum (f : (Fin L → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ) :
      (∑ j, z j * f (a j) (b j) (c j)) = ∑ j, w j * f (α j) (p j) (M j) :=
    Fintype.sum_equiv σ _ _ fun j => by
      simp only [w, a, b, c, Function.comp_apply, Equiv.symm_apply_apply]
  have hA : symanzikMatrix a z = symanzikMatrix α w := by
    ext s t
    simpa only [symanzikMatrix, of_apply, mul_assoc] using hsum (fun aj _ _ => aj s * aj t)
  have hB (s : Fin L) (μ : Fin 4) : symanzikVector a b z s μ = symanzikVector α p w s μ := by
    simpa only [symanzikVector, mul_assoc] using hsum (fun aj bj _ => aj s * bj μ)
  have hE (μ : Fin 4) : coefVec a z (fun j => b j μ) = coefVec α w (fun j => p j μ) := by
    funext s
    exact hB s μ
  have hS : sdModelBarycentricShift a b z = sdModelBarycentricShift α p w := by
    unfold sdModelBarycentricShift energyShift spatialShift
    simp only [hA, hE]
  have hV : symanzikV a b c z = symanzikV α p M w := by
    unfold symanzikV
    rw [hsum (fun _ pj mj => mj ^ 2 + QED.Minkowski.dot pj pj), hA]
    have hv (s : Fin L) : symanzikVector a b z s = symanzikVector α p w s :=
      funext (hB s)
    simp only [hv]
  change sdModelBarycentricKernel a b c P n z ℓ = sdModelBarycentricKernel α p M P n w ℓ
  rw [sdModelBarycentricKernel, sdModelBarycentricKernel, hS, hA, hV]

/-- Relabelling the original propagators preserves the zero-regulator parametric value. -/
theorem sdModel_pvL_comp_perm {L m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (α : Fin (m + 1) → Fin L → ℝ) (p : Fin (m + 1) → Fin 4 → ℝ)
    (M : Fin (m + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) :
    pvL (α ∘ σ) (p ∘ σ) (M ∘ σ) P = pvL α p M P := by
  unfold pvL
  congr 1
  let f (z : Fin (m + 1) → ℝ) := I ^ L * ∫ ℓ, sdModelBarycentricKernel α p M P (m + 1) z ℓ
  have hk (a : Fin (m + 1) → Fin L → ℝ) (q : Fin (m + 1) → Fin 4 → ℝ)
      (B : Fin (m + 1) → ℝ) (x : Fin m → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
      euclNumeratorKernelLoopParam a q B P 0 x ℓ =
        sdModelBarycentricKernel a q B P (m + 1) (simplexPoint x) ℓ := by
    simp only [euclNumeratorKernelLoopParam, loopParamShift, sdModelBarycentricKernel,
      sdModelBarycentricShift, Complex.ofReal_zero, zero_mul, sub_zero]
  simp only [hk, barycentricKernel_comp_perm]
  exact QED.Integration.SimplexMerge.integral_simplex_comp_perm σ.symm f

end QED.ChainProof.SetDModel
