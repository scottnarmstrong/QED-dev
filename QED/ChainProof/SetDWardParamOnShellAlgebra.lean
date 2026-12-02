/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamAlgebra
import QED.Integration.SymanzikPositivity

/-! # On-shell invariant splitting of the second Symanzik remainder -/

public section

open Matrix
open QED.Integration.LoopParam
open QED.Integration.TwoLoop (dot_smul_add_smul_smul_add_smul)

namespace QED.ChainProof.SetDWard

private theorem sd_symanzikVector_split {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (u v : Fin (n + 1) → ℝ) (P K : Fin 4 → ℝ) (z : Fin (n + 1) → ℝ) (s : Fin L) :
    symanzikVector a (fun i => u i • P + v i • K) z s =
      coefVec a z u s • P + coefVec a z v s • K := by
  funext μ
  simp only [symanzikVector, coefVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Two orthogonal external four-vectors give separate scalar remainders. -/
theorem sd_symanzikV_split {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (M z u v : Fin (n + 1) → ℝ) {P K : Fin 4 → ℝ} (hPK : Minkowski.dot P K = 0) :
    symanzikV a (fun i => u i • P + v i • K) M z =
      ∑ i, z i * M i ^ 2 + Minkowski.dot P P * remainder a z u +
        Minkowski.dot K K * remainder a z v := by
  let A := symanzikMatrix a z
  let U := coefVec a z u
  let W := coefVec a z v
  have hsum : ∑ i, z i * (M i ^ 2 +
      Minkowski.dot (u i • P + v i • K) (u i • P + v i • K)) =
      ∑ i, z i * M i ^ 2 + Minkowski.dot P P * ∑ i, z i * u i ^ 2 +
        Minkowski.dot K K * ∑ i, z i * v i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot_smul_add_smul_smul_add_smul, hPK]
    ring
  have hinv (y : Fin L → ℝ) : (∑ s, ∑ t, A⁻¹ s t * (y s * y t)) =
      y ⬝ᵥ A⁻¹ *ᵥ y := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  have hin : (∑ s, ∑ t, A⁻¹ s t *
      Minkowski.dot (U s • P + W s • K) (U t • P + W t • K)) =
      Minkowski.dot P P * (U ⬝ᵥ A⁻¹ *ᵥ U) + Minkowski.dot K K * (W ⬝ᵥ A⁻¹ *ᵥ W) := by
    rw [← hinv, ← hinv]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [dot_smul_add_smul_smul_add_smul, hPK]
    ring
  dsimp only [A, U, W] at hin
  rw [symanzikV, hsum]
  simp only [sd_symanzikVector_split, hin, remainder]
  ring

/-- For equal shell masses the average momentum is orthogonal to half the momentum transfer. -/
theorem sd_pair_average_dot_halfDiff (m : ℝ) (p' p : Fin 4 → ℝ)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2) :
    Minkowski.dot ((1 / 2 : ℝ) • (p' + p)) ((1 / 2 : ℝ) • (p' - p)) = 0 := by
  have he : Minkowski.dot ((1 / 2 : ℝ) • (p' + p)) ((1 / 2 : ℝ) • (p' - p)) =
      (Minkowski.dot p' p' - Minkowski.dot p p) / 4 := by
    simp only [Minkowski.dot_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, hp', hp]
  ring

/-- The two squared invariants add to the common squared shell momentum. -/
theorem sd_pair_average_sq_add_halfDiff_sq (m : ℝ) (p' p : Fin 4 → ℝ)
    (hp' : Minkowski.dot p' p' = -m ^ 2) (hp : Minkowski.dot p p = -m ^ 2) :
    Minkowski.dot ((1 / 2 : ℝ) • (p' + p)) ((1 / 2 : ℝ) • (p' + p)) +
      Minkowski.dot ((1 / 2 : ℝ) • (p' - p)) ((1 / 2 : ℝ) • (p' - p)) = -m ^ 2 := by
  have he : Minkowski.dot ((1 / 2 : ℝ) • (p' + p)) ((1 / 2 : ℝ) • (p' + p)) +
      Minkowski.dot ((1 / 2 : ℝ) • (p' - p)) ((1 / 2 : ℝ) • (p' - p)) =
      (Minkowski.dot p' p' + Minkowski.dot p p) / 2 := by
    simp only [Minkowski.dot_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, hp', hp]
  ring

end QED.ChainProof.SetDWard

end
