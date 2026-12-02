/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamRows

/-! # Repeating a line preserves the Symanzik remainder at merged weights -/

public section

open Matrix
open QED.Integration.LoopParam

namespace QED.ChainProof.SetDWard

/-- Add the repeated line's weight to its original line. -/
@[expose] def sdParamMergedWeights (z : Fin 10 → ℝ) (j : Fin 4) (i : Fin 9) : ℝ :=
  z i.castSucc + if i = j.natAdd 5 then z (Fin.last 9) else 0

theorem sd_paramMergedWeights_nonneg (z : Fin 10 → ℝ) (j : Fin 4) (hz : ∀ i, 0 ≤ z i)
    (i : Fin 9) : 0 ≤ sdParamMergedWeights z j i := by
  unfold sdParamMergedWeights
  exact add_nonneg (hz _) (by split <;> simp [hz])

theorem sd_paramMergedWeights_sum (z : Fin 10 → ℝ) (j : Fin 4) :
    ∑ i, sdParamMergedWeights z j i = ∑ i, z i := by
  simp only [sdParamMergedWeights, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← Fin.sum_univ_castSucc]

private theorem sd_paramRepeatedWeightedSum (z : Fin 10 → ℝ) (j : Fin 4)
    (f : Fin 9 → ℝ) :
    (∑ i, z i * sdParamRepeat f j i) = ∑ i, sdParamMergedWeights z j i * f i := by
  rw [Fin.sum_univ_castSucc]
  simp only [sdParamRepeat, Fin.snoc_castSucc, Fin.snoc_last, sdParamMergedWeights, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sd_paramRepeat_weightedSum {F : Type*} (z : Fin 10 → ℝ) (j : Fin 4)
    (f : Fin 9 → F) (Φ : F → ℝ) :
    (∑ i, z i * Φ (sdParamRepeat f j i)) =
      ∑ i, sdParamMergedWeights z j i * Φ (f i) := by
  change _ = ∑ i, sdParamMergedWeights z j i * (Φ ∘ f) i
  rw [← sd_paramRepeatedWeightedSum z j (Φ ∘ f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  induction i using Fin.lastCases <;> simp only [sdParamRepeat, Fin.snoc_last,
    Fin.snoc_castSucc, Function.comp_apply]

private theorem sd_paramRepeat_pair {F G : Type*} (f : Fin 9 → F) (g : Fin 9 → G)
    (j : Fin 4) (i : Fin 10) :
    (sdParamRepeat f j i, sdParamRepeat g j i) = sdParamRepeat (fun i => (f i, g i)) j i := by
  induction i using Fin.lastCases <;> simp only [sdParamRepeat, Fin.snoc_last,
    Fin.snoc_castSucc]

theorem sd_paramRepeat_matrix (a : Fin 9 → Fin 3 → ℝ) (z : Fin 10 → ℝ) (j : Fin 4) :
    symanzikMatrix (sdParamRepeat a j) z = symanzikMatrix a (sdParamMergedWeights z j) := by
  ext s t
  change (∑ i, z i * sdParamRepeat a j i s * sdParamRepeat a j i t) =
    ∑ i, sdParamMergedWeights z j i * a i s * a i t
  simpa only [← mul_assoc] using sd_paramRepeat_weightedSum z j a (fun x => x s * x t)

theorem sd_paramRepeat_U (a : Fin 9 → Fin 3 → ℝ) (z : Fin 10 → ℝ) (j : Fin 4) :
    symanzikU (sdParamRepeat a j) z = symanzikU a (sdParamMergedWeights z j) := by
  simp only [symanzikU, sd_paramRepeat_matrix]

private theorem sd_paramRepeat_vector (a : Fin 9 → Fin 3 → ℝ) (p : Fin 9 → Fin 4 → ℝ)
    (z : Fin 10 → ℝ) (j : Fin 4) :
    symanzikVector (sdParamRepeat a j) (sdParamRepeat p j) z =
      symanzikVector a p (sdParamMergedWeights z j) := by
  funext s μ
  have he (i : Fin 10) : sdParamRepeat a j i s * sdParamRepeat p j i μ =
      (sdParamRepeat (fun i => (a i, p i)) j i).1 s *
        (sdParamRepeat (fun i => (a i, p i)) j i).2 μ := by
    rw [← sd_paramRepeat_pair]
  simp only [symanzikVector, mul_assoc, he]
  exact sd_paramRepeat_weightedSum z j (fun i => (a i, p i))
    (fun x => x.1 s * x.2 μ)

theorem sd_paramRepeat_V (a : Fin 9 → Fin 3 → ℝ) (p : Fin 9 → Fin 4 → ℝ)
    (M : Fin 9 → ℝ) (z : Fin 10 → ℝ) (j : Fin 4) :
    symanzikV (sdParamRepeat a j) (sdParamRepeat p j) (sdParamRepeat M j) z =
      symanzikV a p M (sdParamMergedWeights z j) := by
  simp only [symanzikV, sd_paramRepeat_matrix, sd_paramRepeat_vector]
  congr 1
  have hp (i : Fin 10) : (sdParamRepeat M j i, sdParamRepeat p j i) =
      sdParamRepeat (fun i => (M i, p i)) j i := sd_paramRepeat_pair M p j i
  have he (i : Fin 10) :
      sdParamRepeat M j i ^ 2 + Minkowski.dot (sdParamRepeat p j i) (sdParamRepeat p j i) =
      (sdParamRepeat (fun i => (M i, p i)) j i).1 ^ 2 +
        Minkowski.dot (sdParamRepeat (fun i => (M i, p i)) j i).2
          (sdParamRepeat (fun i => (M i, p i)) j i).2 := by rw [← hp]
  simp only [he]
  exact sd_paramRepeat_weightedSum z j (fun i => (M i, p i))
    (fun x => x.1 ^ 2 + Minkowski.dot x.2 x.2)

end QED.ChainProof.SetDWard

end
