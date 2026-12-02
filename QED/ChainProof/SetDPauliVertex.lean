/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDLinkSum
public import QED.Frozen.Graded.FamilyVertex

import QED.GradedProof.VP2WeightsRelabel

/-!
# The set (d) family vertex as a sum over six photon orderings

The relabelings counted by `QED/ChainProof/SetDLinkSum.lean` cancel the factorial
in the family vertex. Each representative has one closed fermion loop.
-/

@[expose] public section

open Complex

namespace QED.ChainProof.SetDPauli

open QED.WickModel QED.TwoLoop.Relabel QED.ChainProof.SetDLink

/-- At each vertex count the factorial cancels against the relabelings. -/
theorem familyVertex_setD_eq_reps (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ QED.ThreeLoop.IsSetD C) 7 p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ N ∈ Finset.range (7 + 1),
        ((repsSD N).map fun R => ((fermionSign R.rep : ℤ) : ℂ) *
          Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p)
            (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)).sum := by
  ext α β
  simp only [Graded.familyVertex, Graded.selectedPart, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun N _ => ?_
  have hmom : ∑ i : Fin 1, (fun _ => p') i =
      ∑ i : Fin 1, (fun _ => p) i + ∑ j : Fin 1, (fun _ => p' - p) j := by
    simp
  have key := sum_setD (N := N) (instF := fun _ => inferInstance)
    (instCF := fun _ => inferInstance) (instCE := fun _ => Classical.decEq _)
    (instG := fun _ => Classical.decPred _) (instC := fun _ => Classical.decPred _)
    (fun C g => Graded.contractionValue P Φ D C g (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => α) (fun _ => β) (fun _ => μ))
    (fun π hκ C g hC => QED.GradedProof.VP2.contractionValue_relabelK P Φ D π hκ hC g hmom _ _ _)
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  rw [show (N.factorial : ℂ)⁻¹ * _ = (N.factorial : ℂ)⁻¹ * ((N.factorial : ℂ) *
      ∑ i : Fin (repsSD N).length, ((fermionSign ((repsSD N).get i).rep : ℤ) : ℂ) *
        Graded.contractionValue P Φ D ((repsSD N).get i).rep ((repsSD N).get i).grad
          (fun _ => p') (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β)
          (fun _ => μ)) from congrArg _ (by convert key), ← mul_assoc, inv_mul_cancel₀ hN,
    one_mul]
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (repsSD N) fun R => ((fermionSign R.rep : ℤ) : ℂ) *
    Graded.contractionValue P Φ D R.rep R.grad (fun _ => p') (fun _ => p) (fun _ => p' - p)
      (fun _ => α) (fun _ => β) (fun _ => μ)

/-- Each of the six photon orderings has fermion sign minus one. -/
theorem fermionSign_repSD : ∀ i : Fin 6, fermionSign (repSD i) = (-1 : ℤ) := by
  decide +kernel

/-- Only the six representatives at seven vertices contribute. -/
theorem familyVertex_setD_eq_classes (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D (fun C _ => IsOnePI C ∧ QED.ThreeLoop.IsSetD C) 7 p' p μ =
      Matrix.of fun α β => (1 / I) * ∑ i : Fin 6,
        ((fermionSign (repSD i) : ℤ) : ℂ) *
          Graded.contractionValue P Φ D (repSD i) 0 (fun _ => p')
            (fun _ => p) (fun _ => p' - p) (fun _ => α) (fun _ => β) (fun _ => μ)
 := by
  rw [familyVertex_setD_eq_reps]
  ext α β
  simp only [Matrix.of_apply]
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, repsSD, List.map_nil,
    List.sum_nil, zero_add, List.map_map]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl

end QED.ChainProof.SetDPauli

end
