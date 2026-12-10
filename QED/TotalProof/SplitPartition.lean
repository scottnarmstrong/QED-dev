/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.TotalProof.ShapeStmt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Partitions of selected graded contractions

A disjoint partition at a fixed graded order splits the family vertex into two summands.
-/

public section

open QED.WickModel (Params Contraction)

namespace QED.TotalProof

/-- A disjoint partition of the order-`K` selection gives a sum of two family vertices. -/
theorem familyVertex_add_of_partition (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Graded.Counterterms F) (Sel Sel₁ Sel₂ : Selection) (K : ℕ)
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Graded.Grading κ),
      Graded.gradedOrder κ g = K → ((Sel C g ↔ Sel₁ C g ∨ Sel₂ C g) ∧ ¬ (Sel₁ C g ∧ Sel₂ C g)))
    (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    Graded.familyVertex P Φ D Sel K p' p μ =
      Graded.familyVertex P Φ D Sel₁ K p' p μ + Graded.familyVertex P Φ D Sel₂ K p' p μ := by
  classical
  ext i j
  simp only [Graded.familyVertex, Matrix.add_apply, Matrix.of_apply, ← mul_add]
  congr 1
  unfold Graded.selectedPart
  simp only [← mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun N _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g hg => ?_
  have hK : Graded.gradedOrder κ g = K := (Finset.mem_filter.mp hg).2
  have hfilter : Finset.univ.filter (fun C => Sel C g) =
      Finset.univ.filter (fun C => Sel₁ C g) ∪ Finset.univ.filter (fun C => Sel₂ C g) := by
    ext C
    simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using (h C g hK).1
  rw [hfilter, Finset.sum_union]
  exact Finset.disjoint_left.mpr fun C h₁ h₂ =>
    (h C g hK).2 ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩

end QED.TotalProof

end
