/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.EG4Bridge

/-!
# The graded chain embedding for every insertion count

Adapted from QED/ChainProof/EG4Bridge.lean, replacing the fixed order by its general form.
-/

@[expose] public section

open QED.WickModel (Params Contraction IsOnePI)
open QED.Graded QED.ChainProof.EG4

namespace QED.ChainPilot

open scoped Classical in
/-- Only the level-zero photon counterterm is read at the natural order of the chain. -/
theorem graded_chain_eq (n : ℕ) (P : Params) {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (D : Counterterms F) (h₃ : P.δ₃ = P.e ^ 2 * D.d₃ 0)
    (p' p : Fin 4 → ℝ) (μ : Fin 4) :
    familyVertex P Φ D (fun C _ => IsOnePI C ∧ VPChain.IsVPChain n C) (2 * n + 3) p' p μ =
      VPChain.vertexChain n P Φ p' p μ := by
  ext i j
  simp only [familyVertex, VPChain.vertexChain, Matrix.of_apply]
  refine congrArg (fun x => 1 / Complex.I * x) ?_
  rw [QED.GradedProof.selectedPart_eq_sum_order P Φ D 1 1
    (fun C => IsOnePI C ∧ VPChain.IsVPChain n C) (2 * n + 3) _ _ _ _ _ _
    fun g hg hne C hC => absurd (grading_eq_zero_of_isVPChain hC.2 hg) hne]
  unfold Lepton.onePIFamilyFunction₂
  refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ => ?_)
  split_ifs with hK
  · refine Finset.sum_congr (by ext; simp) fun C hC => ?_
    have hCh := (Finset.mem_filter.1 hC).2.2
    have hk := kind_of_isVPChain hCh
    refine congrArg _ (QED.GradedProof.contractionValue_zero_eq P P Φ D C
      (fun t ht => absurd ((hk t.1).resolve_right t.2) ht) rfl rfl rfl rfl
      (fun t h => by rcases hk t with h' | h' <;> rw [h'] at h <;> cases h)
      (fun t h => by rcases hk t with h' | h' <;> rw [h'] at h <;> cases h)
      (fun _ _ => h₃) _ _ _ _ _ _)
  · refine (Finset.sum_eq_zero fun C hC => ?_).symm
    exact absurd (QED.ChainProof.Quick.order_sum_of_isVPChain (Finset.mem_filter.1 hC).2.2) hK

end QED.ChainPilot

end
