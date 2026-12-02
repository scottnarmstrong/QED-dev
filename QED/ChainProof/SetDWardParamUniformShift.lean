/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamNumerator
import QED.ChainProof.SetDWardParamShiftBound

/-! # Uniform Cramer control for bounded families of external line offsets -/

public section

open Matrix Finset
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint)

namespace QED.ChainProof.SetDWard

private theorem sd_coefVec_as_basis_sum {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (z b : Fin (n + 1) → ℝ) :
    coefVec a z b = ∑ i, b i • coefVec a z (Pi.single i 1) := by
  funext s
  have he (i : Fin (n + 1)) : coefVec a z (Pi.single i 1) s = z i * a i s := by
    simp only [coefVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show coefVec a z b s = ∑ i, z i * a i s * b i by rfl]
  exact sum_congr rfl fun i _ => by rw [he]; ring

/-- The shift has a weight-independent operator bound on the scalar offset column. -/
theorem sd_exists_shiftOperator_bound {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z b : Fin (n + 1) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i, 0 ≤ z i) → symanzikU a z ≠ 0 → (∀ i, |b i| ≤ B) → ∀ s,
      |((symanzikMatrix a z)⁻¹ *ᵥ coefVec a z b) s| ≤ C * B := by
  classical
  choose K hK hShift using fun j : Fin (n + 1) × Fin L =>
    sd_coefficient_shift_bounded a (Pi.single j.1 1) j.2
  let C := ∑ j, K j
  refine ⟨C, sum_nonneg (fun j _ => hK j), fun z b B hB hz hu hb s => ?_⟩
  have he : (((symanzikMatrix a z)⁻¹ *ᵥ coefVec a z b) s) =
      ∑ i, b i * ((symanzikMatrix a z)⁻¹ *ᵥ coefVec a z (Pi.single i 1)) s := by
    rw [sd_coefVec_as_basis_sum, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun i => K (i, s) * B) ?_ |>.trans ?_)
  · intro i _
    rw [abs_mul, mul_comm (K (i, s)) B]
    exact mul_le_mul (hb i) (hShift (i, s) z hz hu) (abs_nonneg _) hB
  · rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ hB
    exact sum_le_sum_of_injOn (fun i => (i, s)) (fun _ _ _ _ h => congrArg Prod.fst h)
      (fun _ _ => mem_univ _) (fun _ _ => le_rfl) (fun j _ _ => hK j)

/-- Every component of the momentum translation is uniformly bounded for bounded offsets. -/
theorem sd_exists_uniform_loopParamShift {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Fin (n + 1) → Fin 4 → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i μ, |p i μ| ≤ B) → ∀ x : Fin n → ℝ, (∀ i, 0 ≤ simplexPoint x i) →
      symanzikU a (simplexPoint x) ≠ 0 → ∀ s μ, |loopParamShift a p x s μ| ≤ C * B := by
  obtain ⟨C, hC, h⟩ := sd_exists_shiftOperator_bound a
  refine ⟨C, hC, fun p B hB hp x hz hU s μ => ?_⟩
  have he : loopParamShift a p x s μ =
      ((symanzikMatrix a (simplexPoint x))⁻¹ *ᵥ
        coefVec a (simplexPoint x) (fun i => p i μ)) s := by
    induction μ using Fin.cases <;> rfl
  rw [he]
  exact h _ _ B hB hz hU (fun i => hp i μ) s

end QED.ChainProof.SetDWard

end
