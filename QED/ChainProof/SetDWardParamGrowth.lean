/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamPolynomials
public import QED.ChainProof.SetALinkIntVRot
import QED.ChainProof.SetDWardParamShiftBound

/-! # Linewise growth after completing the square or fixing spatial momenta -/

public section

open Complex Matrix
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint)
open QED.ChainProof.SetALinkV

namespace QED.ChainProof.SetDWard

private theorem sd_loopParamShift_apply {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (x : Fin n → ℝ) (s : Fin L) (μ : Fin 4) :
    loopParamShift a p x s μ =
      ((symanzikMatrix a (simplexPoint x))⁻¹ *ᵥ
        coefVec a (simplexPoint x) (fun i => p i μ)) s := by
  induction μ using Fin.cases <;> rfl

/-- The Feynman translation is bounded in every component up to the simplex boundary. -/
theorem sd_exists_loopParamShift_bound {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ simplexPoint x i) →
      symanzikU a (simplexPoint x) ≠ 0 → ∀ s μ, |loopParamShift a p x s μ| ≤ C := by
  classical
  choose B hB hShift using fun j : Fin L × Fin 4 =>
    sd_coefficient_shift_bounded a (fun i => p i j.2) j.1
  refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hB j, fun x hz hU s μ => ?_⟩
  rw [sd_loopParamShift_apply]
  exact (hShift (s, μ) _ hz hU).trans
    (Finset.single_le_sum (f := B) (fun j _ => hB j) (Finset.mem_univ _))

/-- The Wick numerator grows at the original rate on each separate row. -/
theorem sd_exists_eucl_line_growth {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (p : Fin (n + 1) → Fin 4 → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Fin n → ℝ, (∀ i, 0 ≤ simplexPoint x i) →
      symanzikU (fun i s => (a i s : ℝ)) (simplexPoint x) ≠ 0 →
      ∀ (ℓ : Fin 3 → Fin 4 → ℝ) i μ,
      ‖sdComplexLine (fun i s => (a i s : ℝ)) p
        (fun j => wickArg ℓ j - (loopParamShift (fun i s => (a i s : ℝ)) p x j.1 j.2 : ℂ))
        i μ‖ ≤ C * nu (linF (a i) ℓ) := by
  let α (i : Fin (n + 1)) (s : Fin 3) : ℝ := a i s
  obtain ⟨K, hK, hShift⟩ := sd_exists_loopParamShift_bound α p
  let B (i : Fin (n + 1)) (μ : Fin 4) := |p i μ| + ∑ s, |α i s| * K
  let C := 1 + ∑ j : Fin (n + 1) × Fin 4, B j.1 j.2
  have hB (i) (μ) : 0 ≤ B i μ := by
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun s _ => mul_nonneg (abs_nonneg _) hK)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hB j.1 j.2)
  refine ⟨C, hC, fun x hz hU ℓ i μ => ?_⟩
  let W := ∑ s, (α i s : ℂ) * wickArg ℓ (s, μ)
  let Y := p i μ - ∑ s, α i s * loopParamShift α p x s μ
  have hW : ‖W‖ = ‖linF (a i) ℓ μ‖ := by
    have hLin : linF (a i) ℓ μ = ∑ s, α i s * ℓ s μ := by
      simp [linF, α, Finset.sum_apply]
    by_cases h : μ = 0
    · subst μ
      simp only [W, wickArg, ↓reduceIte, mul_left_comm _ I, ← Finset.mul_sum, norm_mul,
        norm_I, one_mul, ← ofReal_mul, ← ofReal_sum, norm_real, ← hLin]
    · simp only [W, wickArg, h, ite_false, ← ofReal_mul, ← ofReal_sum, norm_real, ← hLin]
  have hY : |Y| ≤ B i μ := by
    calc
      _ ≤ |p i μ| + |∑ s, α i s * loopParamShift α p x s μ| := by
        simpa [Y, sub_eq_add_neg, abs_neg] using
          abs_add_le (p i μ) (-(∑ s, α i s * loopParamShift α p x s μ))
      _ ≤ _ := by
        apply add_le_add_right
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hShift _ hz hU _ _) (abs_nonneg _)
  have hEq : sdComplexLine α p
      (fun j => wickArg ℓ j - (loopParamShift α p x j.1 j.2 : ℂ)) i μ = W + (Y : ℂ) := by
    simp only [sdComplexLine, W, Y, mul_sub, Finset.sum_sub_distrib, ofReal_sub, ofReal_sum,
      ofReal_mul]
    ring
  change ‖sdComplexLine α p _ i μ‖ ≤ _
  rw [hEq]
  calc
    _ ≤ ‖W‖ + |Y| := by simpa only [norm_real, Real.norm_eq_abs] using norm_add_le W (Y : ℂ)
    _ ≤ ‖linF (a i) ℓ‖ + B i μ := by rw [hW]; exact add_le_add (norm_le_pi_norm _ _) hY
    _ ≤ C * nu (linF (a i) ℓ) := by
      have hb : B i μ ≤ C - 1 := by
        have h := Finset.single_le_sum (f := fun j : Fin (n + 1) × Fin 4 => B j.1 j.2)
          (fun j _ => hB j.1 j.2) (Finset.mem_univ (i, μ))
        dsimp only [C]
        linarith
      have h := mul_nonneg (show 0 ≤ C - 1 by linarith) (norm_nonneg (linF (a i) ℓ))
      simp only [nu]
      nlinarith only [hb, h]

/-- At fixed spatial momenta only the time component contributes growth to each line. -/
theorem sd_exists_energy_line_growth {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : Fin 3 → ℝ) i μ,
      ‖sdComplexLine (fun i s => (a i s : ℝ)) p
        (fun j => (loopMomenta t v j.1 j.2 : ℂ)) i μ‖ ≤ C * nu (linF (a i) t) := by
  let r (i : Fin (n + 1)) (μ : Fin 4) : ℝ :=
    Fin.cases (p i 0) (fun j => ∑ s, (a i s : ℝ) * v s j + p i j.succ) μ
  let C := 1 + ∑ j : Fin (n + 1) × Fin 4, |r j.1 j.2|
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  refine ⟨C, hC, fun t i μ => ?_⟩
  have hb : |r i μ| ≤ C - 1 := by
    have h := Finset.single_le_sum (f := fun j : Fin (n + 1) × Fin 4 => |r j.1 j.2|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ (i, μ))
    dsimp only [C]
    linarith
  have he : sdComplexLine (fun i s => (a i s : ℝ)) p
      (fun j => (loopMomenta t v j.1 j.2 : ℂ)) i μ =
        (((if μ = 0 then linF (a i) t else 0) + r i μ : ℝ) : ℂ) := by
    induction μ using Fin.cases <;>
      simp [sdComplexLine, loopMomenta, r, linF]
  have hlin : |if μ = 0 then linF (a i) t else 0| ≤ ‖linF (a i) t‖ := by
    split <;> simp [Real.norm_eq_abs]
  rw [he, norm_real, Real.norm_eq_abs]
  have h := mul_nonneg (show 0 ≤ C - 1 by linarith) (norm_nonneg (linF (a i) t))
  simp only [nu]
  nlinarith only [hb, hlin, h, abs_add_le (if μ = 0 then linF (a i) t else 0) (r i μ)]

end QED.ChainProof.SetDWard

end
