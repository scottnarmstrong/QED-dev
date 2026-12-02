/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamPolynomials
public import QED.ChainProof.SetALinkIntVRot
import QED.ChainProof.SetDWardParamUniformShift

/-! # Uniform Wick numerator growth for bounded offsets -/

public section

open Complex Matrix
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint)
open QED.ChainProof.SetALinkV

namespace QED.ChainProof.SetDWard

/-- The Wick numerator grows at the original rate on each separate row. -/
theorem sd_exists_uniform_eucl_line_growth {n : ℕ} (a : Fin (n + 1) → Fin 3 → ℤ)
    (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Fin (n + 1) → Fin 4 → ℝ),
      (∀ i μ, |p i μ| ≤ B₀) → ∀ x : Fin n → ℝ, (∀ i, 0 ≤ simplexPoint x i) →
      symanzikU (fun i s => (a i s : ℝ)) (simplexPoint x) ≠ 0 →
      ∀ (ℓ : Fin 3 → Fin 4 → ℝ) i μ,
      ‖sdComplexLine (fun i s => (a i s : ℝ)) p
        (fun j => wickArg ℓ j - (loopParamShift (fun i s => (a i s : ℝ)) p x j.1 j.2 : ℂ))
        i μ‖ ≤ C * nu (linF (a i) ℓ) := by
  let α (i : Fin (n + 1)) (s : Fin 3) : ℝ := a i s
  obtain ⟨K, hK, hShift⟩ := sd_exists_uniform_loopParamShift α
  let B (i : Fin (n + 1)) := B₀ + ∑ s, |α i s| * (K * B₀)
  let C := 1 + ∑ i, B i
  have hB (i) : 0 ≤ B i := by
    exact add_nonneg hB₀ (Finset.sum_nonneg fun s _ =>
      mul_nonneg (abs_nonneg _) (mul_nonneg hK hB₀))
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB i)
  refine ⟨C, hC, fun p hp x hz hU ℓ i μ => ?_⟩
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
  have hY : |Y| ≤ B i := by
    calc
      _ ≤ |p i μ| + |∑ s, α i s * loopParamShift α p x s μ| := by
        simpa [Y, sub_eq_add_neg, abs_neg] using
          abs_add_le (p i μ) (-(∑ s, α i s * loopParamShift α p x s μ))
      _ ≤ _ := by
        apply add_le_add (hp i μ)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hShift p B₀ hB₀ hp x hz hU _ _) (abs_nonneg _)
  have hEq : sdComplexLine α p
      (fun j => wickArg ℓ j - (loopParamShift α p x j.1 j.2 : ℂ)) i μ = W + (Y : ℂ) := by
    simp only [sdComplexLine, W, Y, mul_sub, Finset.sum_sub_distrib, ofReal_sub, ofReal_sum,
      ofReal_mul]
    ring
  change ‖sdComplexLine α p _ i μ‖ ≤ _
  rw [hEq]
  calc
    _ ≤ ‖W‖ + |Y| := by simpa only [norm_real, Real.norm_eq_abs] using norm_add_le W (Y : ℂ)
    _ ≤ ‖linF (a i) ℓ‖ + B i := by rw [hW]; exact add_le_add (norm_le_pi_norm _ _) hY
    _ ≤ C * nu (linF (a i) ℓ) := by
      have hb : B i ≤ C - 1 := by
        have h := Finset.single_le_sum (f := B) (fun i _ => hB i) (Finset.mem_univ i)
        dsimp only [C]
        linarith
      have h := mul_nonneg (show 0 ≤ C - 1 by linarith) (norm_nonneg (linF (a i) ℓ))
      simp only [nu]
      nlinarith only [hb, h]

end QED.ChainProof.SetDWard

end
