/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblEuclid
import QED.FourLoop.SetFour.OpenLoopSoft
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The exchange of the outer photons in the light-by-light contraction

`euclidContraction_swap`: the electron line contracted with the closed loop does not change when the
momenta of the two outer photons are exchanged.

All words are read backwards. The electron line is antisymmetric in the index `u` of the external
photon and the index `ρ` of the derivative, so that only this part of the closed loop contributes.
By `loopTensor_sub_swap_one` it is the integral of four words, and the exchange of the outer photons
maps these words to themselves with `u` and `ρ` exchanged, at every loop momentum.
-/

public section

open Matrix MeasureTheory
open QED.TotalProof.Lbl
open QED.FourLoop.InnerLight (lineR)
open QED.FourLoop.OpenPhoton (Mat ringFive ringFour loopTensor_sub_swap_one)

namespace QED.FourLoop.LoopA

/-! ### Reading backwards -/

/-- The matrix of the reversal. It commutes with `γ₀, γ₂` and anticommutes with `γ₁, γ₃`. -/
private def backMat : Mat := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private theorem backMat_sq : backMat * backMat = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [backMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- The reversal of a product of gamma matrices. -/
private noncomputable def back (A : Mat) : Mat := -(backMat * Aᵀ * backMat)

private theorem back_mul (A B : Mat) : back (A * B) = back B * back A := by
  have h := backMat_sq
  unfold back
  rw [Matrix.transpose_mul]
  generalize backMat = C at h ⊢
  have e : -(C * Bᵀ * C) * -(C * Aᵀ * C) = C * Bᵀ * (C * C) * Aᵀ * C := by
    simp only [neg_mul_neg, mul_assoc]
  rw [e, h]
  simp only [mul_neg, mul_one, neg_mul, mul_assoc]

private theorem trace_back (A : Mat) : trace (back A) = trace A := by
  rw [back, trace_neg, trace_mul_comm, ← mul_assoc, backMat_sq, neg_mul, one_mul, trace_neg,
    neg_neg, trace_transpose]

private theorem back_gammaE (μ : Fin 4) : back (gammaE μ) = gammaE μ := by
  ext i j
  simp only [back, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> simp [backMat, gammaE, QED.Dirac.gamma]

private theorem back_smul (c : ℂ) (A : Mat) : back (c • A) = c • back A := by
  simp only [back, transpose_smul, mul_smul_comm, smul_mul_assoc, smul_neg]

private theorem back_sub (A B : Mat) : back (A - B) = back A - back B := by
  simp only [back, transpose_sub, mul_sub, sub_mul]
  abel

private theorem back_numE (M : ℝ) (p : Fin 4 → ℂ) : back (numE M p) = numE M p := by
  have h1 : back 1 = 1 := by rw [back, transpose_one, mul_one, backMat_sq, neg_neg]
  have hs : back (slashE p) = slashE p := by
    have h (μ : Fin 4) := back_gammaE μ
    unfold back at h ⊢
    simp only [slashE, transpose_sum, transpose_smul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, ← Finset.sum_neg_distrib, ← smul_neg]
    exact Finset.sum_congr rfl fun μ _ => by rw [h]
  rw [numE, back_sub, back_smul, h1, hs]

private theorem back_lineR (M : ℝ) (q w : Fin 4 → ℝ) : back (lineR M q w) = lineR M q w := by
  rw [lineR, back_smul, back_numE]

/-! ### The electron line -/

private theorem pauliE_anti (m : ℝ) (u ρ : Fin 4) : pauliE m ρ u = -pauliE m u ρ := by
  simp only [pauliE, mul_sub, sub_mul]
  abel

private theorem back_pauliE (m : ℝ) (u ρ : Fin 4) : back (pauliE m u ρ) = pauliE m ρ u := by
  simp only [pauliE, back_mul, back_sub, back_numE, back_gammaE, mul_assoc]

/-- The electron line is antisymmetric in the external photon and the derivative. -/
theorem electronLine_anti (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    electronLine m k₁ k₃ a ρ u = -electronLine m k₁ k₃ a u ρ := by
  rw [electronLine, electronLine, pauliE_anti, mul_neg, trace_neg, neg_div]

/-- The electron line read backwards. -/
theorem electronLine_swap (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    electronLine m k₃ k₁ (a ∘ Fin.rev) u ρ = -electronLine m k₁ k₃ a u ρ := by
  rw [← electronLine_anti, electronLine, electronLine, ← trace_back]
  simp only [back_mul, back_numE, back_gammaE, back_pauliE]
  rw [trace_mul_comm, mul_comm (electronDen m k₃)]
  simp only [mul_assoc]
  rfl

/-! ### The closed loop -/

/-- A word of the loop read backwards. -/
private theorem ringFive_back (i : Fin 5 → Fin 4) (w : Fin 5 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    ringFive i w q = ringFive ![i 0, i 4, i 3, i 2, i 1] ![w 4, w 3, w 2, w 1, w 0] q := by
  rw [ringFive, ← trace_back]
  simp only [back_mul, back_lineR, back_gammaE]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, trace_mul_comm]
  simp only [ringFive, mul_assoc]
  rfl

/-- A word of the loop from the next vertex on. -/
private theorem ringFive_turn (i : Fin 5 → Fin 4) (w : Fin 5 → Fin 4 → ℝ) (q : Fin 4 → ℝ) :
    ringFive i w q = ringFive ![i 1, i 2, i 3, i 4, i 0] ![w 1, w 2, w 3, w 4, w 0] q := by
  have h := trace_mul_comm (gammaE (i 0) * lineR 1 q (w 0)) (gammaE (i 1) * lineR 1 q (w 1) *
    gammaE (i 2) * lineR 1 q (w 2) * gammaE (i 3) * lineR 1 q (w 3) * gammaE (i 4) *
      lineR 1 q (w 4))
  simp only [ringFive]
  simp only [← mul_assoc] at h ⊢
  exact h

/-- **The four words after the exchange of the outer photons.** -/
private theorem ringFour_swap (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (q : Fin 4 → ℝ) : ringFour k₃ k₁ (a ∘ Fin.rev) u ρ q = ringFour k₁ k₃ a ρ u q := by
  have r0 : (a ∘ Fin.rev) 0 = a 2 := rfl
  have r1 : (a ∘ Fin.rev) 1 = a 1 := rfl
  have r2 : (a ∘ Fin.rev) 2 = a 0 := rfl
  have h1 : ringFive ![a 2, a 1, a 0, u, ρ] ![k₃, k₁, 0, 0, 0] q =
      ringFive ![a 0, a 1, a 2, ρ, u] ![k₁, k₃, 0, 0, 0] q := by
    rw [ringFive_back, ringFive_turn, ringFive_turn, ringFive_turn]; rfl
  have h2 : ringFive ![a 2, ρ, u, a 1, a 0] ![k₃, k₃, k₃, k₁, 0] q =
      ringFive ![a 0, a 1, u, ρ, a 2] ![k₁, k₃, k₃, k₃, 0] q := by
    rw [ringFive_back, ringFive_turn]; rfl
  have h3 : ringFive ![a 2, a 1, ρ, u, a 0] ![k₃, k₁, k₁, k₁, 0] q =
      ringFive ![a 0, u, ρ, a 1, a 2] ![k₁, k₁, k₁, k₃, 0] q := by
    rw [ringFive_back, ringFive_turn]; rfl
  have h4 : ringFive ![a 2, ρ, a 1, u, a 0] ![k₃, k₃, k₁, k₁, 0] q =
      ringFive ![a 0, u, a 1, ρ, a 2] ![k₁, k₁, k₃, k₃, 0] q := by
    rw [ringFive_back, ringFive_turn]; rfl
  rw [ringFour, ringFour, r0, r1, r2, h1, h2, h3, h4]
  ring

/-- The part of the closed loop that is antisymmetric in `u, ρ`, after the exchange. -/
private theorem loopTensor_swap (k₁ k₃ : Fin 4 → ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    loopTensor k₃ k₁ (a ∘ Fin.rev) u ρ - loopTensor k₃ k₁ (a ∘ Fin.rev) ρ u =
      -(loopTensor k₁ k₃ a u ρ - loopTensor k₁ k₃ a ρ u) := by
  have hπ : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  refine mul_left_cancel₀ hπ ?_
  rw [mul_neg, loopTensor_sub_swap_one, loopTensor_sub_swap_one, ← mul_neg, ← integral_neg]
  simp only [ringFour_swap, neg_sub]

/-! ### The contraction -/

private theorem two_contraction (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) : 2 * euclidContraction m k₁ k₃ =
    ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, electronLine m k₁ k₃ a u ρ *
      (loopTensor k₁ k₃ a u ρ - loopTensor k₁ k₃ a ρ u) := by
  rw [euclidContraction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∑ u : Fin 4, ∑ ρ : Fin 4, electronLine m k₁ k₃ a u ρ * loopTensor k₁ k₃ a ρ u =
      -∑ u : Fin 4, ∑ ρ : Fin 4, electronLine m k₁ k₃ a u ρ * loopTensor k₁ k₃ a u ρ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by rw [electronLine_anti]; ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h]
  ring

/-- **The contraction is symmetric in the momenta of the outer photons.** -/
theorem euclidContraction_swap (m : ℝ) (k₁ k₃ : Fin 4 → ℝ) :
    euclidContraction m k₃ k₁ = euclidContraction m k₁ k₃ := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  rw [two_contraction, two_contraction,
    ← Equiv.sum_comp (Equiv.arrowCongr (Fin.revPerm (n := 3)) (Equiv.refl (Fin 4)))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => ?_
  have e : Equiv.arrowCongr (Fin.revPerm (n := 3)) (Equiv.refl (Fin 4)) a = a ∘ Fin.rev := rfl
  rw [e, electronLine_swap, loopTensor_swap, neg_mul_neg]

end QED.FourLoop.LoopA
end
