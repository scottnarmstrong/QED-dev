/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParamLimit
import Mathlib.MeasureTheory.Group.Integral

/-! # Centered parity in the set (d) parametric integral -/

public section

open MeasureTheory Matrix Complex
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexPoint simplexSet)

namespace QED.ChainProof.SetDWard

/-- Average the translated numerator under simultaneous reversal of the Euclidean loop
coordinates. The affine shift is held fixed in both evaluations. -/
@[expose] noncomputable def sdEvenWickNumerator {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (P : MvPolynomial (Fin L × Fin 4) ℂ) (x : Fin n → ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) : ℂ :=
  let f (z : Fin L → Fin 4 → ℝ) :=
    MvPolynomial.eval (fun j => wickArg z j - (loopParamShift a p x j.1 j.2 : ℂ)) P
  (f ℓ + f (-ℓ)) / 2

/-- The regulator-free kernel after parity averaging the translated Wick numerator. -/
@[expose] noncomputable def sdEvenWickKernel {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ) : ℂ :=
  sdEvenWickNumerator a p P x ℓ *
    (((euclQuad (symanzikMatrix a (simplexPoint x)) ℓ : ℂ) +
      (symanzikV a p M (simplexPoint x) : ℂ)) ^ (n + 1))⁻¹

private theorem sd_euclQuad_neg {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (ℓ : Fin L → Fin 4 → ℝ) : euclQuad A (-ℓ) = euclQuad A ℓ := by
  simp only [euclQuad, Pi.neg_apply, neg_mul_neg]

theorem sd_evenWickKernel_eq_average {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (x : Fin n → ℝ) (ℓ : Fin L → Fin 4 → ℝ) :
    sdEvenWickKernel a p M P x ℓ =
      (euclNumeratorKernelLoopParam a p M P 0 x ℓ +
        euclNumeratorKernelLoopParam a p M P 0 x (-ℓ)) / 2 := by
  simp only [sdEvenWickKernel, sdEvenWickNumerator, euclNumeratorKernelLoopParam,
    sd_euclQuad_neg, ofReal_zero, zero_mul, sub_zero, div_mul_eq_mul_div, add_mul]

/-- At each simplex point where the loop integral exists absolutely, centered reflection
does not change its signed value. -/
theorem sd_integral_evenWickKernel {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ) (x : Fin n → ℝ)
    (h : Integrable (euclNumeratorKernelLoopParam a p M P 0 x)) :
    ∫ ℓ, sdEvenWickKernel a p M P x ℓ =
      ∫ ℓ, euclNumeratorKernelLoopParam a p M P 0 x ℓ := by
  let f := euclNumeratorKernelLoopParam a p M P 0 x
  let e := MeasurableEquiv.neg (Fin L → Fin 4 → ℝ)
  have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hn : Integrable (fun ℓ => f (-ℓ)) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr h
  have hchange : (∫ ℓ, f (-ℓ)) = ∫ ℓ, f ℓ := he.integral_comp' f
  simp_rw [sd_evenWickKernel_eq_average]
  change (∫ ℓ, (f ℓ + f (-ℓ)) / 2) = ∫ ℓ, f ℓ
  rw [integral_div, integral_add h hn, hchange, ← two_mul, mul_div_cancel_left₀]
  exact two_ne_zero

/-- Insert the even numerator into the iterated parametric integral. Integrability of the
unsymmetrized kernel is used only at individual simplex points. -/
theorem sd_pvL_eq_evenWick {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (h : ∀ᵐ x ∂(volume.restrict (simplexSet n)),
      Integrable (euclNumeratorKernelLoopParam a p M P 0 x)) :
    pvL a p M P = (n.factorial : ℂ) *
      ∫ x in simplexSet n, I ^ L * ∫ ℓ, sdEvenWickKernel a p M P x ℓ := by
  unfold pvL
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [sd_integral_evenWickKernel a p M P x hx]

end QED.ChainProof.SetDWard

end
