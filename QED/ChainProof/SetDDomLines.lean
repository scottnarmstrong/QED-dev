/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomCurve
public import QED.ChainProof.SetDDomWords
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The operators of the nine lines

The word of an original line is a multiplier plus a derivation. Evaluated on a commutative
algebra, the multiplier is the velocity of the quadratic form together with the logarithmic
derivative of the prefactor, and the derivation is the motion of the coefficients.
-/

public section

open MvPolynomial

namespace QED.ChainProof.SetDModel

/-- The multipliers of the nine lines. -/
@[expose] noncomputable def domLineMult : Fin 9 → DomRing :=
  ![domMult 0, domMult 1, domMult 2, domMult 3 + domMult 0, domMult 4 + domMult 2, domMult 5,
    domMult 6, domMult 7, domMult 8 + domMult 5]

/-- The derivations of the nine lines. -/
@[expose] noncomputable def domLineDeriv : Fin 9 → Derivation ℤ DomRing DomRing :=
  ![domDeriv 0, domDeriv 1, domDeriv 2, domDeriv 3 + domDeriv 0, domDeriv 4 + domDeriv 2,
    domDeriv 5, domDeriv 6, domDeriv 7, domDeriv 8 + domDeriv 5]

private theorem word_one (k : Fin 11) (P : DomRing) :
    domWord (X k) P = domMult k * P + domDeriv k P := by
  rw [domWord_X, domLetter_apply]

private theorem word_two (j k : Fin 11) (P : DomRing) :
    domWord (X j + X k) P = (domMult j + domMult k) * P + (domDeriv j + domDeriv k) P := by
  rw [map_add, LinearMap.add_apply, word_one, word_one, Derivation.add_apply]
  ring

theorem domWord_line (i : Fin 9) (P : DomRing) :
    domWord (domLineVar i) P = domLineMult i * P + domLineDeriv i P := by
  fin_cases i
  exacts [word_one 0 P, word_one 1 P, word_one 2 P, word_two 3 0 P, word_two 4 2 P, word_one 5 P,
    word_one 6 P, word_one 7 P, word_two 8 5 P]

/-- The scalar coefficients `u, B₅, B₇, B₈, H, d₀`. -/
@[expose] noncomputable def domCoef (b : Fin 4 → ℝ) (H d₀ : ℂ) : Fin 6 → ℂ :=
  ![b 0, b 1, b 2, b 3, H, d₀]

variable {A : Type*} [CommRing A] [Algebra ℂ A] (dual : Fin 5 → A) (b : Fin 4 → ℝ) (H d₀ : ℂ)

private theorem eval_vars :
    domEval dual (domCoef b H d₀) (X 0) = dual 0 ∧ domEval dual (domCoef b H d₀) (X 1) = dual 1 ∧
    domEval dual (domCoef b H d₀) (X 2) = dual 2 ∧ domEval dual (domCoef b H d₀) (X 3) = dual 3 ∧
    domEval dual (domCoef b H d₀) (X 4) = dual 4 ∧
    domEval dual (domCoef b H d₀) (X 5) = algebraMap ℂ A (b 0) ∧
    domEval dual (domCoef b H d₀) (X 6) = algebraMap ℂ A (b 1) ∧
    domEval dual (domCoef b H d₀) (X 7) = algebraMap ℂ A (b 2) ∧
    domEval dual (domCoef b H d₀) (X 8) = algebraMap ℂ A (b 3) ∧
    domEval dual (domCoef b H d₀) (X 9) = algebraMap ℂ A H ∧
    domEval dual (domCoef b H d₀) (X 10) = algebraMap ℂ A d₀ :=
  ⟨domEval_castAdd dual _ 0, domEval_castAdd dual _ 1, domEval_castAdd dual _ 2,
    domEval_castAdd dual _ 3, domEval_castAdd dual _ 4, domEval_natAdd dual _ 0,
    domEval_natAdd dual _ 1, domEval_natAdd dual _ 2, domEval_natAdd dual _ 3,
    domEval_natAdd dual _ 4, domEval_natAdd dual _ 5⟩

/-- The multiplier of a line is the velocity of the quadratic form and of the prefactor. -/
theorem domEval_lineMult (i : Fin 9) :
    domEval dual (domCoef b H d₀) (domLineMult i) =
      (∑ h, algebraMap ℂ A (domVelocity i (b 1) (b 2) (b 3) h : ℝ) * dual h) +
        algebraMap ℂ A ((domConstSlope i (b 3) : ℝ) + domSigmaSlope i * (H * b 0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := eval_vars dual b H d₀
  generalize domEval dual (domCoef b H d₀) = E at *
  have e2 : E 2 = 2 := map_ofNat E 2
  have a2 : algebraMap ℂ A 2 = 2 := map_ofNat (algebraMap ℂ A) 2
  simp only [Fin.sum_univ_five]
  fin_cases i <;>
  · simp [domLineMult, domMult, domSquare, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, e2, a2,
      domVelocity, domConstSlope, domSigmaSlope]
    try ring

theorem domLineDeriv_castAdd (i : Fin 9) (h : Fin 5) :
    domLineDeriv i (X (Fin.castAdd 6 h)) = 0 := by
  fin_cases i <;> fin_cases h <;> simp [domLineDeriv, domDeriv_X]

/-- The derivation of a line is the motion of the coefficients. -/
theorem domEval_lineDeriv (i : Fin 9) (k : Fin 6) :
    domEval dual (domCoef b H d₀) (domLineDeriv i (X (Fin.natAdd 5 k))) =
      algebraMap ℂ A (domCoef (domCoordSlope i (b 0) (b 1) (b 2) (b 3)) 0 0 k) := by
  obtain ⟨-, -, -, -, -, h5, h6, h7, h8, -, -⟩ := eval_vars dual b H d₀
  generalize domEval dual (domCoef b H d₀) = E at *
  fin_cases i <;> fin_cases k <;>
  · simp [domLineDeriv, domDeriv_X, domSlope, h5, h6, h7, h8, domCoef, domCoordSlope,
      domSigmaSlope]
    try ring

end QED.ChainProof.SetDModel
