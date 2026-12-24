/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gSharpDefs
public import QED.ThreeLoopE.SetETraceF3g
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unsubtracted term of f3g is the lifted certificate integrand

* `fgTerm_one`: for positive parameters and every complex `d`, the term of the empty forest is the
  parametric integrand of the labels `fgLabels`: the sum of the insertions of the denominators into
  the Gaussian integral, lifted to the powers `fgNu`.
* `fgLabels_trace_four`: at `d = 4` the labels `fgLabels` are 48 times the projected trace of the
  five diagrams of f3g. For `d ≠ 4` the corresponding statement is computer algebra.
* `fgEX_d`: the exponent of `D` is that of the soft lines plus `α₅² / (α₂ + α₅)`, so the mass part
  of the term `A` is on shell.
-/

public section

namespace QED.ThreeLoopE.SetEF3g

open MvPolynomial QED.Algebra.IBPCert SetEGauss SetETrace

/-- The first Symanzik polynomial of f3g, as an explicit polynomial. -/
theorem fgUX_one (α : Fin 7 → ℝ) : fgUX .one α =
    (α 2 + α 5) * ((α 0 + α 3) * (α 1 + α 6) + (α 0 + α 3 + α 1 + α 6) * α 4) +
      α 2 * α 5 * (α 0 + α 3 + α 1 + α 6) := by
  simp [fgUX, gU, gMat, fgLineX, fgLine, fgPad, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

theorem fgUX_one_pos {α : Fin 7 → ℝ} (h : ∀ i, 0 < α i) : 0 < fgUX .one α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6
  rw [fgUX_one]; positivity

/-- The Symanzik polynomial of the terms `A`, `D` and `AD`. -/
theorem fgUX_d (α : Fin 7 → ℝ) : fgUX .d α =
    (α 2 + α 5) * ((α 0 + α 3) * (α 1 + α 6) + (α 0 + α 3 + α 1 + α 6) * α 4) := by
  simp [fgUX, gU, gMat, fgLineX, fgPad, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

/-- **The exponent of `D`** is the exponent of the soft lines, which is that of `A` without its
damping, plus the on-shell exponent of the lines `2, 5`. -/
theorem fgEX_d {α : Fin 7 → ℝ} (h : ∀ i, 0 < α i) :
    fgEX .d α = fgEX .a α - α 2 + α 5 ^ 2 / (α 2 + α 5) := by
  have hU : fgUX .d α ≠ 0 := by
    have := h 0; have := h 1; have := h 2; have := h 3
    have := h 4; have := h 5; have := h 6
    rw [fgUX_d]; positivity
  have hV : α 2 + α 5 ≠ 0 := (add_pos (h 2) (h 5)).ne'
  have e : fgUX .a α = fgUX .d α := rfl
  have hF : gF (fgLineX .d) (fgExtX .d) (fgPad α) * (α 2 + α 5) =
      gF (fgLineX .a) (fgExtX .a) (fgPad α) * (α 2 + α 5) + α 5 ^ 2 * fgUX .d α := by
    rw [fgUX_d]
    simp [gF, gVec, gMat, fgLineX, fgExtX, fgExt, fgPad, Matrix.adjugate_fin_three,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  simp only [fgEX, e, fgDamp]
  field_simp
  linear_combination hF

/-- **The Gaussian mean of the lifted numerator of f3g**, as a sum over the labels `t`:
`Σ cₜ(d) (-1) ^ Σ tᵢ E[∏ Dᵢ ^ (νᵢ - tᵢ)]`, where the insertion of `Dᵢ` is `-∂ᵢ`. -/
@[expose] noncomputable def fgLiftNum (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  (fgLabels.map fun t => Poly.eval d t.2 * (fgLiftSign t.1 : ℂ) *
    (gInsPow (gPow fgNuL t.1) (gGauss fgLine fgExt d) (fgPad α) /
      gGauss fgLine fgExt d (fgPad α))).sum

/-- **`fgNum` is the Gaussian mean of the lifted labels, for every complex `d`.** -/
theorem fgLiftNum_eq (d : ℂ) {α : Fin 7 → ℝ} (hα : ∀ i, 0 < α i) :
    fgLiftNum d α = aeval (gPt fgLine fgExt d (fgPad α)) fgNum :=
  gLift_eq d (fgUX_one_pos hα) fgLiftSign (gPow fgNuL) fgLabels

/-- **The unsubtracted term of `fgSharp` is the parametric integrand of the labels.** -/
theorem fgTerm_one (d : ℂ) {α : Fin 7 → ℝ} (hα : ∀ i, 0 < α i) :
    fgTerm .one d α = (∏ i, (α i : ℂ) ^ (fgNu i - 1)) * gGauss fgLine fgExt d (fgPad α) *
      fgLiftNum d α := by
  have h : fgEX .one α = gF fgLine fgExt (fgPad α) / gU fgLine (fgPad α) := by
    simp [fgEX, fgDamp, fgUX, fgLineX, fgExtX]
  rw [fgLiftNum_eq d hα, fgTerm, fgNumX, h, gGauss, ← mul_assoc]
  simp only [mul_assoc]
  rfl

private theorem fgEval_append {K : Type*} [CommRing K] (J : List ℤ → K) (d : K) (l m : LinComb) :
    LinComb.eval J d (l ++ m) = LinComb.eval J d l + LinComb.eval J d m := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]

/-- **At `d = 4` the labels of `fgNum` are the projected traces of the five diagrams of f3g.** -/
theorem fgLabels_trace_four (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 6 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 6 j k₁ k₂ k₃ / seCovDenominator 6 j k₁ k₂ k₃ =
      1 / 48 * LinComb.eval (seTraceEvalKiraLabel (seTraceDen 6 k₁ k₂ k₃)) 4 fgLabels := by
  rw [f3g_trace_identity k₁ k₂ k₃ hD, ← f3gScalelessCompletion_four, fgLabels,
    fgEval_append]

end QED.ThreeLoopE.SetEF3g
