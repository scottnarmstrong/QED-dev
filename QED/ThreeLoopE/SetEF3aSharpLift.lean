/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3aSharpDefs
public import QED.ThreeLoopE.SetETraceF3a
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unsubtracted term of f3a: labels and trace

* `aLiftNum_eq`, `aTerm_one`: for positive parameters and every complex `d`, the term `T₁` of
  `aSharp` is the Gaussian integral `gGauss` times the sum over the labels `aLabels` of the means of
  their lifts to the powers `aNu`. The insertion of `Dᵢ` is minus the derivative in the parameter
  `i` (`gInsPow`).
* `aLabels_trace`: at `d = 4` the labels are `48` times the sum over the five insertions of the
  projected numerator over its denominator.

At `d ≠ 4` the relation of the labels to a trace is not proved in Lean.
-/

public section

namespace QED.ThreeLoopE.SetEF3a

open MvPolynomial QED.Algebra.IBPCert SetEGauss SetETrace

/-- The first Symanzik polynomial of f3a, as an explicit polynomial. -/
theorem aUX_one (α : Fin 8 → ℝ) : aUX .one α =
    (α 0 + α 3) * (α 1 + α 5) * (α 2 + α 7) + (α 0 + α 3) * (α 2 + α 7) * (α 4 + α 6) +
      (α 0 + α 3) * (α 1 + α 5) * α 6 + (α 1 + α 5) * (α 2 + α 7) * α 4 +
      ((α 0 + α 3) + (α 1 + α 5) + (α 2 + α 7)) * α 4 * α 6 := by
  simp [aUX, gU, gMat, aLineX, aLine, aPad, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

theorem aUX_one_pos {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) : 0 < aUX .one α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6; have := h 7
  rw [aUX_one]; positivity

/-- **The Gaussian mean of the lifted numerator of f3a**, as a sum over the labels `t`:
`Σ cₜ(d) (-1) ^ Σ tᵢ E[∏ Dᵢ ^ (νᵢ - tᵢ)]`, where the insertion of `Dᵢ` is `-∂ᵢ`. -/
@[expose] noncomputable def aLiftNum (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (aLabels.map fun t => Poly.eval d t.2 * (aLiftSign t.1 : ℂ) *
    (gInsPow (aLiftPow t.1) (gGauss aLine aExt d) (aPad α) /
      gGauss aLine aExt d (aPad α))).sum

/-- **`aNum` is the Gaussian mean of the lifted labels, for every complex `d`.** -/
theorem aLiftNum_eq (d : ℂ) {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) :
    aLiftNum d α = aeval (gPt aLine aExt d (aPad α)) aNum :=
  gLift_eq d (aUX_one_pos hα) aLiftSign aLiftPow aLabels

/-- **The term `T₁` of `aSharp` is the parametric integrand of the labels.** -/
theorem aTerm_one (d : ℂ) {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) :
    aTerm .one d α = (∏ i, (α i : ℂ) ^ (aNu i - 1)) * gGauss aLine aExt d (aPad α) *
      aLiftNum d α := by
  have h : aEX .one α = gF aLine aExt (aPad α) / gU aLine (aPad α) := by
    simp [aEX, aDamp, aUX, aLineX, aExtX]
  rw [aLiftNum_eq d hα, aTerm, h, gGauss, ← mul_assoc]
  rfl

private theorem eval_labels_append (J : List ℤ → ℂ) (l m : LinComb) :
    LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.cons_append, LinComb.eval, ih, add_assoc]

/-- **At `d = 4` the labels of f3a are the trace**, summed over the five insertions. -/
theorem aLabels_trace (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, seTraceDen 0 k₁ k₂ k₃ i ≠ 0) :
    ∑ j : Fin 5, seCovNumerator 0 j k₁ k₂ k₃ / seCovDenominator 0 j k₁ k₂ k₃ =
      1 / 48 * LinComb.eval (seTraceEvalKiraLabel (seTraceDen 0 k₁ k₂ k₃)) 4 aLabels := by
  rw [f3a_trace_identity k₁ k₂ k₃ hD, ← f3aScalelessCompletion_four]
  rw [aLabels, eval_labels_append]

end QED.ThreeLoopE.SetEF3a
