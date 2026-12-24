/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3dDefs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unsubtracted term of f3d is the lifted certificate integrand

`dLiftNum_eq`: for positive parameters and every complex `d`, the sum over the labels `dLabels` of
the Gaussian means of their lifts to the powers `dNu` equals the numerator `dNum` at the means and
covariances. The insertions of the denominators are minus the parametric derivatives of the
Gaussian integral with nine parameters (`QED.ThreeLoopE.SetEGauss`), taken where the parameter of
the ninth denominator vanishes. `dTerm_one` states the same for the term `T₁` of `dSharp`.

The labels themselves (the certificate target and the scaleless completion) are data; their relation
to the Feynman diagrams is not the subject of this file.
-/

public section

namespace QED.ThreeLoopE.SetEF3d

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-- The first Symanzik polynomial of f3d, as an explicit polynomial. -/
theorem dUX_one (α : Fin 8 → ℝ) : dUX .one α =
    (α 0 + α 3) * (α 1 + α 7) * (α 2 + α 5 + α 6) + (α 0 + α 3) * (α 2 * (α 4 + α 5 + α 6) +
      α 4 * (α 5 + α 6)) + (α 1 + α 7) * (α 2 * (α 4 + α 5) + (α 4 + α 5) * α 6 + α 4 * α 5) +
      α 4 * α 5 * α 6 + α 2 * α 6 * (α 4 + α 5) := by
  simp [dUX, gU, gMat, dLineX, dLine, dPad, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

theorem dUX_one_pos {α : Fin 8 → ℝ} (h : ∀ i, 0 < α i) : 0 < dUX .one α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6; have := h 7
  rw [dUX_one]; positivity

/-- **The Gaussian mean of the lifted numerator of f3d**, as a sum over the labels `t`:
`Σ cₜ(d) (-1) ^ Σ tᵢ E[∏ Dᵢ ^ (νᵢ - tᵢ)]`, where the insertion of `Dᵢ` is `-∂ᵢ`. -/
@[expose] noncomputable def dLiftNum (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (dLabels.map fun t => Poly.eval d t.2 * (dLiftSign t.1 : ℂ) *
    (gInsPow (gPow dNuL t.1) (gGauss dLine dExt d) (dPad α) /
      gGauss dLine dExt d (dPad α))).sum

/-- **`dNum` is the Gaussian mean of the lifted labels, for every complex `d`.** -/
theorem dLiftNum_eq (d : ℂ) {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) :
    dLiftNum d α = aeval (gPt dLine dExt d (dPad α)) dNum :=
  gLift_eq d (dUX_one_pos hα) dLiftSign (gPow dNuL) dLabels

/-- **The term `T₁` of `dSharp` is the parametric integrand of the labels.** -/
theorem dTerm_one (d : ℂ) {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) :
    dTerm .one d α = (∏ i, (α i : ℂ) ^ (dNu i - 1)) * gGauss dLine dExt d (dPad α) *
      dLiftNum d α := by
  have h : dEX .one α = gF dLine dExt (dPad α) / gU dLine (dPad α) := by
    simp [dEX, dDamp, dUX, dLineX, dExtX]
  rw [dLiftNum_eq d hα, dTerm, h, gGauss, ← mul_assoc]
  rfl

end QED.ThreeLoopE.SetEF3d
