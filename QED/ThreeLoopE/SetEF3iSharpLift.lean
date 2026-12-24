/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iSharpDefs
public import QED.ThreeLoopE.SetETraceF3i
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The definition of the f3i density and its target

* `iLiftNum_eq`: for positive parameters and every complex `d`, the sum over the labels `iLabels` of
  the Gaussian means of their lifts to the powers `iNu` equals the numerator `iNum` at the means and
  covariances. `iTerm_one` states the same for the unsubtracted term of `iSharp`.
* `iLabels_trace`: at `d = 4` the labels are 48 times the sum of the projected traces of the five
  insertions.
* `iSharp_eq_sum`: the signs are `(-1)` to the number of elements.
* `iConst_four`: the value of the family constant at `d = 4`.
-/

public section

namespace QED.ThreeLoopE.SetEF3i

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-- The first Symanzik polynomial of f3i, as an explicit polynomial. -/
theorem iUX_one (α : Fin 7 → ℝ) : iUX .one false α =
    α 0 * α 1 * α 2 + α 0 * α 1 * α 5 + α 0 * α 1 * α 6 + α 0 * α 2 * α 4 + α 0 * α 2 * α 5 +
      α 0 * α 4 * α 5 + α 0 * α 4 * α 6 + α 0 * α 5 * α 6 + α 1 * α 2 * α 3 + α 1 * α 2 * α 4 +
      α 1 * α 2 * α 5 + α 1 * α 2 * α 6 + α 1 * α 3 * α 5 + α 1 * α 3 * α 6 + α 1 * α 4 * α 5 +
      α 1 * α 4 * α 6 + α 2 * α 3 * α 4 + α 2 * α 3 * α 5 + α 2 * α 4 * α 6 + α 2 * α 5 * α 6 +
      α 3 * α 4 * α 5 + α 3 * α 4 * α 6 + α 3 * α 5 * α 6 + α 4 * α 5 * α 6 := by
  simp [iUX, gU, gMat, iLineX, iLine, iPad, Matrix.det_fin_three, Fin.sum_univ_succ]
  ring

theorem iUX_one_pos {α : Fin 7 → ℝ} (h : ∀ i, 0 < α i) : 0 < iUX .one false α := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  rw [iUX_one]; positivity

/-- **The Gaussian mean of the lifted numerator of f3i**, as a sum over the labels `t`:
`Σ cₜ(d) (-1) ^ Σ tᵢ E[∏ Dᵢ ^ (νᵢ - tᵢ)]`, where the insertion of `Dᵢ` is `-∂ᵢ`. -/
@[expose] noncomputable def iLiftNum (d : ℂ) (α : Fin 7 → ℝ) : ℂ :=
  (iLabels.map fun t => Poly.eval d t.2 * (iLiftSign t.1 : ℂ) *
    (gInsPow (gPow iNuL t.1) (gGauss iLine iExt d) (iPad α) /
      gGauss iLine iExt d (iPad α))).sum

/-- **`iNum` is the Gaussian mean of the lifted labels, for every complex `d`.** -/
theorem iLiftNum_eq (d : ℂ) {α : Fin 7 → ℝ} (hα : ∀ i, 0 < α i) :
    iLiftNum d α = aeval (gPt iLine iExt d (iPad α)) iNum :=
  gLift_eq d (iUX_one_pos hα) iLiftSign (gPow iNuL) iLabels

/-- **The unsubtracted term of `iSharp` is the parametric integrand of the labels.** -/
theorem iTerm_one (d : ℂ) {α : Fin 7 → ℝ} (hα : ∀ i, 0 < α i) :
    iTerm .one false d α = (∏ i, (α i : ℂ) ^ (iNu i - 1)) * gGauss iLine iExt d (iPad α) *
      iLiftNum d α := by
  have h : iEX .one false α = gF iLine iExt (iPad α) / gU iLine (iPad α) := by
    simp [iEX, iDamp, iUX, iLineX, iExtE]
  rw [iLiftNum_eq d hα, iTerm, h, gGauss, ← mul_assoc]
  rfl

private theorem eval_append' {K : Type*} [CommRing K] (J : List ℤ → K) (d : K) (l m : LinComb) :
    LinComb.eval J d (l ++ m) = LinComb.eval J d l + LinComb.eval J d m := by
  induction l with
  | nil => simp
  | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]

/-- **At `d = 4` the labels are 48 times the sum of the five projected traces.** -/
theorem iLabels_trace (k₁ k₂ k₃ : Fin 4 → ℂ) (hD : ∀ i, SetETrace.seTraceDen 8 k₁ k₂ k₃ i ≠ 0) :
    LinComb.eval (SetETrace.seTraceEvalKiraLabel (SetETrace.seTraceDen 8 k₁ k₂ k₃)) (4 : ℂ)
      iLabels = 48 * ∑ j : Fin 5, SetETrace.seCovNumerator 8 j k₁ k₂ k₃ /
        SetETrace.seCovDenominator 8 j k₁ k₂ k₃ := by
  rw [SetETrace.f3i_trace_identity k₁ k₂ k₃ hD, iLabels, eval_append',
    SetETrace.f3iScalelessCompletion_four]
  ring

/-- **The density is the sum over the twelve forest elements** with the sign `(-1)` to the number of
their members. -/
theorem iSharp_eq_sum (d : ℂ) (α : Fin 7 → ℝ) : iSharp d α =
    (([.one, .a, .b, .p, .pa, .pb] : List IBlk).map fun u =>
      (-1) ^ u.card * iTerm u false d α + (-1) ^ (u.card + 1) * iTerm u true d α).sum := by
  simp only [iSharp, iUV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, IBlk.card]
  ring

theorem iConst_four : iConst 4 = ((1 / 6144 : ℝ) : ℂ) := by
  rw [iConst, SetEShp.setEConst_four]; norm_num

end QED.ThreeLoopE.SetEF3i
