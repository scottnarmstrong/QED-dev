/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cBasic
public import QED.ThreeLoopE.SetEGaussLift
import Mathlib.Tactic.FinCases

/-!
# The mean of f3c is the Gaussian mean of the lifted labels

`cLiftNum_eq_cMean`: for positive parameters and every complex `d`, the sum over the labels
`cLabels` of the Gaussian means of their lifts to the powers `cNu` equals `cMean`. The insertions of the
denominators are minus the parametric derivatives of the Gaussian integral with nine parameters
(`QED.ThreeLoopE.SetEGauss`), taken where the parameter of the ninth denominator vanishes.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3c

open MvPolynomial QED.Algebra.IBPCert SetEGauss

/-- The eight parameters, with a zero on the numerator-only denominator. -/
def cExtend (α : Fin 8 → ℝ) : Fin 9 → ℝ :=
  ![α 0, α 1, α 2, α 3, α 4, α 5, α 6, α 7, 0]

/-- **The Gaussian mean of the lifted numerator of f3c**, as a sum over the labels `t`:
`Σ cₜ(d) (-1) ^ Σ tᵢ E[∏ Dᵢ ^ (νᵢ - tᵢ)]`, where the insertion of `Dᵢ` is `-∂ᵢ`. -/
noncomputable def cLiftNum (d : ℂ) (α : Fin 8 → ℝ) : ℂ :=
  (cLabels.map fun t => Poly.eval d t.2 * (cLiftSign t.1 : ℂ) *
    (gInsPow (cLiftPow t.1) (gGauss cLine cExt d) (cExtend α) /
      gGauss cLine cExt d (cExtend α))).sum

theorem gMat_cExtend (α : Fin 8 → ℝ) : gMat cLine (cExtend α) = cMat α := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [gMat, cMat, cLine, cExtend, Fin.sum_univ_succ] <;> ring

theorem gVec_cExtend (α : Fin 8 → ℝ) : gVec cLine cExt (cExtend α) = cVec α := by
  ext a
  fin_cases a <;> simp [gVec, cVec, cLine, cExt, cExtend, Fin.sum_univ_succ] <;> ring

theorem gU_cExtend (α : Fin 8 → ℝ) : gU cLine (cExtend α) = cU α := by
  rw [gU, gMat_cExtend, cU_eq_det]

theorem gF_cExtend (α : Fin 8 → ℝ) : gF cLine cExt (cExtend α) = cF α := by
  rw [gF, gMat_cExtend, gVec_cExtend, cF_eq]

/-- The Gaussian integral of f3c at the eight parameters. -/
theorem gGauss_cExtend (d : ℂ) (α : Fin 8 → ℝ) : gGauss cLine cExt d (cExtend α) =
    (cU α : ℂ) ^ (-d / 2) * (Real.exp (-(cF α / cU α)) : ℂ) := by
  rw [gGauss, gU_cExtend, gF_cExtend]

theorem gPt_cExtend (d : ℂ) (α : Fin 8 → ℝ) : gPt cLine cExt d (cExtend α) = cPt d α := by
  simp only [gPt, cPt, gS, gC, cS, cC, gMat_cExtend, gVec_cExtend, gU_cExtend]

/-- The numerator of f3c is the general polynomial for its lines. -/
theorem cNum_eq : cNum =
    (cLabels.map fun t => C (cLiftSign t.1) * gDim t.2 * gOpPow cLine cExt (cLiftPow t.1)).sum :=
  rfl

/-- **`cMean` is the Gaussian mean of the lifted numerator of f3c, for every complex `d`.** -/
theorem cLiftNum_eq_cMean (d : ℂ) {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) :
    cLiftNum d α = cMean d α := by
  have h0 : 0 < gU cLine (cExtend α) := by rw [gU_cExtend]; exact cU_pos hα
  rw [cLiftNum, gLift_eq d h0 cLiftSign cLiftPow cLabels, ← cNum_eq, gPt_cExtend, cMean]

end QED.ThreeLoopE.SetEF3c
