/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeConst
public import QED.ThreeLoopE.SetEF3cLift
public import QED.ThreeLoopE.SetEF3cSharpLimit
import Mathlib.Tactic.FinCases

/-!
# The density of the link of f3c is the bare density

`densThree_f3c`: with the parametrization `cExtend`, the weight `cW α = ∏ αᵢ ^ (νᵢ - 1)`, the signs
`cLiftSign` and the powers `cLiftPow`, the density `densThree` of `SetEThreeOpen` is `cBare 4`, with
no other factor. The finite part of f3c integrates `cSharp 4`, which is `cBare 4` minus the two
subtraction terms.
-/

@[expose] public section

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector
open QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3c

namespace QED.ChainProof.SetEThree

/-- The weight of f3c: the Schwinger powers, without a coefficient. -/
noncomputable def cW (α : Fin 8 → ℝ) : ℂ := ∏ i, (α i : ℂ) ^ (cNu i - 1)

/-- The parametrization of f3c takes values in the domain of the Gaussian integral. -/
theorem cExtend_mem {α : Fin 8 → ℝ} (hα : α ∈ cOrth) : cExtend α ∈ gaussDom :=
  mem_gaussDom (fun i => by fin_cases i <;> first | exact (hα _).le | exact le_rfl)
    fun c => by fin_cases c <;> exact hα _

theorem gMat_lineCo_two (β : Fin 9 → ℝ) : gMat (lineCo 2) β = gMat cLine β := by
  have h : ∀ i a b, lineCo 2 i a * lineCo 2 i b = cLine i a * cLine i b := by decide
  ext a b
  simp only [gMat, Matrix.of_apply, ← Int.cast_mul, h]

theorem gVec_lineCo_two (β : Fin 9 → ℝ) :
    gVec (lineCo 2) (extCo 2) β = -gVec cLine cExt β := by
  have h : ∀ i a, extCo 2 i * lineCo 2 i a = -(cExt i * cLine i a) := by decide
  ext a
  simp only [gVec, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Int.cast_mul, h, Int.cast_neg, Int.cast_mul, mul_neg]

/-- The routing of the trace and the one of `cBare` have the same Gaussian integral: the electron
momenta have opposite signs. -/
theorem gGauss_lineCo_two (d : ℂ) : gGauss (lineCo 2) (extCo 2) d = gGauss cLine cExt d := by
  funext β
  simp only [gGauss, gU, gF, gMat_lineCo_two, gVec_lineCo_two, Matrix.mulVec_neg,
    neg_dotProduct_neg]

/-- The sum over a list of labels as an evaluation. -/
theorem sum_map_eq_eval (T : LinComb) (sg : List ℤ → ℂ) (J : List ℤ → ℂ) :
    (T.map fun t => Poly.eval 4 t.2 * sg t.1 * J t.1).sum =
      LinComb.eval (fun l => sg l * J l) 4 T := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [List.map_cons, List.sum_cons, ih, LinComb.eval_cons, mul_assoc]

/-- **The density of the link of f3c is `cBare 4`**, with no other factor. -/
theorem densThree_f3c {α : Fin 8 → ℝ} (hα : α ∈ cOrth) :
    densThree 2 cExtend cW (fun t => (cLiftSign t : ℂ)) cLiftPow
      (gGauss (lineCo 2) (extCo 2) 4) α = cBare 4 α := by
  have h0 : 0 < gU cLine (cExtend α) := by rw [gU_cExtend]; exact cU_pos hα
  have hG := gGauss_ne_zero (e := cExt) 4 h0
  have hl : labelsThree 2 = rApp QED.ThreeLoopE.SetECert.f3cTarget f3cScalelessRemainder := rfl
  have h : ((labelsThree 2).map fun t => Poly.eval 4 t.2 * (cLiftSign t.1 : ℂ) *
      gInsPow (cLiftPow t.1) (gGauss cLine cExt 4) (cExtend α)).sum =
        gGauss cLine cExt 4 (cExtend α) * cMean 4 α := by
    rw [← cLiftNum_eq_cMean 4 hα, cLiftNum, ← List.sum_map_mul_left,
      sum_map_eq_eval _ (fun l => (cLiftSign l : ℂ)) fun l =>
        gInsPow (cLiftPow l) (gGauss cLine cExt 4) (cExtend α), hl, Check.eval_rApp,
      ← cLabels_eval_four, ← sum_map_eq_eval]
    exact congrArg List.sum (List.map_congr_left fun t _ => by field_simp)
  rw [densThree, gGauss_lineCo_two, h, gGauss_cExtend, cBare, cW]
  ring

end QED.ChainProof.SetEThree

end
