/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeFamily
public import QED.ThreeLoopE.SetEF3dLift
import Mathlib.Tactic.FinCases

/-!
# The link of f3d up to the contour part

The family f3d has the lines `ν = (1, 1, 1, 2, 2, 2, 2, 2)`, so the Schwinger integrals give no
factor. The density of the link is the first term `dTerm .one 4` of `dSharp 4`; the other terms of
`dSharp` are the subtractions of the finite part.

* `densThree_f3d`: the density is `dTerm .one 4`, with no other factor.
* `familyDiagLink_f3d_of_contour`: the link, from `ContourForm P₀ 3`, which
  `contourForm` proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3d
open QED.ThreeLoopE.SetEShp (setERegulator setEConst)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

theorem famTable_f3d : FamTable 3 dNu :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem labelOk_f3d : (labelsThree 3).all (labelOkT dNu) = true := by decide +kernel

theorem facT_f3d : facT dNu = 1 := by simp [facT, dNu, Fin.prod_univ_succ]

/-- The labels of `dSharp` and of the trace agree at `d = 4`. -/
theorem dLabels_eval_four (J : List ℤ → ℂ) :
    LinComb.eval J 4 dLabels = LinComb.eval J 4 (labelsThree 3) := by
  have h : ∀ l m : LinComb,
      LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := fun l m => by
    induction l with
    | nil => simp
    | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]
  rw [dLabels, h, f3dScalelessCompletion_four]
  exact (Check.eval_rApp ..).symm

/-- **The density of the link of f3d is `dTerm .one 4`**, with no other factor. -/
theorem densThree_f3d {α : Fin 8 → ℝ} (hα : α ∈ posT 8) :
    densThree 3 extT (wT dNu) (fun t => (sgT t : ℂ)) (kkT dNu) (gGauss (lineCo 3) (extCo 3) 4) α =
      dTerm .one 4 α := by
  have e : extT α = dPad α := by funext i; fin_cases i <;> rfl
  have ek : kkT dNu = gPow dNuL := by funext t i; fin_cases i <;> rfl
  rw [gGauss_of_lines 3 (L := dLine) (e := dExt) (by decide) (by decide),
    densThree_eq_bare 3 dNu dLabels_eval_four
      (by rw [e]; exact gGauss_ne_zero 4 (dUX_one_pos hα)),
    facT_f3d, one_mul, e, ek, dTerm_one 4 hα]
  rfl

/-- **The link of f3d, from the contour part.** The value of the diagrams of f3d is
`setEConst 4 = 1/3072` times the regulated integral of `dTerm .one 4`. The hypothesis `H` is
proved in `contourForm`. -/
theorem familyDiagLink_f3d_of_contour {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ 3) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = setEConst 4 *
      ∫ α in posT 8, (setERegulator (phT 8) P₀.m (mγ, Λ) α : ℂ) * dTerm .one 4 α) :
    FamilyDiagLink P₀ 3 a :=
  familyDiagLink_of_bare famTable_f3d labelOk_f3d he hm H (z := 1)
    (fun α hα => by rw [densThree_f3d hα, one_mul]) (by simpa only [mul_one] using ha)

end QED.ChainProof.SetEThree

end
