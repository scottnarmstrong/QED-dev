/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeFamily
public import QED.ThreeLoopE.SetEF3aSharpLift
import Mathlib.Tactic.FinCases

/-!
# The link of f3a up to the contour part, and its factor

The family f3a has the lines `ν = (1, 1, 1, 2, 2, 2, 2, 2)`. The Schwinger integrals give no
factor. The density of the link is the first
term `aTerm .one 4` of `aSharp 4`; the other terms of `aSharp` are the
subtractions of the finite part.

* `schwingerForm_f3a`, `densThree_f3a`: the Schwinger form at unit mass, with the density
  `1 * aTerm .one 4`.
* `linkConst_f3a`: the factor of `aTerm .one 4` in the link is `1 / 3072`.
* `familyDiagLink_f3a_of_contour`: the link, from `ContourForm P₀ 0`, which
  `contourForm` proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3a
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

theorem famTable_f3a : FamTable 0 aNu :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem labelOk_f3a : (labelsThree 0).all (labelOkT aNu) = true := by decide +kernel

/-- The factor of the Schwinger integrals of f3a, `∏ 1 / Γ(νᵢ)`. -/
theorem facT_f3a : facT aNu = 1 := by simp [facT, aNu, Fin.prod_univ_succ]

/-- The labels of `aSharp` and of the trace agree at `d = 4`. -/
theorem aLabels_eval_four (J : List ℤ → ℂ) :
    LinComb.eval J 4 aLabels = LinComb.eval J 4 (labelsThree 0) := by
  have h : ∀ l m : LinComb,
      LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := fun l m => by
    induction l with
    | nil => simp
    | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]
  rw [aLabels, h, f3aScalelessCompletion_four]
  exact (Check.eval_rApp ..).symm

/-- **The Schwinger form of f3a at unit mass.** Its density is computed in `densThree_f3a`. -/
theorem schwingerForm_f3a {P₀ : Params} (hm : 0 < P₀.m) :
    SchwingerForm P₀ 0 (phT 8) (posT 8) extT (wT aNu) (fun t => (sgT t : ℂ)) (kkT aNu) :=
  famTable_f3a.schwingerForm labelOk_f3a hm

/-- **The density of the link of f3a is `1` times `aTerm .one 4`.** -/
theorem densThree_f3a {α : Fin 8 → ℝ} (hα : α ∈ posT 8) :
    densThree 0 extT (wT aNu) (fun t => (sgT t : ℂ)) (kkT aNu)
      (gGauss (lineCo 0) (extCo 0) 4) α = 1 * aTerm .one 4 α := by
  have e : extT α = aPad α := by funext i; fin_cases i <;> rfl
  have ek : kkT aNu = aLiftPow := by funext t i; fin_cases i <;> rfl
  rw [gGauss_of_lines 0 (L := aLine) (e := aExt) (by decide) (by decide),
    densThree_eq_bare 0 aNu aLabels_eval_four
      (by rw [e]; exact gGauss_ne_zero 4 (aUX_one_pos hα)),
    facT_f3a, e, ek, aTerm_one 4 hα]
  rfl

/-- **The factor of `aTerm .one 4` in the link of f3a**: the common factor `1/3072` of the ten
families times the factor of the Schwinger integrals is `1 / 3072`. -/
theorem linkConst_f3a : setEConst 4 * facT aNu = ((1 / 3072 : ℝ) : ℂ) := by
  rw [facT_f3a, setEConst_four]
  norm_num

/-- **The link of f3a, from the contour part.** The value of the diagrams of f3a is
`1 / 3072` times the regulated integral of `aTerm .one 4`. The hypothesis `H` is
proved in `contourForm`. -/
theorem familyDiagLink_f3a_of_contour {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ 0) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = ((1 / 3072 : ℝ) : ℂ) *
      ∫ α in posT 8, (setERegulator (phT 8) P₀.m (mγ, Λ) α : ℂ) * aTerm .one 4 α) :
    FamilyDiagLink P₀ 0 a := by
  rw [← linkConst_f3a] at ha
  exact familyDiagLink_of_bare famTable_f3a labelOk_f3a he hm H
    (fun α hα => by rw [densThree_f3a hα, facT_f3a]) ha

end QED.ChainProof.SetEThree

end
