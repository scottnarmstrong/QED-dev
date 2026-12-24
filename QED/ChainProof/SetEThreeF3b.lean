/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeFamily
public import QED.ThreeLoopE.SetEF3bSharpDefs
import Mathlib.Tactic.FinCases

/-!
# The link of f3b up to the contour part, and its factor

The family f3b has the lines `ν = (1, 1, 1, 2, 2, 3, 2)`. The Schwinger integral of the cubed
denominator gives `1 / Γ(3) = 1/2`. The density of the link is the first
term `bTerm .one false 4` of `bSharp 4`; the other terms of `bSharp` are the
subtractions of the finite part.

* `schwingerForm_f3b`, `densThree_f3b`: the Schwinger form at unit mass, with the density
  `1 / 2 * bTerm .one false 4`.
* `linkConst_f3b`: the factor of `bTerm .one false 4` in the link is `1 / 6144`.
* `familyDiagLink_f3b_of_contour`: the link, from `ContourForm P₀ 1`, which
  `contourForm` proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3b
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

theorem famTable_f3b : FamTable 1 bNu :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem labelOk_f3b : (labelsThree 1).all (labelOkT bNu) = true := by decide +kernel

/-- The factor of the Schwinger integrals of f3b, `∏ 1 / Γ(νᵢ)`. -/
theorem facT_f3b : facT bNu = 1 / 2 := by simp [facT, bNu, Fin.prod_univ_succ]

/-- The labels of `bSharp` and of the trace agree at `d = 4`. -/
theorem bLabels_eval_four (J : List ℤ → ℂ) :
    LinComb.eval J 4 bLabels = LinComb.eval J 4 (labelsThree 1) := by
  have h : ∀ l m : LinComb,
      LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := fun l m => by
    induction l with
    | nil => simp
    | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]
  rw [bLabels, h, f3bScalelessCompletion_four]
  exact (Check.eval_rApp ..).symm

/-- **The Schwinger form of f3b at unit mass.** Its density is computed in `densThree_f3b`. -/
theorem schwingerForm_f3b {P₀ : Params} (hm : 0 < P₀.m) :
    SchwingerForm P₀ 1 (phT 7) (posT 7) extT (wT bNu) (fun t => (sgT t : ℂ)) (kkT bNu) :=
  famTable_f3b.schwingerForm labelOk_f3b hm

/-- **The density of the link of f3b is `1 / 2` times `bTerm .one false 4`.** -/
theorem densThree_f3b {α : Fin 7 → ℝ} (hα : α ∈ posT 7) :
    densThree 1 extT (wT bNu) (fun t => (sgT t : ℂ)) (kkT bNu)
      (gGauss (lineCo 1) (extCo 1) 4) α = 1 / 2 * bTerm .one false 4 α := by
  have e : extT α = bPad α := by funext i; fin_cases i <;> rfl
  have ek : kkT bNu = gPow bNuL := by funext t i; fin_cases i <;> rfl
  rw [gGauss_of_lines 1 (L := bLine) (e := bExt) (by decide) (by decide),
    densThree_eq_bare 1 bNu bLabels_eval_four
      (by rw [e]; exact gGauss_ne_zero 4 (gU_bLine_pos hα)),
    facT_f3b, e, ek, bTerm_one 4 hα]
  rfl

/-- **The factor of `bTerm .one false 4` in the link of f3b**: the common factor `1/3072` of the ten
families times the factor of the Schwinger integrals is `1 / 6144`. -/
theorem linkConst_f3b : setEConst 4 * facT bNu = ((1 / 6144 : ℝ) : ℂ) := by
  rw [facT_f3b, setEConst_four]
  norm_num

/-- **The link of f3b, from the contour part.** The value of the diagrams of f3b is
`1 / 6144` times the regulated integral of `bTerm .one false 4`. The hypothesis `H` is
proved in `contourForm`. -/
theorem familyDiagLink_f3b_of_contour {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ 1) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = ((1 / 6144 : ℝ) : ℂ) *
      ∫ α in posT 7, (setERegulator (phT 7) P₀.m (mγ, Λ) α : ℂ) * bTerm .one false 4 α) :
    FamilyDiagLink P₀ 1 a := by
  rw [← linkConst_f3b] at ha
  exact familyDiagLink_of_bare famTable_f3b labelOk_f3b he hm H
    (fun α hα => by rw [densThree_f3b hα, facT_f3b]) ha

end QED.ChainProof.SetEThree

end
