/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeFamily
public import QED.ThreeLoopE.SetEF3gSharpLift
import Mathlib.Tactic.FinCases

/-!
# The link of f3g up to the contour part, and its factor

The family f3g has the lines `ν = (1, 1, 1, 2, 3, 2, 2)`. The Schwinger integral of the cubed
denominator gives `1 / Γ(3) = 1/2`. The density of the link is the first
term `fgTerm .one 4` of `fgSharp 4`; the other terms of `fgSharp` are the
subtractions of the finite part.

* `schwingerForm_f3g`, `densThree_f3g`: the Schwinger form at unit mass, with the density
  `1 / 2 * fgTerm .one 4`.
* `linkConst_f3g`: the factor of `fgTerm .one 4` in the link is `1 / 6144`.
* `familyDiagLink_f3g_of_contour`: the link, from `ContourForm P₀ 6`, which
  `contourForm` proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3g
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

theorem famTable_f3g : FamTable 6 fgNu :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem labelOk_f3g : (labelsThree 6).all (labelOkT fgNu) = true := by decide +kernel

/-- The factor of the Schwinger integrals of f3g, `∏ 1 / Γ(νᵢ)`. -/
theorem facT_f3g : facT fgNu = 1 / 2 := by simp [facT, fgNu, Fin.prod_univ_succ]

/-- The labels of `fgSharp` and of the trace agree at `d = 4`. -/
theorem fgLabels_eval_four (J : List ℤ → ℂ) :
    LinComb.eval J 4 fgLabels = LinComb.eval J 4 (labelsThree 6) := by
  have h : ∀ l m : LinComb,
      LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := fun l m => by
    induction l with
    | nil => simp
    | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]
  rw [fgLabels, h, f3gScalelessCompletion_four]
  exact (Check.eval_rApp ..).symm

/-- **The Schwinger form of f3g at unit mass.** Its density is computed in `densThree_f3g`. -/
theorem schwingerForm_f3g {P₀ : Params} (hm : 0 < P₀.m) :
    SchwingerForm P₀ 6 (phT 7) (posT 7) extT (wT fgNu) (fun t => (sgT t : ℂ)) (kkT fgNu) :=
  famTable_f3g.schwingerForm labelOk_f3g hm

/-- **The density of the link of f3g is `1 / 2` times `fgTerm .one 4`.** -/
theorem densThree_f3g {α : Fin 7 → ℝ} (hα : α ∈ posT 7) :
    densThree 6 extT (wT fgNu) (fun t => (sgT t : ℂ)) (kkT fgNu)
      (gGauss (lineCo 6) (extCo 6) 4) α = 1 / 2 * fgTerm .one 4 α := by
  have e : extT α = fgPad α := by funext i; fin_cases i <;> rfl
  have ek : kkT fgNu = gPow fgNuL := by funext t i; fin_cases i <;> rfl
  rw [gGauss_of_lines 6 (L := fgLine) (e := fgExt) (by decide) (by decide),
    densThree_eq_bare 6 fgNu fgLabels_eval_four
      (by rw [e]; exact gGauss_ne_zero 4 (fgUX_one_pos hα)),
    facT_f3g, e, ek, fgTerm_one 4 hα]
  rfl

/-- **The factor of `fgTerm .one 4` in the link of f3g**: the common factor `1/3072` of the ten
families times the factor of the Schwinger integrals is `1 / 6144`. -/
theorem linkConst_f3g : setEConst 4 * facT fgNu = ((1 / 6144 : ℝ) : ℂ) := by
  rw [facT_f3g, setEConst_four]
  norm_num

/-- **The link of f3g, from the contour part.** The value of the diagrams of f3g is
`1 / 6144` times the regulated integral of `fgTerm .one 4`. The hypothesis `H` is
proved in `contourForm`. -/
theorem familyDiagLink_f3g_of_contour {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ 6) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = ((1 / 6144 : ℝ) : ℂ) *
      ∫ α in posT 7, (setERegulator (phT 7) P₀.m (mγ, Λ) α : ℂ) * fgTerm .one 4 α) :
    FamilyDiagLink P₀ 6 a := by
  rw [← linkConst_f3g] at ha
  exact familyDiagLink_of_bare famTable_f3g labelOk_f3g he hm H
    (fun α hα => by rw [densThree_f3g hα, facT_f3g]) ha

end QED.ChainProof.SetEThree

end
