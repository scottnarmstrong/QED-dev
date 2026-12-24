/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeFamily
public import QED.ThreeLoopE.SetEF3iSharpLift
import Mathlib.Tactic.FinCases

/-!
# The link of f3i up to the contour part, and its factor

The family f3i has the lines `ν = (1, 1, 1, 3, 2, 2, 2)`. The Schwinger integrals give
`1 / (Γ(3) Γ(2) Γ(2) Γ(2)) = 1/2`.

* `schwinger_f3i`: the Schwinger form of f3i.
* `densThree_f3i`: the density of the link is `1/2` times the unsubtracted term
  `iTerm .one false 4`.
* `linkConst_f3i`: the factor of `iTerm .one false 4` in the link is `iConst 4 = 1/6144`.
* `familyDiagLink_f3i_of_contour`: the link, from `ContourForm P₀ 8`, which
  `contourForm` proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3i
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

theorem famTable_f3i : FamTable 8 iNu :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem labelOk_f3i : (labelsThree 8).all (labelOkT iNu) = true := by decide +kernel

/-- **The Schwinger form of f3i.** -/
theorem schwinger_f3i {P₀ : Params} (hm : 0 < P₀.m) : SchwingerForm P₀ 8 (phT 7) (posT 7) extT
    (wT iNu) (fun t => (sgT t : ℂ)) (kkT iNu) :=
  famTable_f3i.schwingerForm labelOk_f3i hm

/-- The factor of the Schwinger integrals of f3i: `1 / (Γ(3) Γ(2) Γ(2) Γ(2))`. -/
theorem facT_f3i : facT iNu = 1 / 2 := by
  simp [facT, iNu, Fin.prod_univ_succ]

/-- The labels of the density and of the trace agree at `d = 4`. -/
theorem iLabels_eval_four (J : List ℤ → ℂ) :
    LinComb.eval J 4 iLabels = LinComb.eval J 4 (labelsThree 8) := by
  have h : ∀ l m : LinComb,
      LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := fun l m => by
    induction l with
    | nil => simp
    | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]
  rw [iLabels, h, f3iScalelessCompletion_four]
  exact (Check.eval_rApp ..).symm

/-- **The density of the link of f3i is `1/2` times `iTerm .one false 4`.** -/
theorem densThree_f3i {α : Fin 7 → ℝ} (hα : α ∈ posT 7) :
    densThree 8 extT (wT iNu) (fun t => (sgT t : ℂ)) (kkT iNu) (gGauss (lineCo 8) (extCo 8) 4) α =
      1 / 2 * iTerm .one false 4 α := by
  have e : extT α = iPad α := by funext i; fin_cases i <;> rfl
  have ek : kkT iNu = gPow iNuL := by funext t i; fin_cases i <;> rfl
  rw [gGauss_of_lines 8 (L := iLine) (e := iExt) (by decide) (by decide),
    densThree_eq_bare 8 iNu iLabels_eval_four
      (by rw [e]; exact gGauss_ne_zero 4 (iUX_one_pos hα)),
    facT_f3i, e, ek, iTerm_one 4 hα]
  rfl

/-- **The factor of `iTerm .one false 4` in the link of f3i**: the common factor `1/3072` of the ten
families times the factor of the Schwinger integrals is `iConst 4 = 1/6144`. -/
theorem linkConst_f3i : setEConst 4 * facT iNu = iConst 4 ∧ iConst 4 = ((1 / 6144 : ℝ) : ℂ) :=
  ⟨by rw [facT_f3i, iConst, mul_one_div], by rw [iConst, setEConst_four]; norm_num⟩

/-- **The link of f3i, from the contour part.** The value of the diagrams of f3i is
`iConst 4 = 1/6144` times the regulated integral of `iTerm .one false 4`. The hypothesis `H` is
proved in `contourForm`. -/
theorem familyDiagLink_f3i_of_contour {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ 8) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = iConst 4 *
      ∫ α in posT 7, (setERegulator (phT 7) P₀.m (mγ, Λ) α : ℂ) * iTerm .one false 4 α) :
    FamilyDiagLink P₀ 8 a := by
  rw [← linkConst_f3i.1] at ha
  exact familyDiagLink_of_bare famTable_f3i labelOk_f3i he hm H
    (fun α hα => by rw [densThree_f3i hα, facT_f3i]) ha

end QED.ChainProof.SetEThree

end
