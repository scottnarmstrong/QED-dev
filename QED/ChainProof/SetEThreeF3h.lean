/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeFamily
public import QED.ThreeLoopE.SetEF3hSharpLift
import Mathlib.Tactic.FinCases

/-!
# The link of f3h up to the contour part, and its factor

The family f3h has the lines `ν = (1, 1, 1, 4, 2, 2)`. The Schwinger integrals give
`1 / (Γ(4) Γ(2) Γ(2)) = 1/6`.

* `schwinger_f3h`: the Schwinger form of f3h.
* `densThree_f3h`: the density of the link is `1/6` times the unsubtracted term `fhBare 4`.
* `linkConst_f3h`: the factor of `fhBare 4` in the link is `setEConst 4 / 6 = 1/18432`.
* `familyDiagLink_f3h_of_contour`: the link, from `ContourForm P₀ 7`, which
  `contourForm` proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3h
open QED.ThreeLoopE.SetEShp (setERegulator setEConst setEConst_four)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

theorem famTable_f3h : FamTable 7 fhNu :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem labelOk_f3h : (labelsThree 7).all (labelOkT fhNu) = true := by decide +kernel

/-- **The Schwinger form of f3h.** -/
theorem schwinger_f3h {P₀ : Params} (hm : 0 < P₀.m) : SchwingerForm P₀ 7 (phT 6) (posT 6) extT
    (wT fhNu) (fun t => (sgT t : ℂ)) (kkT fhNu) :=
  famTable_f3h.schwingerForm labelOk_f3h hm

/-- The factor of the Schwinger integrals of f3h: `1 / (Γ(4) Γ(2) Γ(2))`. -/
theorem facT_f3h : facT fhNu = 1 / 6 := by
  simp [facT, fhNu, Fin.prod_univ_succ, Nat.factorial]

/-- The labels of the density and of the trace agree at `d = 4`. -/
theorem fhLabels_eval_four (J : List ℤ → ℂ) :
    LinComb.eval J 4 fhLabels = LinComb.eval J 4 (labelsThree 7) := by
  have h : ∀ l m : LinComb,
      LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := fun l m => by
    induction l with
    | nil => simp
    | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]
  rw [fhLabels, h, f3hScalelessCompletion_four]
  exact (Check.eval_rApp ..).symm

/-- **The density of the link of f3h is `1/6` times `fhBare 4`.** -/
theorem densThree_f3h {α : Fin 6 → ℝ} (hα : α ∈ posT 6) :
    densThree 7 extT (wT fhNu) (fun t => (sgT t : ℂ)) (kkT fhNu) (gGauss (lineCo 7) (extCo 7) 4) α =
      1 / 6 * fhBare 4 α := by
  have e : extT α = fhPad α := by funext i; fin_cases i <;> rfl
  have ek : kkT fhNu = gPow fhNuL := by funext t i; fin_cases i <;> rfl
  rw [gGauss_of_lines 7 (L := fhLine) (e := fhExt) (by decide) (by decide),
    densThree_eq_bare 7 fhNu fhLabels_eval_four
      (by rw [e]; exact gGauss_ne_zero 4 (gU_fh_pos hα)),
    facT_f3h, e, ek, fhBare_eq 4 hα]
  rfl

/-- **The factor of `fhBare 4` in the link of f3h**: the common factor `1/3072` of the ten
families times the factor of the Schwinger integrals is `setEConst 4 / 6 = 1/18432`. -/
theorem linkConst_f3h :
    setEConst 4 * facT fhNu = setEConst 4 / 6 ∧ setEConst 4 / 6 = ((1 / 18432 : ℝ) : ℂ) :=
  ⟨by rw [facT_f3h, mul_one_div], by rw [setEConst_four]; norm_num⟩

/-- **The link of f3h, from the contour part.** The value of the diagrams of f3h is
`setEConst 4 / 6 = 1/18432` times the regulated integral of `fhBare 4`. The hypothesis `H` is
proved in `contourForm`. -/
theorem familyDiagLink_f3h_of_contour {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ 7) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = setEConst 4 / 6 *
      ∫ α in posT 6, (setERegulator (phT 6) P₀.m (mγ, Λ) α : ℂ) * fhBare 4 α) :
    FamilyDiagLink P₀ 7 a := by
  rw [← linkConst_f3h.1] at ha
  exact familyDiagLink_of_bare famTable_f3h labelOk_f3h he hm H
    (fun α hα => by rw [densThree_f3h hα, facT_f3h]) ha

end QED.ChainProof.SetEThree

end
