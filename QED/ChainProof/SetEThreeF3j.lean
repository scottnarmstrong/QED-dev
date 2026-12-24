/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEThreeFamily
public import QED.ThreeLoopE.SetEF3jSharpLimit
import QED.ThreeLoopE.SetEF3jLift
import QED.ThreeLoopE.SetETraceCompletionHIJ
import Mathlib.Tactic.FinCases

/-!
# The link of f3j up to the contour part, and its factor

The family f3j has the lines `ν = (1, 1, 1, 3, 3, 2)`. The Schwinger integrals of the two cubed
denominators give `1 / Γ(3)² = 1/4`.

* `densThree_f3j`: the density of the link is `1/4 * jBare 4`.
* `linkConst_f3j`: the factor of `jBare 4` in the link is `jConst 4 = 1/12288`.
* `familyDiagLink_f3j_of_contour`: the link, from `ContourForm P₀ 9`, which
  `contourForm` proves in `SetEThreeContour.lean`.
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.Algebra.IBPCert QED.ThreeLoopE.SetETrace QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3j
open QED.ThreeLoopE.SetEShp (setERegulator setEConst)
open QED.ChainProof.SetEFixed

namespace QED.ChainProof.SetEThree

theorem famTable_f3j : FamTable 9 jNu :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem labelOk_f3j : (labelsThree 9).all (labelOkT jNu) = true := by decide +kernel

/-- The factor of the Schwinger integrals of f3j: `1 / (Γ(3) Γ(3))`. -/
theorem facT_f3j : facT jNu = 1 / 4 := by
  simp [facT, jNu, Fin.prod_univ_succ]
  norm_num

/-- `jLine` with integer entries. -/
def jLineZ : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- `jExt` with integer entries. -/
def jExtZ : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0, 0]

/-- The routing of the trace and the one of `jBare` have the same Gaussian integral. -/
theorem gGauss_f3j (d : ℂ) : gGauss (lineCo 9) (extCo 9) d = jGauss d := by
  have hL : ∀ i a, (jLineZ i a : ℝ) = jLine i a := fun i a => by
    fin_cases i <;> fin_cases a <;> simp [jLineZ, jLine]
  have he : ∀ i, (jExtZ i : ℝ) = jExt i := fun i => by fin_cases i <;> simp [jExtZ, jExt]
  have hM : gMat jLineZ = jMat := by funext β; simp only [gMat, jMat, hL]
  have hV : gVec jLineZ jExtZ = jVec := by funext β a; simp only [gVec, jVec, hL, he]
  rw [gGauss_of_lines 9 (L := jLineZ) (e := jExtZ) (by decide) (by decide)]
  funext β
  simp only [gGauss, jGauss, gU, gF, jU9, jF9, hM, hV]

/-- The insertions of `jLiftNum` in the order of `gInsPow`. -/
theorem jInsPow_eq_gInsPow (k : Fin 9 → ℕ) {β : Fin 9 → ℝ} (hβ : β ∈ gaussDom) :
    jInsPow k (jGauss 4) β = gInsPow k (jGauss 4) β := by
  rw [← gGauss_f3j, ← foldr_gIns_eq_gInsPow 9 k (l := [5, 4, 3, 2, 1, 0, 8, 7, 6]) (by decide) hβ]
  rfl

/-- The scaleless labels of f3j vanish at `d = 4`. -/
theorem f3jTarget_eval_four (J : List ℤ → ℂ) :
    LinComb.eval J 4 QED.ThreeLoopE.SetECert.f3jTarget = LinComb.eval J 4 (labelsThree 9) := by
  refine Eq.trans ?_ (Check.eval_rApp J 4 _ f3jScalelessRemainder).symm
  rw [← f3jScalelessCompletion_four]
  exact (add_zero _).symm

/-- **The density of the link of f3j is `1/4` times `jBare 4`.** -/
theorem densThree_f3j {α : Fin 6 → ℝ} (hα : α ∈ posT 6) :
    densThree 9 extT (wT jNu) (fun t => (sgT t : ℂ)) (kkT jNu) (gGauss (lineCo 9) (extCo 9) 4) α =
      1 / 4 * jBare 4 α := by
  have e : extT α = jExtend α := by funext i; fin_cases i <;> rfl
  have ek : kkT jNu = jLiftPow := by funext t i; fin_cases i <;> rfl
  have hd : jExtend α ∈ gaussDom := e ▸ famTable_f3j.extT_mem hα
  rw [gGauss_f3j, densThree_eq_bare 9 jNu f3jTarget_eval_four
      (by rw [e]; exact jGauss_ne_zero 4 (by rw [jU9_extend]; exact jU_pos hα)),
    facT_f3j, e, ek, jBare, ← jLiftNum_eq_jMean 4 hα, jLiftNum]
  simp only [jInsPow_eq_gInsPow _ hd]
  rw [show jGauss 4 (jExtend α) = (jU α : ℂ) ^ (-(4 : ℂ) / 2) *
    (Real.exp (-(jF α / jU α)) : ℂ) by rw [jGauss, jU9_extend, jF9_extend], ← mul_assoc (∏ i, _)]
  rfl

/-- **The factor of `jBare 4` in the link of f3j**: the common factor `1/3072` of the ten families
times the factor of the Schwinger integrals is `jConst 4 = 1/12288`. -/
theorem linkConst_f3j : setEConst 4 * facT jNu = jConst 4 ∧ jConst 4 = ((1 / 12288 : ℝ) : ℂ) :=
  ⟨by rw [facT_f3j, jConst, mul_one_div], jConst_four⟩

/-- **The link of f3j, from the contour part.** The value of the diagrams of f3j is
`jConst 4 = 1/12288` times the regulated integral of `jBare 4`. The hypothesis `H` is
proved in `contourForm`. -/
theorem familyDiagLink_f3j_of_contour {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (H : ContourForm P₀ 9) {a : ℝ → ℝ → ℝ}
    (ha : ∀ mγ Λ, 0 < mγ → mγ < Λ → mγ < 2 * P₀.m → (a mγ Λ : ℂ) = jConst 4 *
      ∫ α in jdOrth, (setERegulator jPhotons P₀.m (mγ, Λ) α : ℂ) * jBare 4 α) :
    FamilyDiagLink P₀ 9 a := by
  have e1 : jdOrth = posT 6 := Set.ext fun _ => mem_jdOrth
  have e2 : jPhotons = phT 6 := by decide
  rw [e1, e2, ← linkConst_f3j.1] at ha
  exact familyDiagLink_of_bare famTable_f3j labelOk_f3j he hm H
    (fun α hα => by rw [densThree_f3j hα, facT_f3j]) ha

end QED.ChainProof.SetEThree

end
