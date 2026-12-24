/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBareMasters
public import QED.ThreeLoopE.SetEBareVal
public import QED.ThreeLoopE.SetEF3jMasters
public import QED.ThreeLoopE.SetEF3jValLabels
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEF3jLift
import QED.ThreeLoopE.SetEFamilyKit
import QED.ThreeLoopE.SetEInsPerm

/-!
# The value of the unsubtracted density of `f3j`

* `hasVal_jRho`: the density `jBare`, integrated over the three electron parameters, has as value
  four times the target value of `f3j`. Here `4 = ∏ Γ(νᵢ)`.
* `hasVal_jRho_masters`: this value in the physical masters, for `d > 4`.

`f3j` has its own Gaussian integral `jGauss`, with real line data, and its own order of the
insertions; `jInsPow_eq` gives the insertions `gInsPow` for every `d`.
-/

public section

open Complex Filter MeasureTheory QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.ThreeLoopD
open QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3j
open QED.DimReg.TwoLoopSESector (Irr)
open scoped ContDiff

namespace QED.ThreeLoopE

/-- `jLine` with integer entries. -/
private def lineZ : Fin 9 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

/-- `jExt` with integer entries. -/
private def extZ : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 1, 0, 0, 0]

private theorem gGauss_eq_jGauss (d : ℂ) : gGauss lineZ extZ d = jGauss d := by
  have hL : ∀ i a, (lineZ i a : ℝ) = jLine i a := fun i a => by
    fin_cases i <;> fin_cases a <;> simp [lineZ, jLine]
  have he : ∀ i, (extZ i : ℝ) = jExt i := fun i => by fin_cases i <;> simp [extZ, jExt]
  have hM : gMat lineZ = jMat := by funext β; simp only [gMat, jMat, hL]
  have hV : gVec lineZ extZ = jVec := by funext β a; simp only [gVec, jVec, hL, he]
  funext β
  simp only [gGauss, jGauss, gU, gF, jU9, jF9, hM, hV]

private theorem contDiffOn_jGauss (d : ℂ) : ContDiffOn ℝ ∞ (jGauss d) jDom := by
  have hU := contDiff_jU9.contDiffOn (s := jDom)
  have h0 : ∀ β ∈ jDom, jU9 β ≠ 0 := fun β hβ => ne_of_gt hβ
  have hF : ContDiffOn ℝ ∞ jF9 jDom := by
    have hN (i j k : Fin 6) := (((contDiff_jAdj i).mul (contDiff_jb 0)).add
      ((contDiff_jAdj j).mul (contDiff_jb 1))).add ((contDiff_jAdj k).mul (contDiff_jb 2))
    rw [show jF9 = _ from funext jF9_eq]
    refine (ContDiff.sum fun a _ => (contDiff_jb a).mul ?_).contDiffOn
    fin_cases a
    exacts [hN 0 1 2, hN 1 3 4, hN 2 4 5]
  have hof : ContDiff ℝ ∞ fun r : ℝ => (r : ℂ) := ofRealCLM.contDiff
  refine (((hof.comp_contDiffOn (hU.log h0)).mul (contDiffOn_const (c := -d / 2))).cexp.mul
    (hof.comp_contDiffOn (hF.div hU h0).neg.exp)).congr fun β hβ => ?_
  rw [jGauss, cpow_def_of_ne_zero (ofReal_ne_zero.2 (h0 β hβ)), ← ofReal_log (le_of_lt hβ)]
  rfl

/-- The insertions of `jLiftNum` in the order of `gInsPow`, for every `d`. -/
private theorem jInsPow_eq (d : ℂ) (k : Fin 9 → ℕ) {β : Fin 9 → ℝ} (hβ : β ∈ jDom) :
    jInsPow k (jGauss d) β = gInsPow k (jGauss d) β :=
  foldr_gIns_perm isOpen_jDom (contDiffOn_jGauss d) k (l := [5, 4, 3, 2, 1, 0, 8, 7, 6])
    (l' := List.finRange 9) (by decide) hβ

private theorem f3j_gU (β : Fin 9 → ℝ) : gU lineZ β = ZPoly.eval f3jU9 β := by
  simp [gU, gMat, lineZ, Matrix.det_fin_three, Fin.sum_univ_succ, f3jU9, mono, Fin.prod_univ_succ]
  ring

private theorem f3j_gF (β : Fin 9 → ℝ) : gF lineZ extZ β = ZPoly.eval f3jΦ9 β := by
  simp [gF, gVec, gMat, lineZ, extZ, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f3jΦ9, mono,
    Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

/-- **The value of the unsubtracted density of `f3j`**, integrated over the electron parameters. -/
theorem hasVal_jRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 3), jBare d (Fin.append a y))
      (4 * setETargetValue f3j f3jTarget f3jVal d) := by
  have h := hasVal_liftRho (q := 3) f3jSplit9 rfl f3j_gU f3j_gF (c := 2) (by decide)
    (by decide +kernel) (ν := jNu) (by decide) (pow_castLE f3jSplit9 rfl (by decide))
    (labels := f3jTarget) (νL := [1, 1, 1, 3, 3, 2, 0, 0, 0]) (by decide +kernel) jLiftSign
    (f := jBare d) (fun α hα => by
      have hp : mellinZeroExtend f3jSplit9.g α = jExtend α := by
        rw [extend_castLE f3jSplit9 rfl]; funext b; fin_cases b <;> rfl
      have hk (t : List ℤ) : gPow [1, 1, 1, 3, 3, 2, 0, 0, 0] t = jLiftPow t := by
        funext i; fin_cases i <;> rfl
      have hu : jExtend α ∈ jDom := (jU_pos hα).trans_eq (jU9_extend α).symm
      rw [hp, gGauss_eq_jGauss, jBare, ← jLiftNum_eq_jMean _ hα, jLiftNum]
      simp only [hk, jInsPow_eq _ _ hu]
      rw [mul_assoc (∏ i, _), show jGauss d (jExtend α) = (jU α : ℂ) ^ (-(d : ℂ) / 2) *
        (Real.exp (-(jF α / jU α)) : ℂ) by rw [jGauss, jU9_extend, jF9_extend]]) hd h4
  rwa [f3jVal_labels, show ∏ i, Gamma (jNu i) = 4 by
    simp [Fin.prod_univ_succ, jNu, Nat.factorial]; norm_num] at h

/-- **The density of `f3j`, integrated over the electron parameters, in the masters**, for real
`ε → 0`, `ε < 0`, with `4 - 2 ε` irrational. -/
theorem hasVal_jRho_masters : ∀ᶠ ε in irrNearNeg,
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 3), jBare (4 - 2 * ε) (Fin.append a y))
      (4 * (Gamma (1 + ε) ^ 3 *
        (-setECoeff f3jMasters f3jDen 0 (4 - 2 * ε) * setEPhysicalMasters.I18 ε
        + setECoeff f3jMasters f3jDen 1 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        + setECoeff f3jMasters f3jDen 2 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        + setECoeff f3jMasters f3jDen 3 (4 - 2 * ε) * setEPhysicalMasters.I17 ε))) := by
  filter_upwards [hasVal_irrNearNeg
      (f := fun d a => ∫ y in orth (Fin 3), jBare d (Fin.append a y))
      (v := fun d => 4 * setETargetValue f3j f3jTarget f3jVal d) hasVal_jRho,
    irrNearNeg_le (eventually_eval_ne_zero f3jDen_ne_zero), irrNearNeg_le f3jVal_I18,
    irrNearNeg_le f3jVal_I14, irrNearNeg_le f3jVal_I16, irrNearNeg_le f3jVal_I17]
    with ε ⟨hd, h⟩ hq h18 h14 h16 h17
  simp only [setETargetValue] at h
  rw [f3jVal_reduction hd hq, sum_masters (ls := [
    [0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 1, 1, 1, 0, 1, 0, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0, 0],
    [1, 1, 1, 0, 0, 1, 0, 0, 0]])
    (by decide +kernel) _ _ fun l => f3jVal (toVec f3j.nProp l) _] at h
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, zero_add, Nat.reduceAdd] at h
  rw [h18 hd, h14 hd, h16 hd, h17 hd] at h
  convert h using 1
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

end QED.ThreeLoopE
