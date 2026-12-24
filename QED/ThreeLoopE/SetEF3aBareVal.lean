/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBareMasters
public import QED.ThreeLoopE.SetEBareVal
public import QED.ThreeLoopE.SetEF3aMasters
public import QED.ThreeLoopE.SetEF3aSharpLift
public import QED.ThreeLoopE.SetEF3aValLabels
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The value of the unsubtracted density of `f3a`

* `hasVal_aRho`: the density `aTerm .one`, integrated over the five electron parameters, has as
  value the target value of `f3a`.
* `hasVal_aRho_masters`: this value in the physical masters, for `d > 4`.
-/

public section

open Complex Filter MeasureTheory QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.ThreeLoopD
open QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3a
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem f3a_gU (β : Fin 9 → ℝ) : gU aLine β = ZPoly.eval f3aU9 β := by
  simp [gU, gMat, aLine, Matrix.det_fin_three, Fin.sum_univ_succ, f3aU9, mono,
    Fin.prod_univ_succ]
  ring

private theorem f3a_gF (β : Fin 9 → ℝ) : gF aLine aExt β = ZPoly.eval f3aΦ9 β := by
  simp [gF, gVec, gMat, aLine, aExt, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f3aΦ9,
    mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

/-- **The value of the unsubtracted density of `f3a`**, integrated over the electron parameters. -/
theorem hasVal_aRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 5), aTerm .one d (Fin.append a y))
      (setETargetValue f3a f3aTarget f3aVal d) := by
  have h := hasVal_liftRho (q := 5) f3aSplit9 rfl f3a_gU f3a_gF (c := 4) (by decide)
    (by decide +kernel) (ν := aNu) (by decide) (pow_castLE f3aSplit9 rfl (by decide))
    (labels := aLabels) (νL := [1, 1, 1, 2, 2, 2, 2, 2, 0]) (by decide +kernel) aLiftSign
    (f := aTerm .one d) (fun α hα => by
      have hp : mellinZeroExtend f3aSplit9.g α = aPad α := by
        rw [extend_castLE f3aSplit9 rfl]; funext b; fin_cases b <;> rfl
      have hk (t : List ℤ) : gPow [1, 1, 1, 2, 2, 2, 2, 2, 0] t = aLiftPow t := by
        funext i; fin_cases i <;> rfl
      simp only [hp, hk]; exact aTerm_one d hα) hd h4
  rwa [f3aVal_labels hd, show ∏ i, Gamma (aNu i) = 1 by simp [Fin.prod_univ_succ, aNu],
    one_mul] at h

/-- **The density of `f3a`, integrated over the electron parameters, in the masters**, for real
`ε → 0`, `ε < 0`, with `4 - 2 ε` irrational.
**Conditional** on the numerator relations `f3aNumRels` for `f3aVal`. -/
theorem hasVal_aRho_masters : ∀ᶠ ε in irrNearNeg,
    (∀ e ∈ f3aNumRels, LinComb.eval (fun l => f3aVal (toVec f3a.nProp l) (4 - 2 * ε))
      (4 - 2 * ε) e.1 = 0) →
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 5), aTerm .one (4 - 2 * ε) (Fin.append a y))
      (Gamma (1 + ε) ^ 3 *
        (-setECoeff f3aMasters f3aDen 0 (4 - 2 * ε) * setEPhysicalMasters.I18 ε
        + setECoeff f3aMasters f3aDen 1 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        + setECoeff f3aMasters f3aDen 2 (4 - 2 * ε) * setEPhysicalMasters.I15 ε
        + setECoeff f3aMasters f3aDen 3 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        - setECoeff f3aMasters f3aDen 4 (4 - 2 * ε) * setEPhysicalMasters.I10 ε
        + setECoeff f3aMasters f3aDen 5 (4 - 2 * ε) * setEPhysicalMasters.I12 ε
        + setECoeff f3aMasters f3aDen 6 (4 - 2 * ε) * setEPhysicalMasters.I7 ε
        + setECoeff f3aMasters f3aDen 7 (4 - 2 * ε) * setEPhysicalMasters.I13 ε
        + setECoeff f3aMasters f3aDen 8 (4 - 2 * ε) * setEPhysicalMasters.I3 ε
        - setECoeff f3aMasters f3aDen 9 (4 - 2 * ε) * setEPhysicalMasters.I8 ε)) := by
  filter_upwards [hasVal_irrNearNeg
      (f := fun d a => ∫ y in orth (Fin 5), aTerm .one d (Fin.append a y))
      (v := fun d => setETargetValue f3a f3aTarget f3aVal d) hasVal_aRho,
    irrNearNeg_le (eventually_eval_ne_zero f3aDen_ne_zero), irrNearNeg_le f3aVal_I18,
    irrNearNeg_le f3aVal_I16, irrNearNeg_le f3aVal_I15, irrNearNeg_le f3aVal_I14,
    irrNearNeg_le f3aVal_I10, irrNearNeg_le f3aVal_I12, irrNearNeg_le f3aVal_I7,
    irrNearNeg_le f3aVal_I13, irrNearNeg_le f3aVal_I3, irrNearNeg_le f3aVal_I8]
    with ε ⟨hd, h⟩ hq h18 h16 h15 h14 h10 h12 h7 h13 h3 h8
  intro hn
  simp only [setETargetValue] at h
  rw [f3aVal_reduction hd hq hn, sum_masters (ls := [
    [0, 0, 0, 1, 0, 1, 0, 1, 0], [1, 1, 0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 1, 1, 1, 0, 1, 0],
    [1, 0, 1, 0, 1, 0, 1, 0, 0], [1, 1, 1, 0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 0, 0],
    [1, 1, 1, 1, 1, 0, 1, 0, 0], [0, 0, 0, 1, 1, 0, 1, 1, 0], [1, 0, 1, 1, 1, 0, 1, 1, 0],
    [0, 0, 0, 1, 1, 1, 1, 1, 0]])
    (by decide +kernel) _ _ fun l => f3aVal (toVec f3a.nProp l) _] at h
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, zero_add, Nat.reduceAdd] at h
  rw [h18 hd, h16 hd, h15 hd, h14 hd, h10 hd, h12 hd, h7 hd, h13 hd, h3 hd, h8 hd] at h
  convert h using 1
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

end QED.ThreeLoopE
