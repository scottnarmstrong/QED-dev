/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBareMasters
public import QED.ThreeLoopE.SetEBareVal
public import QED.ThreeLoopE.SetEF3dMasters
public import QED.ThreeLoopE.SetEF3dLift
public import QED.ThreeLoopE.SetEF3dValLabels
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The value of the unsubtracted density of `f3d`

* `hasVal_dRho`: the density `dTerm .one`, integrated over the five electron parameters, has as
  value the target value of `f3d`.
* `hasVal_dRho_masters`: this value in the physical masters, for `d > 4`.
-/

public section

open Complex Filter MeasureTheory QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.ThreeLoopD
open QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3d
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem f3d_gU (β : Fin 9 → ℝ) : gU dLine β = ZPoly.eval f3dU9 β := by
  simp [gU, gMat, dLine, Matrix.det_fin_three, Fin.sum_univ_succ, f3dU9, mono,
    Fin.prod_univ_succ]
  ring

private theorem f3d_gF (β : Fin 9 → ℝ) : gF dLine dExt β = ZPoly.eval f3dΦ9 β := by
  simp [gF, gVec, gMat, dLine, dExt, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f3dΦ9,
    mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

/-- **The value of the unsubtracted density of `f3d`**, integrated over the electron parameters. -/
theorem hasVal_dRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 5), dTerm .one d (Fin.append a y))
      (setETargetValue f3d f3dTarget f3dVal d) := by
  have h := hasVal_liftRho (q := 5) f3dSplit9 rfl f3d_gU f3d_gF (c := 4) (by decide)
    (by decide +kernel) (ν := dNu) (by decide) (pow_castLE f3dSplit9 rfl (by decide))
    (labels := dLabels) (νL := dNuL) (by decide +kernel) dLiftSign
    (f := dTerm .one d) (fun α hα => by
      have hp : mellinZeroExtend f3dSplit9.g α = dPad α := by
        rw [extend_castLE f3dSplit9 rfl]; funext b; fin_cases b <;> rfl
      rw [hp]; exact dTerm_one d hα) hd h4
  rwa [f3dVal_labels hd, show ∏ i, Gamma (dNu i) = 1 by simp [Fin.prod_univ_succ, dNu],
    one_mul] at h

/-- **The density of `f3d`, integrated over the electron parameters, in the masters**, for real
`ε → 0`, `ε < 0`, with `4 - 2 ε` irrational.
**Conditional** on the physical value of the master `I₄` of `f3d`. -/
theorem hasVal_dRho_masters : ∀ᶠ ε in irrNearNeg,
    f3dVal (toVec f3d.nProp [1, 1, 1, 0, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I4 ε →
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 5), dTerm .one (4 - 2 * ε) (Fin.append a y))
      (Gamma (1 + ε) ^ 3 *
        (setECoeff f3dMasters f3dDen 0 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        - setECoeff f3dMasters f3dDen 1 (4 - 2 * ε) * setEPhysicalMasters.I18 ε
        + setECoeff f3dMasters f3dDen 2 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        - setECoeff f3dMasters f3dDen 3 (4 - 2 * ε) * setEPhysicalMasters.I10 ε
        + setECoeff f3dMasters f3dDen 4 (4 - 2 * ε) * setEPhysicalMasters.I12 ε
        + setECoeff f3dMasters f3dDen 5 (4 - 2 * ε) * setEPhysicalMasters.I7 ε
        + setECoeff f3dMasters f3dDen 6 (4 - 2 * ε) * setEPhysicalMasters.I15 ε
        + setECoeff f3dMasters f3dDen 7 (4 - 2 * ε) * setEPhysicalMasters.I17 ε
        + setECoeff f3dMasters f3dDen 8 (4 - 2 * ε) * setEPhysicalMasters.I6 ε
        - setECoeff f3dMasters f3dDen 9 (4 - 2 * ε) * setEPhysicalMasters.I9 ε
        + setECoeff f3dMasters f3dDen 10 (4 - 2 * ε) * setEPhysicalMasters.I5 ε
        + setECoeff f3dMasters f3dDen 11 (4 - 2 * ε) * setEPhysicalMasters.I4 ε
        + setECoeff f3dMasters f3dDen 12 (4 - 2 * ε) * setEPhysicalMasters.I2 ε
        + setECoeff f3dMasters f3dDen 13 (4 - 2 * ε) * setEPhysicalMasters.I13 ε
        - setECoeff f3dMasters f3dDen 14 (4 - 2 * ε) * setEPhysicalMasters.I8 ε)) := by
  filter_upwards [hasVal_irrNearNeg
      (f := fun d a => ∫ y in orth (Fin 5), dTerm .one d (Fin.append a y))
      (v := fun d => setETargetValue f3d f3dTarget f3dVal d) hasVal_dRho,
    irrNearNeg_le (eventually_eval_ne_zero f3dDen_ne_zero), irrNearNeg_le f3dVal_I16,
    irrNearNeg_le f3dVal_I18, irrNearNeg_le f3dVal_I14, irrNearNeg_le f3dVal_I10,
    irrNearNeg_le f3dVal_I12, irrNearNeg_le f3dVal_I7, irrNearNeg_le f3dVal_I15,
    irrNearNeg_le f3dVal_I17, irrNearNeg_le f3dVal_I6, irrNearNeg_le f3dVal_I9,
    irrNearNeg_le f3dVal_I5, irrNearNeg_le f3dVal_I2, irrNearNeg_le f3dVal_I13,
    irrNearNeg_le f3dVal_I8]
    with ε ⟨hd, h⟩ hq h16 h18 h14 h10 h12 h7 h15 h17 h6 h9 h5 h2 h13 h8
  intro h4
  simp only [setETargetValue] at h
  rw [f3dVal_reduction hd hq, sum_masters (ls := [
    [0, 1, 1, 1, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 1, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 0],
    [1, 1, 1, 0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0, 0],
    [0, 0, 0, 1, 1, 0, 1, 1, 0], [1, 1, 1, 0, 0, 1, 0, 0, 0], [1, 1, 1, 1, 0, 1, 0, 1, 0],
    [0, 1, 1, 1, 0, 1, 1, 0, 0], [0, 1, 1, 1, 0, 1, 1, 1, 0], [1, 1, 1, 0, 1, 1, 1, 0, 0],
    [0, 1, 1, 1, 1, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1, 1, 0]])
    (by decide +kernel) _ _ fun l => f3dVal (toVec f3d.nProp l) _] at h
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, zero_add, Nat.reduceAdd] at h
  rw [h16 hd, h18 hd, h14 hd, h10 hd, h12 hd, h7 hd, h15 hd, h17 hd, h6 hd, h9 hd, h5 hd, h4, h2 hd,
    h13 hd, h8 hd] at h
  convert h using 1
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

end QED.ThreeLoopE
