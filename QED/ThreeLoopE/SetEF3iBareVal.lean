/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBareMasters
public import QED.ThreeLoopE.SetEBareVal
public import QED.ThreeLoopE.SetEF3iMasters
public import QED.ThreeLoopE.SetEF3iSharpLift
public import QED.ThreeLoopE.SetEF3iValLabels
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The value of the unsubtracted density of `f3i`

* `hasVal_iRho`: the density `iTerm .one false`, integrated over the four electron parameters, has
  as value twice the target value of `f3i`. Here `2 = ∏ Γ(νᵢ)`.
* `hasVal_iRho_masters`: this value in the physical masters, for `d > 4`.
-/

public section

open Complex Filter MeasureTheory QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.ThreeLoopD
open QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3i
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem f3i_gU (β : Fin 9 → ℝ) : gU iLine β = ZPoly.eval f3iU9 β := by
  simp [gU, gMat, iLine, Matrix.det_fin_three, Fin.sum_univ_succ, f3iU9, mono,
    Fin.prod_univ_succ]
  ring

private theorem f3i_gF (β : Fin 9 → ℝ) : gF iLine iExt β = ZPoly.eval f3iΦ9 β := by
  simp [gF, gVec, gMat, iLine, iExt, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f3iΦ9,
    mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

/-- **The value of the unsubtracted density of `f3i`**, integrated over the electron parameters. -/
theorem hasVal_iRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 4), iTerm .one false d (Fin.append a y))
      (2 * setETargetValue f3i f3iTarget f3iVal d) := by
  have h := hasVal_liftRho (q := 4) f3iSplit9 rfl f3i_gU f3i_gF (c := 4) (by decide)
    (by decide +kernel) (ν := iNu) (by decide) (pow_castLE f3iSplit9 rfl (by decide))
    (labels := iLabels) (νL := iNuL) (by decide +kernel) iLiftSign
    (f := iTerm .one false d) (fun α hα => by
      have hp : mellinZeroExtend f3iSplit9.g α = iPad α := by
        rw [extend_castLE f3iSplit9 rfl]; funext b; fin_cases b <;> rfl
      rw [hp]; exact iTerm_one d hα) hd h4
  rwa [f3iVal_labels hd, show ∏ i, Gamma (iNu i) = 2 by
    simp [Fin.prod_univ_succ, iNu, Nat.factorial]] at h

/-- **The density of `f3i`, integrated over the electron parameters, in the masters**, for real
`ε → 0`, `ε < 0`, with `4 - 2 ε` irrational.
**Conditional** on two values: that of the master `I₄` of `f3i`, and that of its numerator master,
which is `I₁₁` of LR96 in the basis of set (e) (`f3cLRI11`). -/
theorem hasVal_iRho_masters : ∀ᶠ ε in irrNearNeg,
    f3iVal (toVec f3i.nProp [1, 1, 1, 0, 1, 1, 1, 0, 0]) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I4 ε →
    f3iVal (toVec f3i.nProp [1, -1, 0, 0, 1, 1, 1, 0, 0]) (4 - 2 * ε) = Gamma (1 + ε) ^ 3 *
      (4 / 3 * setEPhysicalMasters.I12 ε
        - (2 * (4 - 2 * ε) - 5) / (3 * (4 - 2 * ε - 2)) * setEPhysicalMasters.I14 ε
        - setEPhysicalMasters.I18 ε / 6) →
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 4), iTerm .one false (4 - 2 * ε) (Fin.append a y))
      (2 * (Gamma (1 + ε) ^ 3 *
        (setECoeff f3iMasters f3iDen 0 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        + setECoeff f3iMasters f3iDen 1 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        - setECoeff f3iMasters f3iDen 2 (4 - 2 * ε) * setEPhysicalMasters.I10 ε
        - setECoeff f3iMasters f3iDen 3 (4 - 2 * ε) * setEPhysicalMasters.I18 ε
        + setECoeff f3iMasters f3iDen 4 (4 - 2 * ε) * setEPhysicalMasters.I17 ε
        + setECoeff f3iMasters f3iDen 5 (4 - 2 * ε) * setEPhysicalMasters.I12 ε
        + setECoeff f3iMasters f3iDen 6 (4 - 2 * ε) * (4 / 3 * setEPhysicalMasters.I12 ε
          - (2 * (4 - 2 * ε) - 5) / (3 * (4 - 2 * ε - 2)) * setEPhysicalMasters.I14 ε
          - setEPhysicalMasters.I18 ε / 6)
        + setECoeff f3iMasters f3iDen 7 (4 - 2 * ε) * setEPhysicalMasters.I4 ε
        + setECoeff f3iMasters f3iDen 8 (4 - 2 * ε) * setEPhysicalMasters.I13 ε))) := by
  filter_upwards [hasVal_irrNearNeg
      (f := fun d a => ∫ y in orth (Fin 4), iTerm .one false d (Fin.append a y))
      (v := fun d => 2 * setETargetValue f3i f3iTarget f3iVal d) hasVal_iRho,
    irrNearNeg_le (eventually_eval_ne_zero f3iDen_ne_zero), irrNearNeg_le f3iVal_I16,
    irrNearNeg_le f3iVal_I14, irrNearNeg_le f3iVal_I10, irrNearNeg_le f3iVal_I18,
    irrNearNeg_le f3iVal_I17, irrNearNeg_le f3iVal_I12, irrNearNeg_le f3iVal_I13]
    with ε ⟨hd, h⟩ hq h16 h14 h10 h18 h17 h12 h13
  intro h4 h11
  simp only [setETargetValue] at h
  rw [f3iVal_reduction hd hq, sum_masters (ls := [
    [1, 1, 0, 0, 1, 0, 1, 0, 0], [0, 1, 1, 0, 1, 0, 1, 0, 0], [1, 1, 1, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 1, 1, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 1, 1, 1, 0, 0],
    [1, -1, 0, 0, 1, 1, 1, 0, 0], [1, 1, 1, 0, 1, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 1, 0, 0]])
    (by decide +kernel) _ _ fun l => f3iVal (toVec f3i.nProp l) _] at h
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, zero_add, Nat.reduceAdd] at h
  rw [h16 hd, h14 hd, h10 hd, h18 hd, h17 hd, h12 hd, h11, h4, h13 hd] at h
  convert h using 1
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

end QED.ThreeLoopE
