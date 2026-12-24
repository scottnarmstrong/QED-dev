/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBareMasters
public import QED.ThreeLoopE.SetEBareVal
public import QED.ThreeLoopE.SetEF3gMasters
public import QED.ThreeLoopE.SetEF3gSharpLift
public import QED.ThreeLoopE.SetEF3gValLabels
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The value of the unsubtracted density of `f3g`

* `hasVal_fgRho`: the density `fgTerm .one`, integrated over the four electron parameters, has as
  value twice the target value of `f3g`. Here `2 = ∏ Γ(νᵢ)`.
* `hasVal_fgRho_masters`: this value in the physical masters, for `d > 4`.
-/

public section

open Complex Filter MeasureTheory QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.ThreeLoopD
open QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3g
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem f3g_gU (β : Fin 9 → ℝ) : gU fgLine β = ZPoly.eval f3gU9 β := by
  simp [gU, gMat, fgLine, Matrix.det_fin_three, Fin.sum_univ_succ, f3gU9, mono,
    Fin.prod_univ_succ]
  ring

private theorem f3g_gF (β : Fin 9 → ℝ) : gF fgLine fgExt β = ZPoly.eval f3gΦ9 β := by
  simp [gF, gVec, gMat, fgLine, fgExt, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f3gΦ9,
    mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

/-- **The value of the unsubtracted density of `f3g`**, integrated over the electron parameters. -/
theorem hasVal_fgRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 4), fgTerm .one d (Fin.append a y))
      (2 * setETargetValue f3g f3gTarget f3gVal d) := by
  have h := hasVal_liftRho (q := 4) f3gSplit9 rfl f3g_gU f3g_gF (c := 3) (by decide)
    (by decide +kernel) (ν := fgNu) (by decide) (pow_castLE f3gSplit9 rfl (by decide))
    (labels := fgLabels) (νL := fgNuL) (by decide +kernel) fgLiftSign
    (f := fgTerm .one d) (fun α hα => by
      have hp : mellinZeroExtend f3gSplit9.g α = fgPad α := by
        rw [extend_castLE f3gSplit9 rfl]; funext b; fin_cases b <;> rfl
      rw [hp]; exact fgTerm_one d hα) hd h4
  rwa [f3gVal_labels hd, show ∏ i, Gamma (fgNu i) = 2 by
    simp [Fin.prod_univ_succ, fgNu, Nat.factorial]] at h

/-- **The density of `f3g`, integrated over the electron parameters, in the masters**, for real
`ε → 0`, `ε < 0`, with `4 - 2 ε` irrational.
**Conditional** on the numerator relations `f3gNumRels` for `f3gVal`. -/
theorem hasVal_fgRho_masters : ∀ᶠ ε in irrNearNeg,
    (∀ e ∈ f3gNumRels, LinComb.eval (fun l => f3gVal (toVec f3g.nProp l) (4 - 2 * ε))
      (4 - 2 * ε) e.1 = 0) →
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 4), fgTerm .one (4 - 2 * ε) (Fin.append a y))
      (2 * (Gamma (1 + ε) ^ 3 *
        (setECoeff f3gMasters f3gDen 0 (4 - 2 * ε) * setEPhysicalMasters.I17 ε
        + setECoeff f3gMasters f3gDen 1 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        - setECoeff f3gMasters f3gDen 2 (4 - 2 * ε) * setEPhysicalMasters.I18 ε
        + setECoeff f3gMasters f3gDen 3 (4 - 2 * ε) * setEPhysicalMasters.I12 ε
        + setECoeff f3gMasters f3gDen 4 (4 - 2 * ε) * setEPhysicalMasters.I6 ε
        + setECoeff f3gMasters f3gDen 5 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        + setECoeff f3gMasters f3gDen 6 (4 - 2 * ε) * setEPhysicalMasters.I15 ε))) := by
  filter_upwards [hasVal_irrNearNeg
      (f := fun d a => ∫ y in orth (Fin 4), fgTerm .one d (Fin.append a y))
      (v := fun d => 2 * setETargetValue f3g f3gTarget f3gVal d) hasVal_fgRho,
    irrNearNeg_le (eventually_eval_ne_zero f3gDen_ne_zero), irrNearNeg_le f3gVal_I17,
    irrNearNeg_le f3gVal_I14, irrNearNeg_le f3gVal_I18, irrNearNeg_le f3gVal_I12,
    irrNearNeg_le f3gVal_I6, irrNearNeg_le f3gVal_I16, irrNearNeg_le f3gVal_I15]
    with ε ⟨hd, h⟩ hq h17 h14 h18 h12 h6 h16 h15
  intro hn
  simp only [setETargetValue] at h
  rw [f3gVal_reduction hd hq hn, sum_masters (ls := [
    [1, 1, 1, 0, 0, 1, 0, 0, 0], [0, 1, 1, 1, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 0, 1, 1, 0, 0], [1, 1, 1, 1, 0, 1, 1, 0, 0], [1, 1, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 1, 1, 1, 1, 0, 0]])
    (by decide +kernel) _ _ fun l => f3gVal (toVec f3g.nProp l) _] at h
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, zero_add, Nat.reduceAdd] at h
  rw [h17 hd, h14 hd, h18 hd, h12 hd, h6 hd, h16 hd, h15 hd] at h
  convert h using 1
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

end QED.ThreeLoopE
