/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBareMasters
public import QED.ThreeLoopE.SetEBareVal
public import QED.ThreeLoopE.SetEF3bMasters
public import QED.ThreeLoopE.SetEF3bValLabels
public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopE.SetEFamilyKit

/-!
# The value of the unsubtracted density of `f3b`

* `hasVal_bRho`: the density `bBare`, integrated over the four electron parameters, has as value
  twice the target value of `f3b`. Here `2 = ∏ Γ(νᵢ)`.
* `hasVal_bRho_masters`: this value in the physical masters, for `d > 4`.
-/

public section

open Complex Filter MeasureTheory QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.ThreeLoopD
open QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3b
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem f3b_gU (β : Fin 9 → ℝ) : gU bLine β = ZPoly.eval f3bU9 β := by
  simp [gU, gMat, bLine, Matrix.det_fin_three, Fin.sum_univ_succ, f3bU9, mono,
    Fin.prod_univ_succ]
  ring

private theorem f3b_gF (β : Fin 9 → ℝ) : gF bLine bExt β = ZPoly.eval f3bΦ9 β := by
  simp [gF, gVec, gMat, bLine, bExt, Matrix.adjugate_fin_three, Fin.sum_univ_succ, f3bΦ9,
    mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

/-- **The value of the unsubtracted density of `f3b`**, integrated over the electron parameters. -/
theorem hasVal_bRho {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 4), bBare d (Fin.append a y))
      (2 * setETargetValue f3b f3bTarget f3bVal d) := by
  have h := hasVal_liftRho (q := 4) f3bSplit9 rfl f3b_gU f3b_gF (c := 3) (by decide)
    (by decide +kernel) (ν := bNu) (by decide) (pow_castLE f3bSplit9 rfl (by decide))
    (labels := bLabels) (νL := bNuL) (by decide +kernel) bLiftSign
    (f := bBare d) (fun α _ => by
      have hp : mellinZeroExtend f3bSplit9.g α = bPad α := by
        rw [extend_castLE f3bSplit9 rfl]; funext b; fin_cases b <;> rfl
      rw [hp]; rfl) hd h4
  rwa [f3bVal_labels hd, show ∏ i, Gamma (bNu i) = 2 by
    simp [Fin.prod_univ_succ, bNu, Nat.factorial]] at h

/-- **The density of `f3b`, integrated over the electron parameters, in the masters**, for real
`ε → 0`, `ε < 0`, with `4 - 2 ε` irrational. -/
theorem hasVal_bRho_masters : ∀ᶠ ε in irrNearNeg,
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 4), bBare (4 - 2 * ε) (Fin.append a y))
      (2 * (Gamma (1 + ε) ^ 3 *
        (setECoeff f3bMasters f3bDen 0 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        - setECoeff f3bMasters f3bDen 1 (4 - 2 * ε) * setEPhysicalMasters.I18 ε
        + setECoeff f3bMasters f3bDen 2 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        - setECoeff f3bMasters f3bDen 3 (4 - 2 * ε) * setEPhysicalMasters.I10 ε
        + setECoeff f3bMasters f3bDen 4 (4 - 2 * ε) * setEPhysicalMasters.I12 ε
        + setECoeff f3bMasters f3bDen 5 (4 - 2 * ε) * setEPhysicalMasters.I7 ε
        + setECoeff f3bMasters f3bDen 6 (4 - 2 * ε) * setEPhysicalMasters.I15 ε))) := by
  filter_upwards [hasVal_irrNearNeg
      (f := fun d a => ∫ y in orth (Fin 4), bBare d (Fin.append a y))
      (v := fun d => 2 * setETargetValue f3b f3bTarget f3bVal d) hasVal_bRho,
    irrNearNeg_le (eventually_eval_ne_zero f3bDen_ne_zero), irrNearNeg_le f3bVal_I16,
    irrNearNeg_le f3bVal_I18, irrNearNeg_le f3bVal_I14, irrNearNeg_le f3bVal_I10,
    irrNearNeg_le f3bVal_I12, irrNearNeg_le f3bVal_I7, irrNearNeg_le f3bVal_I15]
    with ε ⟨hd, h⟩ hq h16 h18 h14 h10 h12 h7 h15
  simp only [setETargetValue] at h
  rw [f3bVal_reduction hd hq, sum_masters (ls := [
    [0, 1, 1, 1, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 1, 0, 0],
    [1, 1, 1, 0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 1, 0, 1, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0, 0],
    [0, 0, 0, 1, 1, 1, 1, 0, 0]])
    (by decide +kernel) _ _ fun l => f3bVal (toVec f3b.nProp l) _] at h
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, zero_add, Nat.reduceAdd] at h
  rw [h16 hd, h18 hd, h14 hd, h10 hd, h12 hd, h7 hd, h15 hd] at h
  convert h using 1
  simp only [setEPhysicalMasters, setDPhysicalMasters]
  ring

end QED.ThreeLoopE
