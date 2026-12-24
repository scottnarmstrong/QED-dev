/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBareVal
public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3cJ
public import QED.ThreeLoopE.SetEF3cLift

/-!
# The value of the unsubtracted density of `f3c`

* `f3cJ_labels`: the values `jetVal` at the labels of the density `cBare`, with its coefficients and
  signs, sum to the target value of `f3c`. The labels have nonpositive ninth power.
* `hasVal_cBare`: the density `cBare`, integrated over the five electron parameters, has as value
  the target value of `f3c`.
-/

public section

open Complex MeasureTheory QED.Algebra.IBPCert QED.DimReg QED.DimReg.DilVal QED.DimReg.F3cJet
open QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEGauss QED.ThreeLoopE.SetEF3c QED.ThreeLoopE.SetETrace
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem sum_ok : (cLabels.all fun t => decide (∑ b, toVec 9 t.1 b = t.1.sum)) = true := by
  decide +kernel

private theorem ninth_ok : ∀ t ∈ cLabels, vecGet (toVec f3c.nProp t.1) 8 ≤ 0 := by
  decide +kernel

/-- **The labels of the density of `f3c` sum to its target value**, at every irrational `d`. -/
theorem f3cJ_labels {d : ℂ} (hd : Irr d) :
    (cLabels.map fun t => Poly.eval d t.2 * (cLiftSign t.1 : ℂ) *
      f3cSplit9.jet.jetVal (toVec 9 t.1) d).sum = setETargetValue f3c f3cTarget f3cJ d := by
  rw [f3cSplit9.jet.certVal_labels cLabels (σ := cLiftSign) (fun _ => rfl) sum_ok d]
  refine (congrArg List.sum (List.map_congr_left fun t ht =>
    congrArg (Poly.eval d t.2 * ·) (f3cJ_of_ninth (ninth_ok t ht) d).symm)).trans ?_
  have h : (f3cScalelessCompletion.map fun t =>
      Poly.eval d t.2 * f3cJ (toVec f3c.nProp t.1) d).sum = 0 :=
    (LinComb.eval_eq_sum (fun l => f3cJ (toVec f3c.nProp l) d) d _).symm.trans
      (f3cScalelessCompletion_eval_eq_zero f3cJ d fun _ hS _ hν => f3cJ_eq_zero hS hν hd)
  rw [cLabels, List.map_append, List.sum_append, h, add_zero, setETargetValue]

/-- The terms of `f3cU9` (generated). -/
private def cU9L : ZPoly := [
  ([1, 1, 1, 0, 0, 0, 0, 0, 0], 1), ([1, 1, 0, 0, 0, 1, 0, 0, 0], 1),
  ([1, 1, 0, 0, 0, 0, 1, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 0, 1, 0], 1),
  ([1, 0, 1, 0, 1, 0, 0, 0, 0], 1), ([1, 0, 1, 0, 0, 1, 0, 0, 0], 1),
  ([1, 0, 1, 0, 0, 0, 1, 0, 0], 1), ([1, 0, 1, 0, 0, 0, 0, 0, 1], 1),
  ([1, 0, 0, 0, 1, 1, 0, 0, 0], 1), ([1, 0, 0, 0, 1, 0, 1, 0, 0], 1),
  ([1, 0, 0, 0, 1, 0, 0, 1, 0], 1), ([1, 0, 0, 0, 0, 1, 0, 1, 0], 1),
  ([1, 0, 0, 0, 0, 1, 0, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 1, 1, 0], 1),
  ([1, 0, 0, 0, 0, 0, 1, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 0, 1, 1], 1),
  ([0, 1, 1, 1, 0, 0, 0, 0, 0], 1), ([0, 1, 1, 0, 1, 0, 0, 0, 0], 1),
  ([0, 1, 1, 0, 0, 1, 0, 0, 0], 1), ([0, 1, 1, 0, 0, 0, 0, 0, 1], 1),
  ([0, 1, 0, 1, 0, 1, 0, 0, 0], 1), ([0, 1, 0, 1, 0, 0, 1, 0, 0], 1),
  ([0, 1, 0, 1, 0, 0, 0, 1, 0], 1), ([0, 1, 0, 0, 1, 1, 0, 0, 0], 1),
  ([0, 1, 0, 0, 1, 0, 1, 0, 0], 1), ([0, 1, 0, 0, 1, 0, 0, 1, 0], 1),
  ([0, 1, 0, 0, 0, 1, 1, 0, 0], 1), ([0, 1, 0, 0, 0, 1, 0, 1, 0], 1),
  ([0, 1, 0, 0, 0, 1, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 1, 0, 1], 1),
  ([0, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 1, 1, 1, 0, 0, 0, 0], 1),
  ([0, 0, 1, 1, 0, 1, 0, 0, 0], 1), ([0, 0, 1, 1, 0, 0, 1, 0, 0], 1),
  ([0, 0, 1, 1, 0, 0, 0, 0, 1], 1), ([0, 0, 1, 0, 1, 0, 1, 0, 0], 1),
  ([0, 0, 1, 0, 0, 1, 1, 0, 0], 1), ([0, 0, 1, 0, 0, 0, 1, 0, 1], 1),
  ([0, 0, 0, 1, 1, 1, 0, 0, 0], 1), ([0, 0, 0, 1, 1, 0, 1, 0, 0], 1),
  ([0, 0, 0, 1, 1, 0, 0, 1, 0], 1), ([0, 0, 0, 1, 0, 1, 0, 1, 0], 1),
  ([0, 0, 0, 1, 0, 1, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 1, 1, 0], 1),
  ([0, 0, 0, 1, 0, 0, 1, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 0, 1, 1], 1),
  ([0, 0, 0, 0, 1, 1, 1, 0, 0], 1), ([0, 0, 0, 0, 1, 0, 1, 1, 0], 1),
  ([0, 0, 0, 0, 0, 1, 1, 1, 0], 1), ([0, 0, 0, 0, 0, 1, 1, 0, 1], 1),
  ([0, 0, 0, 0, 0, 0, 1, 1, 1], 1)]

/-- The terms of `f3cΦ9` (generated). -/
private def cΦ9L : ZPoly := [
  ([1, 1, 0, 0, 0, 2, 0, 0, 0], 1), ([1, 1, 0, 0, 0, 1, 1, 0, 0], 2),
  ([1, 1, 0, 0, 0, 1, 0, 1, 0], 2), ([1, 1, 0, 0, 0, 0, 2, 0, 0], 1),
  ([1, 1, 0, 0, 0, 0, 1, 1, 0], 2), ([1, 1, 0, 0, 0, 0, 0, 2, 0], 1),
  ([1, 0, 1, 0, 2, 0, 0, 0, 0], 1), ([1, 0, 1, 0, 1, 1, 0, 0, 0], 2),
  ([1, 0, 1, 0, 1, 0, 1, 0, 0], 2), ([1, 0, 1, 0, 0, 2, 0, 0, 0], 1),
  ([1, 0, 1, 0, 0, 1, 1, 0, 0], 2), ([1, 0, 1, 0, 0, 0, 2, 0, 0], 1),
  ([1, 0, 0, 0, 2, 1, 0, 0, 0], 1), ([1, 0, 0, 0, 2, 0, 1, 0, 0], 1),
  ([1, 0, 0, 0, 2, 0, 0, 1, 0], 1), ([1, 0, 0, 0, 1, 2, 0, 0, 0], 1),
  ([1, 0, 0, 0, 1, 1, 1, 0, 0], 2), ([1, 0, 0, 0, 1, 1, 0, 1, 0], 2),
  ([1, 0, 0, 0, 1, 0, 2, 0, 0], 1), ([1, 0, 0, 0, 1, 0, 1, 1, 0], 2),
  ([1, 0, 0, 0, 1, 0, 0, 2, 0], 1), ([1, 0, 0, 0, 0, 2, 0, 1, 0], 1),
  ([1, 0, 0, 0, 0, 2, 0, 0, 1], 1), ([1, 0, 0, 0, 0, 1, 1, 1, 0], 2),
  ([1, 0, 0, 0, 0, 1, 1, 0, 1], 2), ([1, 0, 0, 0, 0, 1, 0, 2, 0], 1),
  ([1, 0, 0, 0, 0, 1, 0, 1, 1], 2), ([1, 0, 0, 0, 0, 0, 2, 1, 0], 1),
  ([1, 0, 0, 0, 0, 0, 2, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 1, 2, 0], 1),
  ([1, 0, 0, 0, 0, 0, 1, 1, 1], 2), ([1, 0, 0, 0, 0, 0, 0, 2, 1], 1),
  ([0, 1, 1, 2, 0, 0, 0, 0, 0], 1), ([0, 1, 1, 1, 1, 0, 0, 0, 0], 2),
  ([0, 1, 1, 1, 0, 1, 0, 0, 0], 2), ([0, 1, 1, 0, 2, 0, 0, 0, 0], 1),
  ([0, 1, 1, 0, 1, 1, 0, 0, 0], 2), ([0, 1, 1, 0, 0, 2, 0, 0, 0], 1),
  ([0, 1, 0, 2, 0, 1, 0, 0, 0], 1), ([0, 1, 0, 2, 0, 0, 1, 0, 0], 1),
  ([0, 1, 0, 2, 0, 0, 0, 1, 0], 1), ([0, 1, 0, 1, 1, 1, 0, 0, 0], 2),
  ([0, 1, 0, 1, 1, 0, 1, 0, 0], 2), ([0, 1, 0, 1, 1, 0, 0, 1, 0], 2),
  ([0, 1, 0, 1, 0, 2, 0, 0, 0], 1), ([0, 1, 0, 1, 0, 1, 1, 0, 0], 2),
  ([0, 1, 0, 1, 0, 1, 0, 1, 0], 2), ([0, 1, 0, 1, 0, 0, 2, 0, 0], 1),
  ([0, 1, 0, 1, 0, 0, 1, 1, 0], 2), ([0, 1, 0, 1, 0, 0, 0, 2, 0], 1),
  ([0, 1, 0, 0, 2, 1, 0, 0, 0], 1), ([0, 1, 0, 0, 2, 0, 1, 0, 0], 1),
  ([0, 1, 0, 0, 2, 0, 0, 1, 0], 1), ([0, 1, 0, 0, 1, 2, 0, 0, 0], 1),
  ([0, 1, 0, 0, 1, 1, 1, 0, 0], 2), ([0, 1, 0, 0, 1, 1, 0, 1, 0], 2),
  ([0, 1, 0, 0, 1, 0, 2, 0, 0], 1), ([0, 1, 0, 0, 1, 0, 1, 1, 0], 2),
  ([0, 1, 0, 0, 1, 0, 0, 2, 0], 1), ([0, 1, 0, 0, 0, 2, 1, 0, 0], 1),
  ([0, 1, 0, 0, 0, 2, 0, 1, 0], 1), ([0, 1, 0, 0, 0, 2, 0, 0, 1], 1),
  ([0, 1, 0, 0, 0, 1, 2, 0, 0], 1), ([0, 1, 0, 0, 0, 1, 1, 1, 0], 2),
  ([0, 1, 0, 0, 0, 1, 1, 0, 1], 2), ([0, 1, 0, 0, 0, 1, 0, 2, 0], 1),
  ([0, 1, 0, 0, 0, 1, 0, 1, 1], 2), ([0, 1, 0, 0, 0, 0, 2, 0, 1], 1),
  ([0, 1, 0, 0, 0, 0, 1, 1, 1], 2), ([0, 1, 0, 0, 0, 0, 0, 2, 1], 1),
  ([0, 0, 1, 2, 1, 0, 0, 0, 0], 1), ([0, 0, 1, 2, 0, 1, 0, 0, 0], 1),
  ([0, 0, 1, 2, 0, 0, 1, 0, 0], 1), ([0, 0, 1, 2, 0, 0, 0, 0, 1], 1),
  ([0, 0, 1, 1, 2, 0, 0, 0, 0], 1), ([0, 0, 1, 1, 1, 1, 0, 0, 0], 2),
  ([0, 0, 1, 1, 1, 0, 1, 0, 0], 2), ([0, 0, 1, 1, 0, 2, 0, 0, 0], 1),
  ([0, 0, 1, 1, 0, 1, 1, 0, 0], 2), ([0, 0, 1, 1, 0, 0, 2, 0, 0], 1),
  ([0, 0, 1, 1, 0, 0, 1, 0, 1], -2), ([0, 0, 1, 0, 2, 0, 1, 0, 0], 1),
  ([0, 0, 1, 0, 1, 1, 1, 0, 0], 2), ([0, 0, 1, 0, 1, 0, 2, 0, 0], 1),
  ([0, 0, 1, 0, 0, 2, 1, 0, 0], 1), ([0, 0, 1, 0, 0, 1, 2, 0, 0], 1),
  ([0, 0, 1, 0, 0, 0, 2, 0, 1], 1), ([0, 0, 0, 2, 1, 1, 0, 0, 0], 1),
  ([0, 0, 0, 2, 1, 0, 1, 0, 0], 1), ([0, 0, 0, 2, 1, 0, 0, 1, 0], 1),
  ([0, 0, 0, 2, 0, 1, 0, 1, 0], 1), ([0, 0, 0, 2, 0, 1, 0, 0, 1], 1),
  ([0, 0, 0, 2, 0, 0, 1, 1, 0], 1), ([0, 0, 0, 2, 0, 0, 1, 0, 1], 1),
  ([0, 0, 0, 2, 0, 0, 0, 1, 1], 1), ([0, 0, 0, 1, 2, 1, 0, 0, 0], 1),
  ([0, 0, 0, 1, 2, 0, 1, 0, 0], 1), ([0, 0, 0, 1, 2, 0, 0, 1, 0], 1),
  ([0, 0, 0, 1, 1, 2, 0, 0, 0], 1), ([0, 0, 0, 1, 1, 1, 1, 0, 0], 2),
  ([0, 0, 0, 1, 1, 1, 0, 1, 0], 2), ([0, 0, 0, 1, 1, 0, 2, 0, 0], 1),
  ([0, 0, 0, 1, 1, 0, 1, 1, 0], 4), ([0, 0, 0, 1, 1, 0, 0, 2, 0], 1),
  ([0, 0, 0, 1, 0, 2, 0, 1, 0], 1), ([0, 0, 0, 1, 0, 2, 0, 0, 1], 1),
  ([0, 0, 0, 1, 0, 1, 1, 1, 0], 2), ([0, 0, 0, 1, 0, 1, 1, 0, 1], 2),
  ([0, 0, 0, 1, 0, 1, 0, 2, 0], 1), ([0, 0, 0, 1, 0, 1, 0, 1, 1], 2),
  ([0, 0, 0, 1, 0, 0, 2, 1, 0], 1), ([0, 0, 0, 1, 0, 0, 2, 0, 1], 1),
  ([0, 0, 0, 1, 0, 0, 1, 2, 0], 1), ([0, 0, 0, 1, 0, 0, 1, 1, 1], 2),
  ([0, 0, 0, 1, 0, 0, 0, 2, 1], 1), ([0, 0, 0, 0, 2, 1, 1, 0, 0], 1),
  ([0, 0, 0, 0, 2, 0, 1, 1, 0], 1), ([0, 0, 0, 0, 1, 2, 1, 0, 0], 1),
  ([0, 0, 0, 0, 1, 1, 2, 0, 0], 1), ([0, 0, 0, 0, 1, 1, 1, 1, 0], 2),
  ([0, 0, 0, 0, 1, 0, 2, 1, 0], 1), ([0, 0, 0, 0, 1, 0, 1, 2, 0], 1),
  ([0, 0, 0, 0, 0, 2, 1, 1, 0], 1), ([0, 0, 0, 0, 0, 2, 1, 0, 1], 1),
  ([0, 0, 0, 0, 0, 1, 2, 1, 0], 1), ([0, 0, 0, 0, 0, 1, 2, 0, 1], 1),
  ([0, 0, 0, 0, 0, 1, 1, 2, 0], 1), ([0, 0, 0, 0, 0, 1, 1, 1, 1], 2),
  ([0, 0, 0, 0, 0, 0, 2, 1, 1], 1), ([0, 0, 0, 0, 0, 0, 1, 2, 1], 1)]

private theorem f3c_gU (β : Fin 9 → ℝ) : gU cLine β = ZPoly.eval f3cU9 β := by
  rw [show f3cU9 = cU9L by decide +kernel]
  simp [gU, gMat, cLine, Matrix.det_fin_three, Fin.sum_univ_succ, cU9L, mono,
    Fin.prod_univ_succ]
  ring

private theorem f3c_gF (β : Fin 9 → ℝ) : gF cLine cExt β = ZPoly.eval f3cΦ9 β := by
  rw [show f3cΦ9 = cΦ9L by decide +kernel]
  simp [gF, gVec, gMat, cLine, cExt, Matrix.adjugate_fin_three, Fin.sum_univ_succ, cΦ9L,
    mono, Fin.prod_univ_succ, dotProduct, Matrix.mulVec]
  ring

private theorem gPow_eq (t : List ℤ) : gPow [1, 1, 1, 2, 2, 2, 2, 2, 0] t = cLiftPow t := by
  funext i; fin_cases i <;> rfl

/-- The density `cBare` is the parametric integrand of the labels. -/
private theorem cBare_eq (d : ℂ) {α : Fin 8 → ℝ} (hα : ∀ i, 0 < α i) :
    cBare d α = (∏ i, (α i : ℂ) ^ (cNu i - 1)) * gGauss cLine cExt d (cExtend α) *
      (cLabels.map fun t => Poly.eval d t.2 * (cLiftSign t.1 : ℂ) *
        (gInsPow (gPow [1, 1, 1, 2, 2, 2, 2, 2, 0] t.1) (gGauss cLine cExt d) (cExtend α) /
          gGauss cLine cExt d (cExtend α))).sum := by
  simp only [gPow_eq]
  rw [← cLiftNum, cLiftNum_eq_cMean d hα, cBare, gGauss_cExtend, ← mul_assoc]

private theorem extend_eq (α : Fin 8 → ℝ) : mellinZeroExtend f3cSplit9.g α = cExtend α := by
  rw [extend_castLE f3cSplit9 rfl]; funext b; fin_cases b <;> rfl

private theorem fix_ok : fixOk 8 3 4 f3cSplit.U f3cSplit.Φ = true := by decide +kernel

private theorem pow_ok (b : Fin 9) :
    f3cSplit9.pow (fun i => cNu i) b = ([1, 1, 1, 2, 2, 2, 2, 2, 0] : List ℤ).getD b 0 :=
  pow_castLE f3cSplit9 rfl (by decide) b

private theorem labels_ok : labelsOk cLabels [1, 1, 1, 2, 2, 2, 2, 2, 0] = true := by
  decide +kernel

/-- **The value of the unsubtracted density of `f3c`**, integrated over the electron parameters. -/
theorem hasVal_cBare {d : ℝ} (hd : Irr d) (h4 : 4 < d) :
    HasVal (fun a : Fin 3 → ℝ => ∫ y in orth (Fin 5), cBare d (Fin.append a y))
      (setETargetValue f3c f3cTarget f3cJ d) := by
  have h := hasVal_liftRho (q := 5) f3cSplit9 rfl f3c_gU f3c_gF (by decide) fix_ok
    (ν := cNu) (by decide) pow_ok labels_ok cLiftSign (f := cBare d)
    (fun α hα => (extend_eq α).symm ▸ cBare_eq d hα) hd h4
  rwa [f3cJ_labels hd, show ∏ i, Gamma (cNu i) = 1 by
    simp [Fin.prod_univ_succ, cNu], one_mul] at h

end QED.ThreeLoopE
