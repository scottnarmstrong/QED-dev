/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3iSharpDefs
public import QED.ThreeLoopE.SetEF3iVal

/-!
# The labels of the density of `f3i` and the target of its certificate

The density of `f3i` has the labels `iLabels`: those of the certificate target and scaleless
labels, whose values are zero. `f3iVal_labels`: the sum of their values `jetVal`, with the
coefficients and signs of the density, is the target value of `f3i`.
-/

public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3i QED.ThreeLoopE.SetETrace
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem sum_ok : (iLabels.all fun t => decide (∑ b, toVec 9 t.1 b = t.1.sum)) = true := by
  decide +kernel

/-- **The labels of the density of `f3i` sum to its target value**, at every irrational `d`. -/
theorem f3iVal_labels {d : ℂ} (hd : Irr d) :
    (iLabels.map fun t => Poly.eval d t.2 * (iLiftSign t.1 : ℂ) *
      f3iSplit9.jet.jetVal (toVec 9 t.1) d).sum = setETargetValue f3i f3iTarget f3iVal d := by
  rw [f3iSplit9.jet.certVal_labels iLabels (σ := iLiftSign) (fun _ => rfl) sum_ok d]
  change (iLabels.map fun t => Poly.eval d t.2 * f3iVal (toVec f3i.nProp t.1) d).sum = _
  have h : (f3iScalelessCompletion.map fun t =>
      Poly.eval d t.2 * f3iVal (toVec f3i.nProp t.1) d).sum = 0 :=
    (LinComb.eval_eq_sum (fun l => f3iVal (toVec f3i.nProp l) d) d _).symm.trans
      (f3iScalelessCompletion_eval_eq_zero f3iVal d fun _ hS _ hν => f3iVal_eq_zero hS hν hd)
  rw [iLabels, List.map_append, List.sum_append, h, add_zero, setETargetValue]

end QED.ThreeLoopE
