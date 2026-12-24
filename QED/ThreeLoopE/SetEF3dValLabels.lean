/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3dDefs
public import QED.ThreeLoopE.SetEF3dVal

/-!
# The labels of the density of `f3d` and the target of its certificate

The density of `f3d` has the labels `dLabels`: those of the certificate target and scaleless
labels, whose values are zero. `f3dVal_labels`: the sum of their values `jetVal`, with the
coefficients and signs of the density, is the target value of `f3d`.
-/

public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3d QED.ThreeLoopE.SetETrace
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem sum_ok : (dLabels.all fun t => decide (∑ b, toVec 9 t.1 b = t.1.sum)) = true := by
  decide +kernel

/-- **The labels of the density of `f3d` sum to its target value**, at every irrational `d`. -/
theorem f3dVal_labels {d : ℂ} (hd : Irr d) :
    (dLabels.map fun t => Poly.eval d t.2 * (dLiftSign t.1 : ℂ) *
      f3dSplit9.jet.jetVal (toVec 9 t.1) d).sum = setETargetValue f3d f3dTarget f3dVal d := by
  rw [f3dSplit9.jet.certVal_labels dLabels (σ := dLiftSign) (fun _ => rfl) sum_ok d]
  change (dLabels.map fun t => Poly.eval d t.2 * f3dVal (toVec f3d.nProp t.1) d).sum = _
  have h : (f3dScalelessCompletion.map fun t =>
      Poly.eval d t.2 * f3dVal (toVec f3d.nProp t.1) d).sum = 0 :=
    (LinComb.eval_eq_sum (fun l => f3dVal (toVec f3d.nProp l) d) d _).symm.trans
      (f3dScalelessCompletion_eval_eq_zero f3dVal d fun _ hS _ hν => f3dVal_eq_zero hS hν hd)
  rw [dLabels, List.map_append, List.sum_append, h, add_zero, setETargetValue]

end QED.ThreeLoopE
