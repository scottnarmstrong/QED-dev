/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3bSharpDefs
public import QED.ThreeLoopE.SetEF3bVal

/-!
# The labels of the density of `f3b` and the target of its certificate

The density of `f3b` has the labels `bLabels`: those of the certificate target and scaleless
labels, whose values are zero. `f3bVal_labels`: the sum of their values `jetVal`, with the
coefficients and signs of the density, is the target value of `f3b`.
-/

public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3b QED.ThreeLoopE.SetETrace
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem sum_ok : (bLabels.all fun t => decide (∑ b, toVec 9 t.1 b = t.1.sum)) = true := by
  decide +kernel

/-- **The labels of the density of `f3b` sum to its target value**, at every irrational `d`. -/
theorem f3bVal_labels {d : ℂ} (hd : Irr d) :
    (bLabels.map fun t => Poly.eval d t.2 * (bLiftSign t.1 : ℂ) *
      f3bSplit9.jet.jetVal (toVec 9 t.1) d).sum = setETargetValue f3b f3bTarget f3bVal d := by
  rw [f3bSplit9.jet.certVal_labels bLabels (σ := bLiftSign) (fun _ => rfl) sum_ok d]
  change (bLabels.map fun t => Poly.eval d t.2 * f3bVal (toVec f3b.nProp t.1) d).sum = _
  have h : (f3bScalelessCompletion.map fun t =>
      Poly.eval d t.2 * f3bVal (toVec f3b.nProp t.1) d).sum = 0 :=
    (LinComb.eval_eq_sum (fun l => f3bVal (toVec f3b.nProp l) d) d _).symm.trans
      (f3bScalelessCompletion_eval_eq_zero f3bVal d fun _ hS _ hν => f3bVal_eq_zero hS hν hd)
  rw [bLabels, List.map_append, List.sum_append, h, add_zero, setETargetValue]

end QED.ThreeLoopE
