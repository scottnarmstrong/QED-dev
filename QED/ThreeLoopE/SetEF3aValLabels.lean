/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3aSharpDefs
public import QED.ThreeLoopE.SetEF3aVal

/-!
# The labels of the density of `f3a` and the target of its certificate

The density of `f3a` has the labels `aLabels`: those of the certificate target and scaleless
labels, whose values are zero. `f3aVal_labels`: the sum of their values `jetVal`, with the
coefficients and signs of the density, is the target value of `f3a`.
-/

public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3a QED.ThreeLoopE.SetETrace
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem sum_ok : (aLabels.all fun t => decide (∑ b, toVec 9 t.1 b = t.1.sum)) = true := by
  decide +kernel

/-- **The labels of the density of `f3a` sum to its target value**, at every irrational `d`. -/
theorem f3aVal_labels {d : ℂ} (hd : Irr d) :
    (aLabels.map fun t => Poly.eval d t.2 * (aLiftSign t.1 : ℂ) *
      f3aSplit9.jet.jetVal (toVec 9 t.1) d).sum = setETargetValue f3a f3aTarget f3aVal d := by
  rw [f3aSplit9.jet.certVal_labels aLabels (σ := aLiftSign) (fun _ => rfl) sum_ok d]
  change (aLabels.map fun t => Poly.eval d t.2 * f3aVal (toVec f3a.nProp t.1) d).sum = _
  have h : (f3aScalelessCompletion.map fun t =>
      Poly.eval d t.2 * f3aVal (toVec f3a.nProp t.1) d).sum = 0 :=
    (LinComb.eval_eq_sum (fun l => f3aVal (toVec f3a.nProp l) d) d _).symm.trans
      (f3aScalelessCompletion_eval_eq_zero f3aVal d fun _ hS _ hν => f3aVal_eq_zero hS hν hd)
  rw [aLabels, List.map_append, List.sum_append, h, add_zero, setETargetValue]

end QED.ThreeLoopE
