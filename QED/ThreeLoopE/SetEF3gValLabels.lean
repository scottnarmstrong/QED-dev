/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3gSharpDefs
public import QED.ThreeLoopE.SetEF3gVal

/-!
# The labels of the density of `f3g` and the target of its certificate

The density of `f3g` has the labels `fgLabels`: those of the certificate target and scaleless
labels, whose values are zero. `f3gVal_labels`: the sum of their values `jetVal`, with the
coefficients and signs of the density, is the target value of `f3g`.
-/

public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3g QED.ThreeLoopE.SetETrace
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

private theorem sum_ok : (fgLabels.all fun t => decide (∑ b, toVec 9 t.1 b = t.1.sum)) = true := by
  decide +kernel

/-- **The labels of the density of `f3g` sum to its target value**, at every irrational `d`. -/
theorem f3gVal_labels {d : ℂ} (hd : Irr d) :
    (fgLabels.map fun t => Poly.eval d t.2 * (fgLiftSign t.1 : ℂ) *
      f3gSplit9.jet.jetVal (toVec 9 t.1) d).sum = setETargetValue f3g f3gTarget f3gVal d := by
  rw [f3gSplit9.jet.certVal_labels fgLabels (σ := fgLiftSign) (fun _ => rfl) sum_ok d]
  change (fgLabels.map fun t => Poly.eval d t.2 * f3gVal (toVec f3g.nProp t.1) d).sum = _
  have h : (f3gScalelessCompletion.map fun t =>
      Poly.eval d t.2 * f3gVal (toVec f3g.nProp t.1) d).sum = 0 :=
    (LinComb.eval_eq_sum (fun l => f3gVal (toVec f3g.nProp l) d) d _).symm.trans
      (f3gScalelessCompletion_eval_eq_zero f3gVal d fun _ hS _ hν => f3gVal_eq_zero hS hν hd)
  rw [fgLabels, List.map_append, List.sum_append, h, add_zero, setETargetValue]

end QED.ThreeLoopE
