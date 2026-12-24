/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3jDefs
public import QED.ThreeLoopE.SetEF3jVal

/-!
# The labels of the density of `f3j` and the target of its certificate

The density of `f3j` has the labels of the certificate target, without a completion.
`f3jVal_labels`: the sum of their values `jetVal`, with the coefficients and signs of the density,
is the target value of `f3j`.
-/

public section

open QED.Algebra.IBPCert QED.ThreeLoopE.SetECert QED.ThreeLoopE.SetEF3j

namespace QED.ThreeLoopE

private theorem sum_ok : (f3jTarget.all fun t => decide (∑ b, toVec 9 t.1 b = t.1.sum)) = true := by
  decide +kernel

/-- **The labels of the density of `f3j` sum to its target value.** -/
theorem f3jVal_labels (d : ℂ) :
    (f3jTarget.map fun t => Poly.eval d t.2 * (jLiftSign t.1 : ℂ) *
      f3jSplit9.jet.jetVal (toVec 9 t.1) d).sum = setETargetValue f3j f3jTarget f3jVal d := by
  rw [f3jSplit9.jet.certVal_labels f3jTarget (σ := jLiftSign) (fun _ => rfl) sum_ok d]
  rfl

end QED.ThreeLoopE
