/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomPoly
public import QED.ThreeLoopD.SetDLiftNumerator

/-!
# The cancellation check, first orientation

The kernel verifies that the merged numerator reduces to accepted monomials.
-/

public section

open QED.ThreeLoopD.SetDLift (sdMergedNumerator)

namespace QED.ChainProof.SetDModel

theorem domCheck_merged : domCheck (List.ofFn fun i : Fin 9 => (i : ℕ))
    (sdMergedNumerator.map fun t => (List.ofFn t.1, t.2)) = true := by
  decide +kernel

end QED.ChainProof.SetDModel
