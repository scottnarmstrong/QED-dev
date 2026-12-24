/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalExpansions
import QED.ThreeLoopE.SetEMastersI4P2RayValue
import QED.ThreeLoopE.SetEMastersI4PlanP1Value
import QED.ThreeLoopE.SetEMastersI6Rel
import QED.ThreeLoopE.SetEMastersI7FibFinal
import QED.ThreeLoopE.SetEMastersI7Rel

/-!
# Set (e) masters: the expansion of `I₆`, and all expansions from the value of `I₁`

* `hasTruncLaurent_setEMasterI6`: the master `I₆` through order `ε`, with no hypotheses.
* `setEPhysicalMasters_expansions_of_I1`, `tendsto_setECombination_physical_of_I1`: the seventeen
  expansions, and the limit `a1SixSetE` of the combination of the masters, **conditional** on one
  input: the value of the integral of `I₁`. It is a hypothesis here and is proved in `i1PInt_zero`
  (`SetEI1Open.lean`).
-/

public section

open Filter Topology QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- **The master `I₆`** through order `ε`. -/
theorem hasTruncLaurent_setEMasterI6 : HasTruncLaurent setEMasterI6 setELaurentI6 2 :=
  hasTruncLaurent_setEMasterI6_of_rel setEPhysicalMasters_I6Rel

/-- The expansions of the physical masters of set (e), **conditional** on the value of `I₁`, which
is proved in `i1PInt_zero`. -/
theorem setEPhysicalMasters_expansions_of_I1 (h1 : i1PInt 0 = setELaurentI1 0) :
    setEPhysicalMasters.Expansions :=
  setEPhysicalMasters_expansions_of_open_inputs h1 iteratedDeriv_one_i4PInt_zero
    iteratedDeriv_two_i4PInt_zero setEPhysicalMasters_I6Rel deriv_setEI7F_zero
    setEPhysicalMasters_I7Rel

/-- Set (e) in dimensional regularization, **conditional** on the value of `I₁`, which is proved in
`i1PInt_zero`: the combination of the physical masters tends to `a1SixSetE`. -/
theorem tendsto_setECombination_physical_of_I1 (h1 : i1PInt 0 = setELaurentI1 0) :
    Tendsto (setECombination setEPhysicalMasters) (𝓝[≠] (0 : ℂ)) (𝓝 (a1SixSetE : ℂ)) :=
  tendsto_setECombination_physical_of_open_inputs h1 iteratedDeriv_one_i4PInt_zero
    iteratedDeriv_two_i4PInt_zero setEPhysicalMasters_I6Rel deriv_setEI7F_zero
    setEPhysicalMasters_I7Rel

end QED.ThreeLoopE
