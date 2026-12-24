/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalExpansions
import QED.ThreeLoopE.SetEMastersI4PlanP1Value
import QED.ThreeLoopE.SetEMastersI6Rel
import QED.ThreeLoopE.SetEMastersI7Rel

/-!
# Set (e) masters: the expansion of `I₆` and the three open inputs

* `hasTruncLaurent_setEMasterI6`: the master `I₆` through order `ε`, with no hypotheses.
* `setEPhysicalMasters_expansions_of_three`, `tendsto_setECombination_physical_of_three`: the
  seventeen expansions, and the set (e) value in dimensional regularization, **conditional** on the
  three inputs that are still open: the value of the integral of `I₁`, the second coefficient of
  `I₄`, and the derivative of the dotted companion of `I₇`.
-/

public section

open Filter Topology QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- **The master `I₆`** through order `ε`. -/
theorem hasTruncLaurent_setEMasterI6 : HasTruncLaurent setEMasterI6 setELaurentI6 2 :=
  hasTruncLaurent_setEMasterI6_of_rel setEPhysicalMasters_I6Rel

/-- The expansions of the physical masters of set (e), **conditional** on the three open inputs of
the module docstring. -/
theorem setEPhysicalMasters_expansions_of_three (h1 : i1PInt 0 = setELaurentI1 0)
    (h4 : iteratedDeriv 2 i4PInt 0 / 2 = i4P2) (h7 : deriv setEI7F 0 = setEI7F1) :
    setEPhysicalMasters.Expansions :=
  setEPhysicalMasters_expansions_of_open_inputs h1 iteratedDeriv_one_i4PInt_zero h4
    setEPhysicalMasters_I6Rel h7 setEPhysicalMasters_I7Rel

/-- Set (e) in dimensional regularization, **conditional** on the three open inputs of the module
docstring. -/
theorem tendsto_setECombination_physical_of_three (h1 : i1PInt 0 = setELaurentI1 0)
    (h4 : iteratedDeriv 2 i4PInt 0 / 2 = i4P2) (h7 : deriv setEI7F 0 = setEI7F1) :
    Tendsto (setECombination setEPhysicalMasters) (𝓝[≠] (0 : ℂ)) (𝓝 (a1SixSetE : ℂ)) :=
  tendsto_setECombination_physical_of_open_inputs h1 iteratedDeriv_one_i4PInt_zero h4
    setEPhysicalMasters_I6Rel h7 setEPhysicalMasters_I7Rel

end QED.ThreeLoopE
