/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysical
import QED.ThreeLoopD.SetDMastersPhysical
import QED.ThreeLoopE.SetEMasters
import QED.ThreeLoopE.SetEMastersI1Analytic
import QED.ThreeLoopE.SetEMastersI3P1Final
import QED.ThreeLoopE.SetEMastersI6Final
import QED.ThreeLoopE.SetEMastersI7Analytic
import QED.ThreeLoopE.SetEMastersI7Zero
import QED.ThreeLoopE.SetEMastersI10K2Complete
import QED.ThreeLoopE.SetEMastersI17

/-!
# The expansions of the physical masters of set (e)

The masters shared with set (d), and `I₁₀`, `I₁₇` have their
truncated expansions unconditionally. The remaining expansions are conditional on six named
statements. They are hypotheses in this file, and each is proved in another one:

* `h1`: the value `i1PInt 0` of the finite master `I₁` (`i1PInt_zero`);
* `h4`, `h4'`: two Taylor coefficients of the finite factor of `I₄`
  (`iteratedDeriv_one_i4PInt_zero`, `iteratedDeriv_two_i4PInt_zero`);
* `h6`, `h7'`: the integration-by-parts relations of `I₆` and `I₇` for these masters
  (`setEPhysicalMasters_I6Rel`, `setEPhysicalMasters_I7Rel`);
* `h7`: the derivative at `0` of the finite dotted companion of `I₇` (`deriv_setEI7F_zero`).
-/

public section

open Filter Topology QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The master `I₆` through `ε`, given its integration-by-parts relation. -/
theorem hasTruncLaurent_setEMasterI6_of_rel (h6 : setEPhysicalMasters.I6Rel setEI6F) :
    HasTruncLaurent setEMasterI6 setELaurentI6 2 :=
  hasTruncLaurent_setEI6_of_I6Rel h6 hasTruncLaurent_setEMasterI17
    hasTruncLaurent_setDMasterI14 hasTruncLaurent_setDMasterI12 hasTruncLaurent_setDMasterI18

/-- The master `I₇` through `ε`, given its integration-by-parts relation and the derivative of
its dotted companion. -/
theorem hasTruncLaurent_setEMasterI7_of_rel (h7 : deriv setEI7F 0 = setEI7F1)
    (h7' : setEPhysicalMasters.I7Rel setEI7F) :
    HasTruncLaurent setEMasterI7 setELaurentI7 2 :=
  hasTruncLaurent_setEI7_of_rel analyticAt_setEI7F setEI7F_zero h7 h7'
    hasTruncLaurent_setEMasterI10 hasTruncLaurent_setDMasterI16 hasTruncLaurent_setDMasterI14
    hasTruncLaurent_setDMasterI12 hasTruncLaurent_setDMasterI18

/-- **The expansions of the physical masters of set (e), conditional** on the six statements of the
module docstring. -/
theorem setEPhysicalMasters_expansions_of_open_inputs
    (h1 : i1PInt 0 = setELaurentI1 0)
    (h4 : iteratedDeriv 1 i4PInt 0 = i4P1)
    (h4' : iteratedDeriv 2 i4PInt 0 / 2 = i4P2)
    (h6 : setEPhysicalMasters.I6Rel setEI6F)
    (h7 : deriv setEI7F 0 = setEI7F1)
    (h7' : setEPhysicalMasters.I7Rel setEI7F) :
    setEPhysicalMasters.Expansions :=
  SetEMasters.Expansions.ofSetD setDPhysicalMasters_expansions
    (hasTruncLaurent_setEMasterI1_of analyticAt_i1PInt h1)
    hasTruncLaurent_setDMasterI3_setE
    (hasTruncLaurent_setEMasterI4_of_coeffs i4PInt_zero_eq h4 h4')
    (hasTruncLaurent_setEMasterI6_of_rel h6)
    (hasTruncLaurent_setEMasterI7_of_rel h7 h7')
    hasTruncLaurent_setEMasterI10 hasTruncLaurent_setEMasterI17

/-- **Set (e) in dimensional regularization, conditional** on the six statements of the module
docstring: the combination of the physical masters tends to `a1SixSetE`. -/
theorem tendsto_setECombination_physical_of_open_inputs
    (h1 : i1PInt 0 = setELaurentI1 0)
    (h4 : iteratedDeriv 1 i4PInt 0 = i4P1)
    (h4' : iteratedDeriv 2 i4PInt 0 / 2 = i4P2)
    (h6 : setEPhysicalMasters.I6Rel setEI6F)
    (h7 : deriv setEI7F 0 = setEI7F1)
    (h7' : setEPhysicalMasters.I7Rel setEI7F) :
    Tendsto (setECombination setEPhysicalMasters) (𝓝[≠] (0 : ℂ)) (𝓝 (a1SixSetE : ℂ)) :=
  (setEPhysicalMasters_expansions_of_open_inputs h1 h4 h4' h6 h7 h7').tendsto

end QED.ThreeLoopE
