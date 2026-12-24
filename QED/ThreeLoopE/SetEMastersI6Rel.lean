/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalCert
import QED.ThreeLoopE.SetEF3cValRelI6
import QED.ThreeLoopE.SetEF3cValValuesI6

/-!
# The relation of `I₆` for the physical masters

The value function `f3cI6` of the family `f3c` satisfies the certificate relation at nonreal `ε`
near `0`, and its values at the labels of the relation are the masters. So the relation of `I₆`
holds for the physical masters (`setEPhysicalMasters_I6Rel`).
-/

public section

open Filter Topology QED.ThreeLoopE.SetECert QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- **The relation of `I₆`** for the physical masters. -/
theorem setEPhysicalMasters_I6Rel : setEPhysicalMasters.I6Rel setEI6F := by
  have h {p : ℂ → Prop} (hp : ∀ {ε : ℂ}, ε.im ≠ 0 → p ε) :
      ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), p ε := by
    filter_upwards [self_mem_nhdsWithin] with ε him
    exact hp him
  exact setEPhysicalMasters_I6Rel_of_f3c eventually_f3cRelI6At (h f3cIsLineValue_f3cI6_dot)
    (h f3cIsLineValue_f3cI6)
    (setEMasterI17_eq_f3cNormalized (h f3cIsUnitValue_I6_I17))
    (setDMasterI14_eq_f3cNormalized (h f3cIsUnitValue_I6_I14))
    (setDMasterI12_eq_f3cNormalized (h f3cIsUnitValue_I6_I12))
    (setDMasterI18_eq_f3cNormalized (h f3cIsUnitValue_I6_I18))

end QED.ThreeLoopE
