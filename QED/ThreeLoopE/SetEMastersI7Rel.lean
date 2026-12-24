/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalCert
import QED.ThreeLoopE.SetEF3cValRelI7
import QED.ThreeLoopE.SetEF3cValValuesI7

/-!
# The relation of `I₇` for the physical masters

The value function `f3cI7` of the family `f3c` satisfies the certificate relation at nonreal `ε`
near `0`, and its values at the labels of the relation are the masters. So the relation of `I₇`
holds for the physical masters (`setEPhysicalMasters_I7Rel`).
-/

public section

open Filter Topology QED.ThreeLoopE.SetECert QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- **The relation of `I₇`** for the physical masters. -/
theorem setEPhysicalMasters_I7Rel : setEPhysicalMasters.I7Rel setEI7F := by
  have h {p : ℂ → Prop} (hp : ∀ {ε : ℂ}, ε.im ≠ 0 → p ε) :
      ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), p ε := by
    filter_upwards [self_mem_nhdsWithin] with ε him
    exact hp him
  exact setEPhysicalMasters_I7Rel_of_f3c eventually_f3cRelI7At (h f3cIsLineValue_f3cI7_dot)
    (h f3cIsLineValue_f3cI7)
    (setEMasterI10_eq_f3cNormalized (h f3cIsUnitValue_I7_I10))
    (setDMasterI16_eq_f3cNormalized (h f3cIsUnitValue_I7_I16))
    (setDMasterI14_eq_f3cNormalized (h f3cIsUnitValue_I7_I14))
    (setDMasterI12_eq_f3cNormalized (h f3cIsUnitValue_I7_I12))
    (setDMasterI18_eq_f3cNormalized (h f3cIsUnitValue_I7_I18))

end QED.ThreeLoopE
