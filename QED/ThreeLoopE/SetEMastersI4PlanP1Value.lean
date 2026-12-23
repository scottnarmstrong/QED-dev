/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4Def
public import QED.ThreeLoopE.SetEMastersI4P1OuterMappedRay
import QED.ThreeLoopE.SetEMastersI4OuterCoefficientValues
import QED.ThreeLoopE.SetEMastersI4P1ClosedMappedRay
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLValue
import QED.ThreeLoopE.SetEMastersI4PlanP1Ray

/-!
# Set (e), master I₄: the coefficient linear in ε
-/

public section

open Set MeasureTheory

namespace QED.ThreeLoopE

/-- The first Taylor coefficient of the parameter integral of `I₄`. -/
theorem iteratedDeriv_one_i4PInt_zero : iteratedDeriv 1 i4PInt 0 = i4P1 := by
  have h : EqOn i4P1MappedRay i4P1HPLDensity (Ioo 0 1) := fun x hx =>
    (i4_p1_mapped_ray_eq_closed hx).trans (i4_p1_closed_mapped_ray_eq_hpl hx)
  have hi : IntegrableOn i4P1HPLDensity (Ioo 0 1) :=
    i4P1_mapped_ray_integrable.congr_fun h measurableSet_Ioo
  rw [i4P1_MappedRay, setIntegral_congr_fun measurableSet_Ioo h, i4_integral_p1_hpl_density hi,
    i4_p1_coefficient_value]

end QED.ThreeLoopE

end
