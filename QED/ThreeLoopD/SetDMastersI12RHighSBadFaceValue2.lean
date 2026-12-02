/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceEndpoint2
public import QED.ThreeLoopD.SetDMastersI12RHighSBadFacePrimitiveWire2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Set (d), master I₁₂: second Taylor coefficient of the regular face

The coefficient is the difference of the finite one-sided limits of
the rational HPL primitive.
-/

public section

open Set Real QED.Polylog MeasureTheory

namespace QED.ThreeLoopD

/-- Exact factorial-normalized second Taylor coefficient of the regular face. -/
theorem i12HSBadFaceHol_coeff_two :
    i12HSBadCoeff i12HSBadFaceHol 2 =
      ((-log 2 ^ 4 + 3 * log 2 ^ 3 - 2 * log 2 ^ 2 * π ^ 2 - 18 * log 2 ^ 2 +
        11 / 4 * log 2 * π ^ 2 + 18 * log 2 * zeta3 + 12 * log 2 + π ^ 4 / 4 -
        11 / 2 * π ^ 2 - 9 / 4 * zeta3 + 24 : ℝ) : ℂ) := by
  obtain ⟨hi, hv⟩ := i12HSBadFaceScale_integral 2
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one (fun _ hx => hasDerivAt_i12HSBadFacePrimitive2_density hx)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
    tendsto_i12HSBadFacePrimitive2_left tendsto_i12HSBadFacePrimitive2_right
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at H
  rw [hv, integral_complex_ofReal, H]
  congr 1
  ring

end QED.ThreeLoopD
