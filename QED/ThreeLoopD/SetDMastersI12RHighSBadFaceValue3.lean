/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceEndpoint3
public import QED.ThreeLoopD.SetDMastersI12RHighSBadFacePrimitiveWire3
public import QED.Polylog.Zeta5
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Set (d), master I₁₂: third Taylor coefficient of the regular face

The coefficient is the difference of the finite one-sided limits of
the rational HPL primitive.
-/

public section

open Set Real QED.Polylog MeasureTheory

namespace QED.ThreeLoopD

/-- Exact factorial-normalized third Taylor coefficient of the regular face. -/
theorem i12HSBadFaceHol_coeff_three :
    i12HSBadCoeff i12HSBadFaceHol 3 =
      ((log 2 ^ 5 / 2 - 2 * log 2 ^ 4 + 5 / 6 * log 2 ^ 3 * π ^ 2 + 8 * log 2 ^ 3 -
        15 / 8 * log 2 ^ 2 * π ^ 2 + 3 / 2 * log 2 ^ 2 * zeta3 - 30 * log 2 ^ 2 +
        5 / 24 * log 2 * π ^ 4 + 13 / 2 * log 2 * π ^ 2 - 27 / 4 * log 2 * zeta3 +
        18 * log 2 - 53 / 96 * π ^ 4 + 17 / 4 * π ^ 2 * zeta3 - 45 / 4 * π ^ 2 -
        651 / 4 * zeta5 + 57 / 2 * zeta3 + 66 : ℝ) : ℂ) := by
  obtain ⟨hi, hv⟩ := i12HSBadFaceScale_integral 3
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one (fun _ hx => hasDerivAt_i12HSBadFacePrimitive3_density hx)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
    tendsto_i12HSBadFacePrimitive3_left tendsto_i12HSBadFacePrimitive3_right
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at H
  rw [hv, integral_complex_ofReal, H]
  congr 1
  ring

end QED.ThreeLoopD
