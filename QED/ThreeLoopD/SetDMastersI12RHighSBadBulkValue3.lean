/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkEndpointLeft3
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkEndpointRight3
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitiveWire3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Set (d), master I₁₂: order-3 normalized Taylor coefficient of the regular bulk

The bulk integral is the difference of the finite one-sided limits
of its rational HPL antiderivative.
-/

public section

open Set Real QED.Polylog MeasureTheory

namespace QED.ThreeLoopD

/-- Exact factorial-normalized order-3 Taylor coefficient of the regular bulk. -/
theorem i12HSBadQreg_coeff_three :
    i12HSBadCoeff i12HSBadQreg 3 =
      ((512 * log 2 * π ^ 2 + 47 * π ^ 4 / 15 - 4057 * π ^ 2 / 12 -
        1080 * zeta3 + 9577 / 8 : ℝ) : ℂ) := by
  obtain ⟨hi, hv⟩ := i12HSBadBulkScale_integral (n := 3) (by decide)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one (fun _ hx => hasDerivAt_i12HSBadBulkPrimitive3_density hx)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
    tendsto_i12HSBadBulkPrimitive3_left tendsto_i12HSBadBulkPrimitive3_right
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at H
  rw [hv, integral_complex_ofReal, H]
  congr 1
  ring

end QED.ThreeLoopD
