/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkEndpointLeft2
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkEndpointRight2
public import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkPrimitiveWire2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Set (d), master I₁₂: order-2 normalized Taylor coefficient of the regular bulk

The bulk integral is the difference of the finite one-sided limits
of its rational HPL antiderivative.
-/

public section

open Set Real QED.Polylog MeasureTheory

namespace QED.ThreeLoopD

/-- Exact factorial-normalized order-2 Taylor coefficient of the regular bulk. -/
theorem i12HSBadQreg_coeff_two :
    i12HSBadCoeff i12HSBadQreg 2 =
      ((-40 * π ^ 2 + 48 * zeta3 + 861 / 4 : ℝ) : ℂ) := by
  obtain ⟨hi, hv⟩ := i12HSBadBulkScale_integral (n := 2) (by decide)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one (fun _ hx => hasDerivAt_i12HSBadBulkPrimitive2_density hx)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi)
    tendsto_i12HSBadBulkPrimitive2_left tendsto_i12HSBadBulkPrimitive2_right
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at H
  rw [hv, integral_complex_ofReal, H]
  congr 1
  ring

end QED.ThreeLoopD
