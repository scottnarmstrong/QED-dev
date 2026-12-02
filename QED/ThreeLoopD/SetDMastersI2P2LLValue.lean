/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2Red
import QED.ThreeLoopD.SetDMastersI2P2LLLeft
import QED.ThreeLoopD.SetDMastersI2P2LLRight

/-!
# Exact squared log-ratio moment for the set (d) master I₂

The antiderivative of the one-dimensional integrand has finite one-sided
limits at both endpoints. Their difference gives the moment.
-/

public section

open Real Set MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

/-- The squared log-ratio moment in the second Taylor coefficient of the master I₂. -/
theorem integral_i2P2ll :
    ∫ z in i2Dom, i2P2ll z = 75 / 2 * zeta5 -
      5 / 2 * π ^ 2 * zeta3 - π ^ 4 / 18 - 16 * zeta3 -
      2 * π ^ 2 / 3 + 4 * π ^ 2 * log 2 := by
  rw [integral_i2P2ll_eq_outer, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ => hasDerivAt_i2P2LLPrimitive)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 integrableOn_i2P2ll_outer)
    (tendsto_i2P2LLPrimitive_zero _ _) tendsto_i2P2LLPrimitive_one]
  ring

end QED.ThreeLoopD
