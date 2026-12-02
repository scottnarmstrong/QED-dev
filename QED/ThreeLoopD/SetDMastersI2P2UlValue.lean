/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlBranches
public import QED.Polylog.Zeta5
import QED.ThreeLoopD.SetDMastersI2P2UlHighValue
import QED.ThreeLoopD.SetDMastersI2P2UlLowLeft
import QED.ThreeLoopD.SetDMastersI2P2UlLowRight
import QED.Polylog.ParamHPL

/-!
# Exact mixed moment for the set (d) master I₂

The difference of the endpoint values gives the rationalized low branch.
Adding the high branch recovers the mixed moment in the reduction of
the second Taylor coefficient.
-/

public section

open Set Real MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

/-- Exact evaluation of the low branch of the mixed moment. -/
theorem integral_i2P2Ul_lowMarginal :
    (∫ q in Ioi (0 : ℝ), i2P2Ul_lowMarginal q) =
      487/4*zeta5-125/12*π^2*zeta3+37/360*π^4-2*π^2*log 2+
        7/2*π^2-27*zeta3 := by
  rw [integral_i2P2Ul_lowMarginal_eq_kernel,
    ParamHPL.setIntegral_Ioo_deriv zero_lt_one (fun _ ht => hasDerivAt_i2P2Ul_lowPrim ht)
      integrableOn_i2P2Ul_lowKernel (tendsto_i2P2Ul_lowPrim_zero _ _) tendsto_i2P2Ul_lowPrim_one]
  ring

private theorem integrableOn_i2P2Ul_lowBranch :
    IntegrableOn i2P2Ul_lowMarginal (Ioi 0) := by
  refine (integrableOn_i2P2Ul_marginal.sub integrableOn_i2P2Ul_highMarginal).congr_fun
    (fun q hq => ?_) measurableSet_Ioi
  change i2P2Ul_marginal q - i2P2Ul_highMarginal q = i2P2Ul_lowMarginal q
  rw [i2P2Ul_marginal_split hq.out, add_sub_cancel_right]

/-- The mixed logarithmic moment in the second Taylor coefficient of the master I₂. -/
theorem integral_i2P2Ul :
    (∫ z in i2Dom, i2P2Ul z) = 539/4*zeta5-143/12*π^2*zeta3+
      61/180*π^4-34*zeta3+π^2/3+2*π^2*log 2 := by
  rw [integral_i2P2Ul_eq_marginal]
  calc
    _ = ∫ q in Ioi (0 : ℝ), (i2P2Ul_lowMarginal q + i2P2Ul_highMarginal q) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hq => i2P2Ul_marginal_split hq.out
    _ = _ := by
      rw [integral_add integrableOn_i2P2Ul_lowBranch integrableOn_i2P2Ul_highMarginal,
        integral_i2P2Ul_lowMarginal, integral_i2P2Ul_highMarginal]
      ring

end QED.ThreeLoopD
