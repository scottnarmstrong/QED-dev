/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2Wire
import QED.ThreeLoopD.SetDMastersI2Analytic
import QED.ThreeLoopD.SetDMastersI2P0Val
import QED.ThreeLoopD.SetDMastersI2P1FTot
import QED.ThreeLoopD.SetDMastersI2P2Integrable
import QED.ThreeLoopD.SetDMastersI2P2LLValue
import QED.ThreeLoopD.SetDMastersI2P2UUValue
import QED.ThreeLoopD.SetDMastersI2P2UlValue

/-!
# Laurent expansion of the set (d) master I₂

The three logarithmic moments evaluate the quadratic Taylor coefficient
of the analytic parametric integral. Together with the constant and
linear coefficients they give the truncated Laurent expansion.
-/

public section

namespace QED.ThreeLoopD

/-- The quadratic Taylor coefficient of the set (d) master I₂. -/
theorem iteratedDeriv_i2PInt_two :
    iteratedDeriv 2 i2PInt 0 / 2 = i2P2 :=
  iteratedDeriv_i2PInt_two_of_values integrableOn_i2P2UU integrableOn_i2P2ll
    integral_i2P2UU integral_i2P2Ul integral_i2P2ll

/-- The regulated set (d) master I₂ has its exact truncated Laurent expansion. -/
theorem hasTruncLaurent_setDMasterI2 :
    HasTruncLaurent setDMasterI2 setDLaurentI2 2 :=
  hasTruncLaurent_setDMasterI2_of_coeffs i2PInt_zero_eq iteratedDeriv_i2PInt_one
    iteratedDeriv_i2PInt_two

end QED.ThreeLoopD
