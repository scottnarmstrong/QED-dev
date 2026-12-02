/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RestWire
import QED.ThreeLoopD.SetDMastersI12RFirst
import QED.ThreeLoopD.SetDMastersI12RSecondT2Fin
import QED.ThreeLoopD.SetDMastersI12RHighSBadResidual
import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceValue2
import QED.ThreeLoopD.SetDMastersI12RHighSBadFaceValue3
import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkValue2
import QED.ThreeLoopD.SetDMastersI12RHighSBadBulkValue3

/-!
# Set (d), master I₁₂: unconditional Laurent expansion

The four normalized derivatives of the remainder prove the truncated
Laurent expansion. The two higher derivatives use the separate exact
bulk and face evaluations.
-/

public section

namespace QED.ThreeLoopD

private theorem i12HSBadResidual_deriv_two :
    iteratedDeriv 2 i12HSBadResidual 0 = 2 * i12HSBadResidualValue2 := by
  have H := i12HSBadCoeff_add i12HSBadQreg_analytic_and_jet.1 analyticAt_i12HSBadFaceHol 2
  change i12HSBadCoeff i12HSBadResidual 2 = _ at H
  rw [i12HSBadQreg_coeff_two, i12HSBadFaceHol_coeff_two] at H
  norm_num [i12HSBadCoeff, i12HSBadResidualValue2] at H ⊢
  linear_combination 2 * H

private theorem i12HSBadResidual_deriv_three :
    iteratedDeriv 3 i12HSBadResidual 0 = 6 * i12HSBadResidualValue3 := by
  have H := i12HSBadCoeff_add i12HSBadQreg_analytic_and_jet.1 analyticAt_i12HSBadFaceHol 3
  change i12HSBadCoeff i12HSBadResidual 3 = _ at H
  rw [i12HSBadQreg_coeff_three, i12HSBadFaceHol_coeff_three] at H
  norm_num [i12HSBadCoeff, i12HSBadResidualValue3] at H ⊢
  linear_combination 6 * H

/-- The order-three truncated Laurent expansion of set (d) master integral I₁₂. -/
theorem hasTruncLaurent_setDMasterI12 :
    HasTruncLaurent setDMasterI12 setDLaurentI12 3 :=
  hasTruncLaurent_setDMasterI12_of_coeffs iteratedDeriv_one_i12Rest iteratedDeriv_two_i12Rest
    (i12Rest_coeff_three_of_badResidual i12HSBadResidual_deriv_two)
    (i12Rest_coeff_four_of_badResidual i12HSBadResidual_deriv_three)

end QED.ThreeLoopD
