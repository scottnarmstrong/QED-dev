/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeCertificate
public import QED.ThreeLoopE.SetEMastersI6Value

/-!
# Laurent expansion of set (e) master I6

The finite dotted master supplies two coefficients to the Laurent wire.
The wire combines them with the four lower-master expansions under
the stated integration-by-parts relation.
-/

public section

open QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The linear coefficient of the finite dotted master. -/
theorem deriv_setEI6F_zero : deriv setEI6F 0 = setEI6F1 := by
  rw [i6_deriv_eq_endpoint, i6_derivative_endpoint_value]
  unfold setEI6F1
  push_cast
  ring

/-- Recover the I6 Laurent expansion from its finite dotted master and the lower masters. -/
theorem hasTruncLaurent_setEI6_of_I6Rel {M : SetEMasters} (hrel : M.I6Rel setEI6F)
    (h17 : HasTruncLaurent M.I17 setELaurentI17 2)
    (h14 : HasTruncLaurent M.I14 setDLaurentI14 3)
    (h12 : HasTruncLaurent M.I12 setDLaurentI12 3)
    (h18 : HasTruncLaurent M.I18 setDLaurentI18 3) :
    HasTruncLaurent M.I6 setELaurentI6 2 :=
  hasTruncLaurent_setEI6_of_rel analyticAt_setEI6F setEI6F_zero deriv_setEI6F_zero hrel
    h17 h14 h12 h18

end QED.ThreeLoopE
