/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cChk6

/-!
# Numerator of f3c: no term without `k₃`

Every term of the integrand contains `k₃`.
The check needs several GB of memory; the check modules import each other in a chain, so that they
are not run in parallel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss

theorem chkOne3 : eBound cLine cExt cLiftSign cNuL cLabels
    ![0, 0, 1] false 1
    [(5, 2), (4, 2), (8, 2), (3, 2), (6, 2), (0, 2), (1, 2), (7, 2), (2, 2)] = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
