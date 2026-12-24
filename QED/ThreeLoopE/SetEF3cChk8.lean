/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cChk7

/-!
# Numerator of f3c: the order at small momenta

The order of the integrand in the loop momenta is at least `5`.
The check needs several GB of memory; the check modules import each other in a chain, so that they
are not run in parallel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss

theorem chkSoft : eBound cLine cExt cLiftSign cNuL cLabels
    ![1, 1, 1] false 5
    [(5, 2), (6, 2), (4, 2), (7, 2), (3, 2), (8, 2), (1, 2), (0, 2), (2, 2)] = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
