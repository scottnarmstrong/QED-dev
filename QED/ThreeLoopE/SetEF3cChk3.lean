/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cChk2

/-!
# Numerator of f3c: the weight of `k₃`

The weight of `k₃` in the integrand is at most `9`.
The check needs several GB of memory; the check modules import each other in a chain, so that they
are not run in parallel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss

theorem chkW3 : eBound cLine cExt cLiftSign cNuL cLabels
    ![0, 0, 1] true 10
    [(0, 0), (4, 0), (8, 0), (3, 0), (1, 0), (6, 2), (5, 2), (7, 2), (2, 2)] = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
