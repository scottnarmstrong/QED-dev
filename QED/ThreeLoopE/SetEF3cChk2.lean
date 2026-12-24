/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cChk1

/-!
# Numerator of f3c: the weight of `k₂`

The weight of `k₂` in the integrand is at most `9`.
The check needs several GB of memory; the check modules import each other in a chain, so that they
are not run in parallel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss

theorem chkW2 : eBound cLine cExt cLiftSign cNuL cLabels
    ![0, 1, 0] true 10
    [(7, 0), (2, 0), (5, 2), (6, 2), (3, 0), (4, 2), (8, 2), (0, 0), (1, 2)] = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
