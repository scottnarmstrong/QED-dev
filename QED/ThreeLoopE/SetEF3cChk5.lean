/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cChk4

/-!
# Numerator of f3c: the weight of `k₃` at fixed `k₂ + k₃`

The weight of `k₃` in the momenta `k₁, k₂ + k₃, k₃` is at most `6`.
The check needs several GB of memory; the check modules import each other in a chain, so that they
are not run in parallel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss

theorem chkE32 : eBound (gAct cLine cA32) cExt cLiftSign cNuL cLabels
    ![0, 0, 1] true 7
    [(3, 0), (5, 0), (6, 0), (4, 2), (7, 2), (8, 2), (1, 2), (0, 0), (2, 2)] = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
