/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cChk3

/-!
# Numerator of f3c: the weight of `k₁` at fixed `k₂ + k₁`

The weight of `k₁` in the momenta `k₁, k₂ + k₁, k₃` is at most `6`.
The check needs several GB of memory; the check modules import each other in a chain, so that they
are not run in parallel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss

theorem chkE12 : eBound (gAct cLine cA12) cExt cLiftSign cNuL cLabels
    ![1, 0, 0] true 7
    [(5, 0), (8, 0), (4, 0), (2, 0), (7, 0), (6, 2), (3, 2), (1, 2), (0, 2)] = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
