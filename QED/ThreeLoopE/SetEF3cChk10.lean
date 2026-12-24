/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cChk9

/-!
# Numerator of f3c: the leading part at the block `P`

The part of weight `12` in `k₂, k₃` has the Gaussian mean `cLeadL`, up to monomials with
`s₂, s₃, c₁₂, c₁₃`.
The check needs several GB of memory; the check modules import each other in a chain, so that they
are not run in parallel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss

theorem chkP : eTop cLine cExt cLiftSign cNuL cLabels ![0, 1, 1] 12
    [(5, 2), (6, 2), (3, 0), (4, 2), (7, 2), (2, 2), (8, 2), (0, 0), (1, 2)]
    [1, 2, 4, 5]
    [(8, 0), (7, 0), (6, 0), (3, 0), (0, 0), (5, 1), (4, 1), (2, 1), (1, 1)]
    cLeadL = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
