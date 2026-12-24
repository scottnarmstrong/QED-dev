/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cChk8

/-!
# Numerator of f3c: the total degree

The total weight is at most `14`, and the Gaussian mean of the part of weight `14` has no monomial
without a mean `s_a`.
The check needs several GB of memory; the check modules import each other in a chain, so that they
are not run in parallel.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open SetEGauss

theorem chkSeven : eSeven cLine cExt cLiftSign cNuL cLabels
    [(5, 2), (6, 2), (4, 2), (8, 2), (1, 2), (3, 2), (0, 2), (7, 2), (2, 2)] = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3c
