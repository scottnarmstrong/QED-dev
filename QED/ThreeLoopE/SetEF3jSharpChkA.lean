/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpRows

/-!
# Kernel check for `jSharp - jSub`: the reduced graph at `t = 1`

The difference of the signed sums at `t = 1` and `t = 0` satisfies the exponent condition of the
reduced graph without a gate in `t`.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

theorem jsChk_a1 : jpChk (fun m => jsV false m && jsOk false m) (jsSd jsR1) = true := by
  decide +kernel

theorem jsChk_a2 : jpChk (fun m => jsV true m && jsOk false m) (jsSd jsPh) = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3j
