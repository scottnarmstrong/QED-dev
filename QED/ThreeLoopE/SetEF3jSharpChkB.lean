/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpRows

/-!
# Kernel check for `jSharp - jSub`: the finite difference in `t`

The derivatives in `t` of the signed sum at `t = 0` satisfy the exponent condition of the reduced
graph.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

theorem jsChk_b1 : jpChk (fun m => jsV false m && (jpDt m).all (jsOk true)) (jsSb jsR1) = true := by
  decide +kernel

theorem jsChk_b2 : jpChk (fun m => jsV true m && (jpDt m).all (jsOk true)) (jsSb jsPh) = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3j
