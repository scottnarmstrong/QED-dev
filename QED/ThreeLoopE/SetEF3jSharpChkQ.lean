/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3jSharpRows

/-!
# Kernel check for `jSharp - jSub`: the terms with `P`

Every monomial of the terms with `P` has order three in `u, v`, the part without `u` has the factor
`(1 - x) ^ 2`, and the outer block has positive soft order.
-/

public section

namespace QED.ThreeLoopE.SetEF3j

open QED.Algebra.IBPCert

/-- **The part without `u` has the factor `(1 - x) ^ 2`.** -/
theorem jsQ_split :
    (jpSum [([-1], jsQ), ([1], jsQ1), ([1], jsQ0), ([1], jsXX jsQ0)]).isEmpty = true := by
  decide +kernel

theorem jsLab_Q : (jsQ1.all (jsLab 1 2 0) && (jsQ0.all (jsLab 0 3 0) && jsQM.all (jsLab 0 2 1)) &&
    ((jsSp jsR1).all (jsLab 0 2 1) && (jsSp jsPh).all (jsLab 1 2 0))) = true := by
  decide +kernel

end QED.ThreeLoopE.SetEF3j
