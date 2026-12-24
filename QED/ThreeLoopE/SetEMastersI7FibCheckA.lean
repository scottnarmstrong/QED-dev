/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibData

/-!
# Kernel check of the third fibration
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

theorem i7Fib_checkA :
    (i7FibTabA.okInput i7FibInA &&
      MwordSum.equal (i7FibTabA.expand i7FibInA) i7FibOutA) = true := by
  decide +kernel

theorem i7Fib_tabA_ok : i7FibTabA.ok = true := by decide +kernel

end QED.ThreeLoopE
