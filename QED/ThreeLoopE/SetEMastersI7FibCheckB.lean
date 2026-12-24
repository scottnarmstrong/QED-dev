/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibData

/-!
# Kernel check of the last fibration
-/

public section

open QED.Polylog

namespace QED.ThreeLoopE

theorem i7Fib_checkLow :
    (i7FibTabLow.okInput i7FibInLow &&
      MwordSum.equal (i7FibTabLow.expand i7FibInLow) i7FibOutLow) = true := by
  decide +kernel

theorem i7Fib_checkHigh :
    (i7FibTabHigh.okInput i7FibInHigh &&
      MwordSum.equal (i7FibTabHigh.expand i7FibInHigh) i7FibOutHigh) = true := by
  decide +kernel

theorem i7Fib_tabHigh_ok : i7FibTabHigh.ok = true := by decide +kernel

theorem i7Fib_tabLow_ok : i7FibTabLow.ok = true := by decide +kernel

end QED.ThreeLoopE
