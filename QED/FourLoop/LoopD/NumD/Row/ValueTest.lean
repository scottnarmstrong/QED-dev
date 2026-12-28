/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.KnownLimit
public import QED.FourLoop.LoopD.NumD.Row.Names

/-!
# The value at infinity and the decimal number

At infinity the row has the value `startWeight / 16 + knownWeight * (5 * ζ(5))`.

* `value_test`: this value, with the stored decimals of `ζ(5)` and an allowance for their error,
  and the error `radius` of the row together are within `1 / 10 ^ 50` of the rational number
  `decimal`.
-/

public section

open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Row

theorem value_test : |startWeight / 16 + knownWeight * (5 * zetaFive) - decimal| +
    5 * |knownWeight| / 10 ^ 90 ≤ 1 / 10 ^ 50 - radius := by
  decide +kernel

end QED.FourLoop.LoopD.NumD.Row

end
