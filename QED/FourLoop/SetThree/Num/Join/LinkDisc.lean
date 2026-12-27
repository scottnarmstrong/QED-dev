/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.NumbersFinal
public import QED.FourLoop.SetThree.Num.Disc.Point4Data
public import QED.FourLoop.SetThree.Num.Disc.D59.Path
public import QED.FourLoop.SetThree.Num.Disc.D16.Path
public import QED.FourLoop.SetThree.Num.Disc.D63.Path
public import QED.FourLoop.SetThree.Num.Disc.D63.Data
public import QED.FourLoop.SetThree.Num.Disc.D31.Path
public import QED.FourLoop.SetThree.Num.Disc.D1.Path
public import QED.FourLoop.SetThree.Num.Disc.D1.Data

/-!
# The discs and the conditions at `T = 23 / 4`

The discs are in the right half plane, the paths end at `T = 40` and `T = 3 / 8`, and the conditions
at `T = 23 / 4` are three functions of the system and the row at infinity.
-/

@[expose] public section

open QED.FourLoop.SetThree.Num.EndRows
open QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final
open NumData

theorem linkUnit1 : unitLink 1 row1 = true := by
  decide +kernel

theorem linkUnit3 : unitLink 3 row3 = true := by
  decide +kernel

theorem linkUnit6 : unitLink 6 row6 = true := by
  decide +kernel

theorem linkFar : farLink rowFar = true := by
  decide +kernel

theorem empty4 : end4.V = [] := rfl

theorem weight4 : ∀ i < 51, 0 < end4.u.getD i 0 := by
  decide +kernel

theorem right59 : rightTest base59 = true := by
  decide +kernel

theorem right16 : rightTest base16 = true := by
  decide +kernel

theorem right63 : rightTest base63 = true := by
  decide +kernel

theorem right31 : rightTest base31 = true := by
  decide +kernel

theorem right1 : rightTest base1 = true := by
  decide +kernel

theorem at40 : base63.isAt 1 40 1 = true := by
  decide +kernel

theorem at38 : base1.isAt (-1) 3 8 = true := by
  decide +kernel

theorem length63 : disc63.length = 26 := rfl

theorem length1 : disc1.length = 26 := rfl

end QED.FourLoop.SetThree.Num.Final
end
