/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.NumbersFinal
public import QED.FourLoop.SetThree.Num.Disc.Point9Data
public import QED.FourLoop.SetThree.Num.Disc.Point13Data

/-!
# The relations of the points `16` and `1`

The entries, the errors and the weights of the stored conditions are those of the proved rows.
-/

@[expose] public section

open QED.FourLoop.SetThree.Num.EndRows
open QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final
open NumData

/-- The relation of the point `16`, at `T = 9`. -/
theorem link16 :
    innerLink AtSixteen.row AtSixteen.cert.wt 51 (2 ^ 37) (2 ^ 40) end9 row16 = true := by
  decide +kernel

/-- The first relation of the point `1`, at `T = 13 / 8`. -/
theorem link1a :
    innerLink AtOne.rowA AtOne.cert.wt 50 (2 ^ 33) (2 ^ 40) end13 row1a = true := by
  decide +kernel

/-- The second relation of the point `1`, at `T = 13 / 8`. -/
theorem link1b :
    innerLink AtOne.rowB AtOne.cert.wt 50 (2 ^ 32) (2 ^ 40) end13 row1b = true := by
  decide +kernel


end QED.FourLoop.SetThree.Num.Final
end
