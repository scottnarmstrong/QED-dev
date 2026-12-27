/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Statement
import QED.FourLoop.SetThree.Num.LimitMass

/-!
# Group III: the function of the mass is holomorphic for `Re T > 0`

`massiveHolo` proves the statement `MassiveHolo`. The proof is `massive_holo`: the function is a
constant times a sum of three Laplace transforms of an integrable density.
-/

public section

namespace QED.FourLoop.SetThree.Num

/-- **Step I1, the function of the mass** is holomorphic for `Re T > 0`. -/
theorem massiveHolo : MassiveHolo := massive_holo

end QED.FourLoop.SetThree.Num

end
