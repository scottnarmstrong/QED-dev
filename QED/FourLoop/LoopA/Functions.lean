/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.Labels
public import QED.FourLoop.SetThree.Num.Statement

/-!
# The 57 functions of the squared mass

* `labVal T κ`: the limit of the value of a label for `d → 4`;
* `fn T i`: **the functions** `T ^ pow i * labVal T (label i)`.
-/

@[expose] public section

open Filter
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.LoopA

/-- The limit of a label for `d → 4`. -/
noncomputable def labVal (T : ℝ) (κ : ℕ) : ℝ := limUnder toFour fun d => (lab d T κ).re

/-- **The functions** at `d = 4`. -/
noncomputable def fn (T : ℝ) (i : Fin 57) : ℝ := T ^ pow i * labVal T (label i)

end QED.FourLoop.LoopA

end
