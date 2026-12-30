/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChanges

/-!
# The checks of the changes of the families of the other five sets, part 2

The changes in `endChg3` and `endChg4` pass their check, for both signs of the external square.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.GroupV.OtherFive

/-- The changes of the list `endChg3` pass their check, for both signs. -/
theorem endChg3_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg3 s,
    (probS s).chOk ((probS s).tab m.k') m = true := by
  decide +kernel

/-- The changes of the list `endChg4` pass their check, for both signs. -/
theorem endChg4_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg4 s,
    (probS s).chOk ((probS s).tab m.k') m = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
