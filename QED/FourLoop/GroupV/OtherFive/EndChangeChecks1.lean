/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndChanges

/-!
# The checks of the changes of the families of the other five sets, part 1

The changes in `endChg1` and `endChg2` pass their check, for both signs of the external square.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.GroupV.OtherFive

/-- The changes of the list `endChg1` pass their check, for both signs. -/
theorem endChg1_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg1 s,
    (probS s).chOk ((probS s).tab m.k') m = true := by
  decide +kernel

/-- The changes of the list `endChg2` pass their check, for both signs. -/
theorem endChg2_ok : ∀ s ∈ [(-1 : ℤ), 1], ∀ m ∈ endChg2 s,
    (probS s).chOk ((probS s).tab m.k') m = true := by
  decide +kernel

end QED.FourLoop.GroupV.OtherFive
