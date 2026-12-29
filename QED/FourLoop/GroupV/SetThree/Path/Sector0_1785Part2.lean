/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector0_1785Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 0, mask 1785 on the path of set 3, tests

Some of the tests of `Sector0_1785Data.lean`. The file `Sector0_1785.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_1785

/-- The group 5 of columns. -/
theorem group05 : lazyAnd (every (checkRelationFast params 5) relations)
    (every (checkStoredInGroup Common.factors params 5) storedLabels) = true := by decide +kernel


/-- The group 6 of columns. -/
theorem group06 : lazyAnd (every (checkRelationFast params 6) relations)
    (every (checkStoredInGroup Common.factors params 6) storedLabels) = true := by decide +kernel


/-- The group 7 of columns. -/
theorem group07 : lazyAnd (every (checkRelationFast params 7) relations)
    (every (checkStoredInGroup Common.factors params 7) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector0_1785

end
