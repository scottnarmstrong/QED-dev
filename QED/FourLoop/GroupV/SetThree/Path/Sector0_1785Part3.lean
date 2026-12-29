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

/-- The group 8 of columns. -/
theorem group08 : lazyAnd (every (checkRelationFast params 8) relations)
    (every (checkStoredInGroup Common.factors params 8) storedLabels) = true := by decide +kernel


/-- The group 9 of columns. -/
theorem group09 : lazyAnd (every (checkRelationFast params 9) relations)
    (every (checkStoredInGroup Common.factors params 9) storedLabels) = true := by decide +kernel


/-- The group 10 of columns. -/
theorem group10 : lazyAnd (every (checkRelationFast params 10) relations)
    (every (checkStoredInGroup Common.factors params 10) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector0_1785

end
