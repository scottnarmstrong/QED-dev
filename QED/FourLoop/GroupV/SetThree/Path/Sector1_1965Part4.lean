/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1965Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 1, mask 1965 on the path of set 3, tests

Some of the tests of `Sector1_1965Data.lean`. The file `Sector1_1965.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1965

/-- The group 7 of columns. -/
theorem group07 : lazyAnd (every (checkRelationFast params 7) relations)
    (every (checkStoredInGroup Common.factors params 7) storedLabels) = true := by decide +kernel


/-- The group 8 of columns. -/
theorem group08 : lazyAnd (every (checkRelationFast params 8) relations)
    (every (checkStoredInGroup Common.factors params 8) storedLabels) = true := by decide +kernel


/-- The group 9 of columns. -/
theorem group09 : lazyAnd (every (checkRelationFast params 9) relations)
    (every (checkStoredInGroup Common.factors params 9) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector1_1965

end
