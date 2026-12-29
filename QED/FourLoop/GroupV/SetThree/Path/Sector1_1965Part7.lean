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

/-- The group 14 of columns. -/
theorem group14 : lazyAnd (every (checkRelationFast params 14) relations)
    (every (checkStoredInGroup Common.factors params 14) storedLabels) = true := by decide +kernel


/-- The group 15 of columns. -/
theorem group15 : lazyAnd (every (checkRelationFast params 15) relations)
    (every (checkStoredInGroup Common.factors params 15) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector1_1965

end
