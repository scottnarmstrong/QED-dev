/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1980Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 1, mask 1980 on the path of set 3, tests

Some of the tests of `Sector1_1980Data.lean`. The file `Sector1_1980.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1980

/-- The group 18 of columns. -/
theorem group18 : lazyAnd (every (checkRelationFast params 18) relations)
    (every (checkStoredInGroup Common.factors params 18) storedLabels) = true := by decide +kernel


/-- The group 19 of columns. -/
theorem group19 : lazyAnd (every (checkRelationFast params 19) relations)
    (every (checkStoredInGroup Common.factors params 19) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector1_1980

end
