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

/-- The group 20 of columns. -/
theorem group20 : lazyAnd (every (checkRelationFast params 20) relations)
    (every (checkStoredInGroup Common.factors params 20) storedLabels) = true := by decide +kernel


/-- The group 21 of columns. -/
theorem group21 : lazyAnd (every (checkRelationFast params 21) relations)
    (every (checkStoredInGroup Common.factors params 21) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector1_1980

end
