/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1404Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 1, mask 1404 on the path of set 3, tests

Some of the tests of `Sector1_1404Data.lean`. The file `Sector1_1404.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1404

/-- The group 3 of columns. -/
theorem group03 : lazyAnd (every (checkRelationFast params 3) relations)
    (every (checkStoredInGroup Common.factors params 3) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector1_1404

end
