/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector1_2036Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 1, mask 2036 on the path of set 3, tests

Some of the tests of `Sector1_2036Data.lean`. The file `Sector1_2036.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_2036

/-- The group 2 of columns. -/
theorem group02 : lazyAnd (every (checkRelationFast params 2) relations)
    (every (checkStoredInGroup Common.factors params 2) storedLabels) = true := by decide +kernel


/-- The group 3 of columns. -/
theorem group03 : lazyAnd (every (checkRelationFast params 3) relations)
    (every (checkStoredInGroup Common.factors params 3) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector1_2036

end
