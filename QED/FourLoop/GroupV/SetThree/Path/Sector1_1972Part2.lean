/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1972Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 1, mask 1972 on the path of set 3, tests

Some of the tests of `Sector1_1972Data.lean`. The file `Sector1_1972.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1972

/-- The group 10 of columns. -/
theorem group10 : lazyAnd (every (checkRelationFast params 10) relations)
    (every (checkStoredInGroup Common.factors params 10) storedLabels) = true := by decide +kernel


/-- The group 11 of columns. -/
theorem group11 : lazyAnd (every (checkRelationFast params 11) relations)
    (every (checkStoredInGroup Common.factors params 11) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector1_1972

end
