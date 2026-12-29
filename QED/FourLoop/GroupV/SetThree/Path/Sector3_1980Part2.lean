/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector3_1980Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 3, mask 1980 on the path of set 3, tests

Some of the tests of `Sector3_1980Data.lean`. The file `Sector3_1980.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector3_1980

/-- The group 11 of columns. -/
theorem group11 : lazyAnd (every (checkRelationFast params 11) relations)
    (every (checkStoredInGroup Common.factors params 11) storedLabels) = true := by decide +kernel


/-- The group 12 of columns. -/
theorem group12 : lazyAnd (every (checkRelationFast params 12) relations)
    (every (checkStoredInGroup Common.factors params 12) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector3_1980

end
