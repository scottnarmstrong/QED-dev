/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector0_2033Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 0, mask 2033 on the path of set 3, tests

Some of the tests of `Sector0_2033Data.lean`. The file `Sector0_2033.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector0_2033

/-- The group 5 of columns. -/
theorem group05 : lazyAnd (every (checkRelationFast params 5) relations)
    (every (checkStoredInGroup Common.factors params 5) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector0_2033

end
