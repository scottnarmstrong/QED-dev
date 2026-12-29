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

/-- The relations without large numbers. -/
theorem shape : lazyAnd (every relationSorted relations)
    (every (checkRelationShape degZ degE params 23) relations) = true := by decide +kernel


/-- The stored labels without large numbers. -/
theorem stored :
    lazyAnd (every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) storedLabels)
    (every (checkStoredShape 23 (numberAt laneTable)) storedLabels) = true := by decide +kernel


/-- The meaning of the relations. -/
theorem meaning : every (checkSource Common.templates Common.changes Common.zeroSectors)
    sources = true := by decide +kernel


/-- The group 0 of columns. -/
theorem group00 : lazyAnd (every (checkRelationFast params 0) relations)
    (every (checkStoredInGroup Common.factors params 0) storedLabels) = true := by decide +kernel


/-- The group 1 of columns. -/
theorem group01 : lazyAnd (every (checkRelationFast params 1) relations)
    (every (checkStoredInGroup Common.factors params 1) storedLabels) = true := by decide +kernel


/-- The group 2 of columns. -/
theorem group02 : lazyAnd (every (checkRelationFast params 2) relations)
    (every (checkStoredInGroup Common.factors params 2) storedLabels) = true := by decide +kernel


/-- The group 3 of columns. -/
theorem group03 : lazyAnd (every (checkRelationFast params 3) relations)
    (every (checkStoredInGroup Common.factors params 3) storedLabels) = true := by decide +kernel


/-- The group 4 of columns. -/
theorem group04 : lazyAnd (every (checkRelationFast params 4) relations)
    (every (checkStoredInGroup Common.factors params 4) storedLabels) = true := by decide +kernel


/-- The group 5 of columns. -/
theorem group05 : lazyAnd (every (checkRelationFast params 5) relations)
    (every (checkStoredInGroup Common.factors params 5) storedLabels) = true := by decide +kernel


/-- The group 6 of columns. -/
theorem group06 : lazyAnd (every (checkRelationFast params 6) relations)
    (every (checkStoredInGroup Common.factors params 6) storedLabels) = true := by decide +kernel


/-- The group 7 of columns. -/
theorem group07 : lazyAnd (every (checkRelationFast params 7) relations)
    (every (checkStoredInGroup Common.factors params 7) storedLabels) = true := by decide +kernel


/-- The group 8 of columns. -/
theorem group08 : lazyAnd (every (checkRelationFast params 8) relations)
    (every (checkStoredInGroup Common.factors params 8) storedLabels) = true := by decide +kernel


/-- The group 9 of columns. -/
theorem group09 : lazyAnd (every (checkRelationFast params 9) relations)
    (every (checkStoredInGroup Common.factors params 9) storedLabels) = true := by decide +kernel


/-- The group 10 of columns. -/
theorem group10 : lazyAnd (every (checkRelationFast params 10) relations)
    (every (checkStoredInGroup Common.factors params 10) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector3_1980

end
