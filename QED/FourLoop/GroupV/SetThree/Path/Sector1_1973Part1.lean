/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Sector1_1973Data
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The sector with host 1, mask 1973 on the path of set 3, tests

Some of the tests of `Sector1_1973Data.lean`. The file `Sector1_1973.lean` joins them.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path


namespace QED.FourLoop.GroupV.SetThree.Path.Sector1_1973

/-- The relations without large numbers. -/
theorem shape : lazyAnd (every relationSorted relations)
    (every (checkRelationShape degZ degE params 37) relations) = true := by decide +kernel


/-- The stored labels without large numbers. -/
theorem stored :
    lazyAnd (every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) storedLabels)
    (every (checkStoredShape 37 (numberAt laneTable)) storedLabels) = true := by decide +kernel


end QED.FourLoop.GroupV.SetThree.Path.Sector1_1973

end
