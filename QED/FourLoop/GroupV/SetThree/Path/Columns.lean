/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Columns01
public import QED.FourLoop.GroupV.SetThree.Path.Columns02

/-!
# The change of columns of the path of set 3

All 25 groups of the 438 new columns.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Columns

open QED.Algebra.RatCert.Replay

/-- The groups of the new columns, in the order of the columns. -/
noncomputable def groups : ColumnGroupList :=
  .c group0 (.c group1 (.c group2 (.c group3 (.c group4 (.c group5 (.c group6 (.c group7
  (.c group8 (.c group9 (.c group10 (.c group11 (.c group12 (.c group13 (.c group14 (.c group15
  (.c group16 (.c group17 (.c group18 (.c group19 (.c group20 (.c group21 (.c group22 (.c group23
  (.c group24 .z))))))))))))))))))))))))

end QED.FourLoop.GroupV.SetThree.Path.Columns

end
