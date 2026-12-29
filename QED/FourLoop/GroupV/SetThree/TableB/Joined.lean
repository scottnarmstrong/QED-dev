/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.TableB.Closing01
public import QED.FourLoop.GroupV.Relations.WideJoinedLists
public meta import QED.FourLoop.GroupV.Relations.TableLoader

/-!
# Table B of set 3 as one certificate

The files `Rows01` to `Rows06` with the tables `Closing01` to `Closing01` of their closing rows are
one certificate. The theorem `Joined.joined` says that only the records of the tables from the
numbers `Joined.totals` on remain: the target, the final integrals and labels in vanishing sectors.
-/

public section

namespace QED.FourLoop.GroupV.SetThree.TableB

open Relations Relations.Wide

joined_tables Joined
  [Rows01, Rows02, Rows03, Rows04, Rows05, Rows06]
  [Closing01]

end QED.FourLoop.GroupV.SetThree.TableB
