/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.TablePieces
public import QED.FourLoop.GroupV.SetThree.TableA.Joined
public import QED.FourLoop.GroupV.SetThree.Target
public meta import QED.FourLoop.GroupV.RemainingRows.RemainingRowsLoader
import all QED.FourLoop.GroupV.SetThree.TableA.Closing13

/-!
# The remaining rows of table A of set 3, part 13

The rows that remain in the table `Closing13` after all relations are used are compared with rows
of the target of the set. The theorem `Remaining13.piece` says that they agree up to the exceptions
`Remaining13.entries` and `Remaining13.rows`, which belong to the final integrals.

The command is explained in `RemainingRowsLoader`; it takes the numbers from the table and from the
target, and the kernel checks each test.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.TableA

remaining_rows Remaining13 Joined 13 against setThreeTarget

end QED.FourLoop.GroupV.SetThree.TableA
