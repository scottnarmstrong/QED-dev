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
import all QED.FourLoop.GroupV.SetThree.TableA.Closing16

/-!
# The remaining rows of table A of set 3, part 16

The rows that remain in the table `Closing16` after all relations are used are compared with rows
of the target of the set. The theorem `Remaining16.piece` says that they agree up to the exceptions
`Remaining16.entries` and `Remaining16.rows`, which belong to the final integrals.

The command is explained in `RemainingRowsLoader`; it takes the numbers from the table and from the
target, and the kernel checks each test.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.TableA

remaining_rows Remaining16 Joined 16 against setThreeTarget

end QED.FourLoop.GroupV.SetThree.TableA
