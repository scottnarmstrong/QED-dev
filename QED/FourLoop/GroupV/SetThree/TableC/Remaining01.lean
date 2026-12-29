/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.TablePieces
public import QED.FourLoop.GroupV.SetThree.TableC.Joined
public meta import QED.FourLoop.GroupV.RemainingRows.RemainingRowsLoader
import all QED.FourLoop.GroupV.SetThree.TableC.Closing01

/-!
# The remaining rows of table C of set 3

The rows that remain in the table `Closing01` after all relations are used are the exceptions
`Remaining01.entries`, apart from rows whose labels belong to vanishing sectors
(`Remaining01.piece`). They belong to the final integrals and to the remaining rows of the other
tables.

The command is explained in `RemainingRowsLoader`; it takes the numbers from the table, and the
kernel checks each test.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.TableC

remaining_rows Remaining01 Joined 1

end QED.FourLoop.GroupV.SetThree.TableC
