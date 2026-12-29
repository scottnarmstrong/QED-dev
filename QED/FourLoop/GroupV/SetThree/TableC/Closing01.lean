/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.TableC.Rows01
public import QED.FourLoop.GroupV.SetThree.TableC.Rows02
public import QED.FourLoop.GroupV.SetThree.TableC.Rows03
public import QED.FourLoop.GroupV.SetThree.TableC.Rows04
public import QED.FourLoop.GroupV.SetThree.TableC.Rows05
public import QED.FourLoop.GroupV.SetThree.TableC.Rows06
public import QED.FourLoop.GroupV.Relations.WideLimit
public import QED.FourLoop.GroupV.Relations.WideClosingRanges
public meta import QED.FourLoop.GroupV.Relations.TableLoader
import all QED.FourLoop.GroupV.Relations.WideTableFunctions
import all QED.FourLoop.GroupV.Relations.WideTableFunctionsOne
import all QED.FourLoop.GroupV.Relations.WideTableFunctionsTwo
import all QED.FourLoop.GroupV.Relations.WideTableFunctionsThree
import all QED.FourLoop.GroupV.Relations.WideTableFunctionsFour
import all QED.FourLoop.GroupV.Relations.WideTableFunctionsFive
import all QED.FourLoop.GroupV.Relations.WideTableFunctionsSix
import all QED.FourLoop.GroupV.Relations.WideTableFunctionsSeven
import all QED.FourLoop.GroupV.Relations.WideTableFunctionsEight
import all QED.FourLoop.GroupV.Relations.WideCompactRecords

/-!
# Closing rows for table C of set 3, part 1

The closing rows of all files `Rows01` to `Rows06` whose labels lie in part 1 of 1 of the
range of labels, added up. What is left at a label is again a closing row: the target, a final
integral, or a label in a vanishing sector. The theorems `Closing01.SR.Rows01` and so on say that
this table repeats the closing rows of the files.

The commands are explained in `TableLoader.lean`; they take the numbers from the files of the rows.
-/

public section

namespace QED.FourLoop.GroupV.SetThree.TableC

open Relations Relations.Wide

closing_table Closing01 1
  [Rows01, Rows02, Rows03, Rows04, Rows05, Rows06]

closing_ties Closing01 1
  [Rows01, Rows02, Rows03, Rows04, Rows05, Rows06]

/-- The sums of the closing rows in this part of the labels are a valid certificate. -/
theorem closing01 : Wide.File.Good Closing01.FI := Closing01.EN.good

end QED.FourLoop.GroupV.SetThree.TableC
