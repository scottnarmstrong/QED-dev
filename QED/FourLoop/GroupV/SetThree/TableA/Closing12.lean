/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.TableA.Rows01
public import QED.FourLoop.GroupV.SetThree.TableA.Rows02
public import QED.FourLoop.GroupV.SetThree.TableA.Rows03
public import QED.FourLoop.GroupV.SetThree.TableA.Rows04
public import QED.FourLoop.GroupV.SetThree.TableA.Rows05
public import QED.FourLoop.GroupV.SetThree.TableA.Rows06
public import QED.FourLoop.GroupV.SetThree.TableA.Rows07
public import QED.FourLoop.GroupV.SetThree.TableA.Rows08
public import QED.FourLoop.GroupV.SetThree.TableA.Rows09
public import QED.FourLoop.GroupV.SetThree.TableA.Rows10
public import QED.FourLoop.GroupV.SetThree.TableA.Rows11
public import QED.FourLoop.GroupV.SetThree.TableA.Rows12
public import QED.FourLoop.GroupV.SetThree.TableA.Rows13
public import QED.FourLoop.GroupV.SetThree.TableA.Rows14
public import QED.FourLoop.GroupV.SetThree.TableA.Rows15
public import QED.FourLoop.GroupV.SetThree.TableA.Rows16
public import QED.FourLoop.GroupV.SetThree.TableA.Rows17
public import QED.FourLoop.GroupV.SetThree.TableA.Rows18
public import QED.FourLoop.GroupV.SetThree.TableA.Rows19
public import QED.FourLoop.GroupV.SetThree.TableA.Rows20
public import QED.FourLoop.GroupV.SetThree.TableA.Rows21
public import QED.FourLoop.GroupV.SetThree.TableA.Rows22
public import QED.FourLoop.GroupV.SetThree.TableA.Rows23
public import QED.FourLoop.GroupV.SetThree.TableA.Rows24
public import QED.FourLoop.GroupV.SetThree.TableA.Rows25
public import QED.FourLoop.GroupV.SetThree.TableA.Rows26
public import QED.FourLoop.GroupV.SetThree.TableA.Rows27
public import QED.FourLoop.GroupV.SetThree.TableA.Rows28
public import QED.FourLoop.GroupV.SetThree.TableA.Rows29
public import QED.FourLoop.GroupV.SetThree.TableA.Rows30
public import QED.FourLoop.GroupV.SetThree.TableA.Rows31
public import QED.FourLoop.GroupV.SetThree.TableA.Rows32
public import QED.FourLoop.GroupV.SetThree.TableA.Rows33
public import QED.FourLoop.GroupV.SetThree.TableA.Rows34
public import QED.FourLoop.GroupV.SetThree.TableA.Rows35
public import QED.FourLoop.GroupV.SetThree.TableA.Rows36
public import QED.FourLoop.GroupV.SetThree.TableA.Rows37
public import QED.FourLoop.GroupV.SetThree.TableA.Rows38
public import QED.FourLoop.GroupV.SetThree.TableA.Rows39
public import QED.FourLoop.GroupV.SetThree.TableA.Rows40
public import QED.FourLoop.GroupV.SetThree.TableA.Rows41
public import QED.FourLoop.GroupV.SetThree.TableA.Rows42
public import QED.FourLoop.GroupV.SetThree.TableA.Rows43
public import QED.FourLoop.GroupV.SetThree.TableA.Rows44
public import QED.FourLoop.GroupV.SetThree.TableA.Rows45
public import QED.FourLoop.GroupV.SetThree.TableA.Rows46
public meta import QED.FourLoop.GroupV.Relations.TableLoader
import all QED.FourLoop.GroupV.Relations.TableFunctions
import all QED.FourLoop.GroupV.Relations.TableFunctionsOne
import all QED.FourLoop.GroupV.Relations.TableFunctionsTwo
import all QED.FourLoop.GroupV.Relations.TableFunctionsThree
import all QED.FourLoop.GroupV.Relations.TableFunctionsFour
import all QED.FourLoop.GroupV.Relations.TableFunctionsFive
import all QED.FourLoop.GroupV.Relations.TableFunctionsSix
import all QED.FourLoop.GroupV.Relations.TableFunctionsSeven
import all QED.FourLoop.GroupV.Relations.CompactRecords

/-!
# Closing rows for table A of set 3, part 12

The closing rows of all files `Rows01` to `Rows46` whose labels lie in part 12 of 17 of the
range of labels, added up. What is left at a label is again a closing row: the target, a final
integral, or a label in a vanishing sector. The theorems `Closing12.SR.Rows01` and so on say that
this table repeats the closing rows of the files.

The commands are explained in `TableLoader.lean`; they take the numbers from the files of the rows.
-/

public section

namespace QED.FourLoop.GroupV.SetThree.TableA

open Relations

closing_table Closing12 12
  [Rows01, Rows02, Rows03, Rows04, Rows05, Rows06, Rows07, Rows08, Rows09, Rows10, Rows11, Rows12,
   Rows13, Rows14, Rows15, Rows16, Rows17, Rows18, Rows19, Rows20, Rows21, Rows22, Rows23, Rows24,
   Rows25, Rows26, Rows27, Rows28, Rows29, Rows30, Rows31, Rows32, Rows33, Rows34, Rows35, Rows36,
   Rows37, Rows38, Rows39, Rows40, Rows41, Rows42, Rows43, Rows44, Rows45, Rows46]

closing_ties Closing12 12
  [Rows01, Rows02, Rows03, Rows04, Rows05, Rows06, Rows07, Rows08, Rows09, Rows10, Rows11, Rows12,
   Rows13, Rows14, Rows15, Rows16, Rows17, Rows18, Rows19, Rows20, Rows21, Rows22, Rows23, Rows24,
   Rows25, Rows26, Rows27, Rows28, Rows29, Rows30, Rows31, Rows32, Rows33, Rows34, Rows35, Rows36,
   Rows37, Rows38, Rows39, Rows40, Rows41, Rows42, Rows43, Rows44, Rows45, Rows46]

/-- The sums of the closing rows in this part of the labels are a valid certificate. -/
theorem closing12 : Closing12.FI.Good := Closing12.EN.good

end QED.FourLoop.GroupV.SetThree.TableA
