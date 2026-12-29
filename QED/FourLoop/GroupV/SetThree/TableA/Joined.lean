/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.TableA.Closing01
public import QED.FourLoop.GroupV.SetThree.TableA.Closing02
public import QED.FourLoop.GroupV.SetThree.TableA.Closing03
public import QED.FourLoop.GroupV.SetThree.TableA.Closing04
public import QED.FourLoop.GroupV.SetThree.TableA.Closing05
public import QED.FourLoop.GroupV.SetThree.TableA.Closing06
public import QED.FourLoop.GroupV.SetThree.TableA.Closing07
public import QED.FourLoop.GroupV.SetThree.TableA.Closing08
public import QED.FourLoop.GroupV.SetThree.TableA.Closing09
public import QED.FourLoop.GroupV.SetThree.TableA.Closing10
public import QED.FourLoop.GroupV.SetThree.TableA.Closing11
public import QED.FourLoop.GroupV.SetThree.TableA.Closing12
public import QED.FourLoop.GroupV.SetThree.TableA.Closing13
public import QED.FourLoop.GroupV.SetThree.TableA.Closing14
public import QED.FourLoop.GroupV.SetThree.TableA.Closing15
public import QED.FourLoop.GroupV.SetThree.TableA.Closing16
public import QED.FourLoop.GroupV.SetThree.TableA.Closing17
public import QED.FourLoop.GroupV.Relations.JoinedLists
public meta import QED.FourLoop.GroupV.Relations.TableLoader

/-!
# Table A of set 3 as one certificate

The files `Rows01` to `Rows46` with the tables `Closing01` to `Closing17` of their closing rows are
one certificate. The theorem `Joined.joined` says that only the records of the tables from the
numbers `Joined.totals` on remain: the target, the final integrals and labels in vanishing sectors.
-/

public section

namespace QED.FourLoop.GroupV.SetThree.TableA

open Relations

joined_tables Joined
  [Rows01, Rows02, Rows03, Rows04, Rows05, Rows06, Rows07, Rows08, Rows09, Rows10, Rows11, Rows12,
   Rows13, Rows14, Rows15, Rows16, Rows17, Rows18, Rows19, Rows20, Rows21, Rows22, Rows23, Rows24,
   Rows25, Rows26, Rows27, Rows28, Rows29, Rows30, Rows31, Rows32, Rows33, Rows34, Rows35, Rows36,
   Rows37, Rows38, Rows39, Rows40, Rows41, Rows42, Rows43, Rows44, Rows45, Rows46]
  [Closing01, Closing02, Closing03, Closing04, Closing05, Closing06, Closing07, Closing08,
   Closing09, Closing10, Closing11, Closing12, Closing13, Closing14, Closing15, Closing16,
   Closing17]

end QED.FourLoop.GroupV.SetThree.TableA
