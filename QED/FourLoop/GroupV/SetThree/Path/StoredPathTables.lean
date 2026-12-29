/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.PathTables
meta import QED.FourLoop.GroupV.Path.NumberedProofs
import QED.FourLoop.GroupV.Path.NumberedProofs
import QED.FourLoop.GroupV.SetThree.Path.Rows01
import QED.FourLoop.GroupV.SetThree.Path.Rows02
import QED.FourLoop.GroupV.SetThree.Path.Rows02Rest1
import QED.FourLoop.GroupV.SetThree.Path.Rows03
import QED.FourLoop.GroupV.SetThree.Path.Rows04
import QED.FourLoop.GroupV.SetThree.Path.Rows05
import QED.FourLoop.GroupV.SetThree.Path.Rows06
import QED.FourLoop.GroupV.SetThree.Path.Rows07
import QED.FourLoop.GroupV.SetThree.Path.Rows08
import QED.FourLoop.GroupV.SetThree.Path.Rows09
import QED.FourLoop.GroupV.SetThree.Path.TablesFromRows

/-!
# The tables along the path of set 3

Each of the 796 rows along the path has its stored value, and the products of these rows with a
change of columns have limits that solve the equations of the path. So the tables along the path
exist, without any assumption. The stored numbers are imported only for the proof: a module that
imports this one does not load them.
-/

public section

namespace QED.FourLoop.GroupV.SetThree.Path

open QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

/-- **All rows along the path of set 3 have their stored values.** -/
private theorem hasRowValue : ∀ i < 796, HasRowValue toFour Common.factors RowFactors.factors
    (pathRow i) (rowPowers i) (RowValues.value i) :=
  numbered_proofs% hasRowValue_row

/-- **The tables along the path of set 3.** -/
noncomputable def storedPathTables :
    PathTables toFour (n := 358) (N := 438) (by norm_num) pathTableRow
      (fun i => hostDenominator (pathFunction i)) pathLead pathCoefficient :=
  tablesOfRows hasRowValue

end QED.FourLoop.GroupV.SetThree.Path

end
