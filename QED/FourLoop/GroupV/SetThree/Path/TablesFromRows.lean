/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
public import QED.FourLoop.GroupV.SetThree.PathTables
import QED.FourLoop.GroupV.SetThree.Path.Products
import QED.FourLoop.GroupV.SetThree.Path.System
import QED.FourLoop.GroupV.SetThree.Path.TablesFromTests

/-!
# The tables along the path of set 3 from the values of the rows

The products of the 796 stored rows with a change of columns, their limits and the identities
between the limits are proved. So the tables along the path follow from one statement: each row has
its stored value. The products and the limits are imported only for the proof, so a file that
imports this one does not load them.
-/

public section

namespace QED.FourLoop.GroupV.SetThree.Path

open QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

/-- **The tables along the path of set 3**, from the values of the 796 rows. -/
noncomputable def tablesOfRows
    (rows : ∀ i < 796, HasRowValue toFour Common.factors RowFactors.factors (pathRow i)
      (rowPowers i) (RowValues.value i)) :
    PathTables toFour (n := 358) (N := 438) (by norm_num) pathTableRow
      (fun i => hostDenominator (pathFunction i)) pathLead pathCoefficient :=
  tablesOfTests rows Products.value Products.columns Products.cover Products.sides Products.products
    System.factor_ne_zero System.system System.coefficient_eq System.relation

end QED.FourLoop.GroupV.SetThree.Path

end
