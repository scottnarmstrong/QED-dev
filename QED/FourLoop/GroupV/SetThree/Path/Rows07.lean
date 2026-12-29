/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows07Test
public import QED.FourLoop.GroupV.SetThree.Path.Chain
public import QED.FourLoop.GroupV.SetThree.Path.UpperOrigins
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.Upper03
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# Rows of the path of set 3 that have their stored values

For the rows 2, 3, 439, 440, 441 and 442 the stored values in `RowValues.lean` are the values of the
row: a multiple of the row is a combination of labels by relations of integration by parts, the
labels have their values from the sectors, and the sums are right. The theorems `hasRowValue_row…`
are the input of `pathTables`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetThree.Path.Rows07

path_rows_places "
Sector0_1001 Sector0_1009 Sector0_1016 Sector0_1017 Sector0_1465 Sector0_1528
Sector0_1529 Sector0_1715 Sector0_1721 Sector0_1723 Sector0_1777 Sector0_1781
Sector0_1784 Sector0_1785 Sector0_1788 Sector0_1905 Sector0_1909 Sector0_2032
Sector0_2033 Sector0_699 Sector0_727 Sector0_731 Sector0_733 Sector0_757
Sector0_758 Sector0_761 Sector0_765 Sector0_885 Sector0_889 Sector0_893
Sector0_947 Sector0_953 Sector0_985 Sector0_987 Sector0_989 Sector1_1005
Sector1_1013 Sector1_1020 Sector1_1341 Sector1_1404 Sector1_1405 Sector1_1494
Sector1_1495 Sector1_1525 Sector1_1853 Sector1_1901 Sector1_1916 Sector1_1965
Sector1_1973 Sector1_1980 Sector1_2005 Sector1_2006 Sector1_2021 Sector1_2036
Sector1_381 Sector1_509 Sector1_893 Sector1_957 Sector1_988 Sector1_989
"

/-- The row 2, its elimination and its sum belong together. -/
theorem rowTest2 : RowTest RowFactors.factors (Upper03.params 0) (pathRow 2) (Upper03.row 0) 13
    (fun j => Upper03.record j 0) row2 f2 (rowPowers 2) where
  side := Upper03.side0
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 3, its elimination and its sum belong together. -/
theorem rowTest3 : RowTest RowFactors.factors (Upper03.params 1) (pathRow 3) (Upper03.row 1) 13
    (fun j => Upper03.record j 1) row3 f3 (rowPowers 3) where
  side := Upper03.side1
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 439, its elimination and its sum belong together. -/
theorem rowTest439 : RowTest RowFactors.factors (Upper03.params 2) (pathRow 439) (Upper03.row 2) 13
    (fun j => Upper03.record j 2) row439 f439 (rowPowers 439) where
  side := Upper03.side2
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 440, its elimination and its sum belong together. -/
theorem rowTest440 : RowTest RowFactors.factors (Upper03.params 3) (pathRow 440) (Upper03.row 3) 13
    (fun j => Upper03.record j 3) row440 f440 (rowPowers 440) where
  side := Upper03.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 441, its elimination and its sum belong together. -/
theorem rowTest441 : RowTest RowFactors.factors (Upper03.params 4) (pathRow 441) (Upper03.row 4) 13
    (fun j => Upper03.record j 4) row441 f441 (rowPowers 441) where
  side := Upper03.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 442, its elimination and its sum belong together. -/
theorem rowTest442 : RowTest RowFactors.factors (Upper03.params 5) (pathRow 442) (Upper03.row 5) 13
    (fun j => Upper03.record j 5) row442 f442 (rowPowers 442) where
  side := Upper03.side5
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows07

namespace QED.FourLoop.GroupV.SetThree.Path

/-- The row 2 has its stored value. -/
theorem hasRowValue_row2 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 2)
    (rowPowers 2) (RowValues.value 2) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper03.upper Upper03.first_eq.1 Upper03.first_eq.2
    Upper03.relations Rows07.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows07.haveValues) (by decide)
    (List.mem_of_getElem? (i := 0) rfl) Rows07.rowTest2

/-- The row 3 has its stored value. -/
theorem hasRowValue_row3 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 3)
    (rowPowers 3) (RowValues.value 3) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper03.upper Upper03.first_eq.1 Upper03.first_eq.2
    Upper03.relations Rows07.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows07.haveValues) (by decide)
    (List.mem_of_getElem? (i := 1) rfl) Rows07.rowTest3

/-- The row 439 has its stored value. -/
theorem hasRowValue_row439 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 439)
    (rowPowers 439) (RowValues.value 439) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper03.upper Upper03.first_eq.1 Upper03.first_eq.2
    Upper03.relations Rows07.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows07.haveValues) (by decide)
    (List.mem_of_getElem? (i := 2) rfl) Rows07.rowTest439

/-- The row 440 has its stored value. -/
theorem hasRowValue_row440 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 440)
    (rowPowers 440) (RowValues.value 440) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper03.upper Upper03.first_eq.1 Upper03.first_eq.2
    Upper03.relations Rows07.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows07.haveValues) (by decide)
    (List.mem_of_getElem? (i := 3) rfl) Rows07.rowTest440

/-- The row 441 has its stored value. -/
theorem hasRowValue_row441 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 441)
    (rowPowers 441) (RowValues.value 441) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper03.upper Upper03.first_eq.1 Upper03.first_eq.2
    Upper03.relations Rows07.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows07.haveValues) (by decide)
    (List.mem_of_getElem? (i := 4) rfl) Rows07.rowTest441

/-- The row 442 has its stored value. -/
theorem hasRowValue_row442 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 442)
    (rowPowers 442) (RowValues.value 442) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper03.upper Upper03.first_eq.1 Upper03.first_eq.2
    Upper03.relations Rows07.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows07.haveValues) (by decide)
    (List.mem_of_getElem? (i := 5) rfl) Rows07.rowTest442

end QED.FourLoop.GroupV.SetThree.Path

end
