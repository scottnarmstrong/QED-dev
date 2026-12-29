/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows09Test
public import QED.FourLoop.GroupV.SetThree.Path.Chain
public import QED.FourLoop.GroupV.SetThree.Path.UpperOrigins
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.Upper24
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# Rows of the path of set 3 that have their stored values

For the row 360 the stored values in `RowValues.lean` are the values of the row: a multiple of the
row is a combination of labels by relations of integration by parts, the labels have their values
from the sectors, and the sums are right. The theorems `hasRowValue_row…` are the input of
`pathTables`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetThree.Path.Rows09

path_rows_places "
Sector0_1001 Sector0_1003 Sector0_1009 Sector0_1011 Sector0_1013 Sector0_1016
Sector0_1017 Sector0_1018 Sector0_1020 Sector0_1405 Sector0_1465 Sector0_1467
Sector0_1469 Sector0_1528 Sector0_1529 Sector0_1715 Sector0_1717 Sector0_1719
Sector0_1721 Sector0_1723 Sector0_1777 Sector0_1779 Sector0_1780 Sector0_1781
Sector0_1784 Sector0_1785 Sector0_1786 Sector0_1788 Sector0_1905 Sector0_1907
Sector0_1909 Sector0_2032 Sector0_2033 Sector0_2034 Sector0_575 Sector0_607
Sector0_639 Sector0_671 Sector0_687 Sector0_695 Sector0_699 Sector0_701
Sector0_703 Sector0_727 Sector0_731 Sector0_733 Sector0_735 Sector0_749
Sector0_751 Sector0_755 Sector0_757 Sector0_758 Sector0_759 Sector0_761
Sector0_763 Sector0_764 Sector0_765 Sector0_766 Sector0_831 Sector0_863
Sector0_885 Sector0_887 Sector0_889 Sector0_891 Sector0_892 Sector0_893
Sector0_923 Sector0_947 Sector0_949 Sector0_951 Sector0_953 Sector0_954
Sector0_955 Sector0_956 Sector0_957 Sector0_985 Sector0_987 Sector0_989
Sector1_1005 Sector1_1013 Sector1_1014 Sector1_1020 Sector1_1341 Sector1_1343
Sector1_1374 Sector1_1375 Sector1_1391 Sector1_1404 Sector1_1405 Sector1_1406
Sector1_1455 Sector1_1463 Sector1_1470 Sector1_1494 Sector1_1495 Sector1_1502
Sector1_1511 Sector1_1525 Sector1_1526 Sector1_1839 Sector1_1853 Sector1_1854
Sector1_1901 Sector1_1916 Sector1_1959 Sector1_1965 Sector1_1973 Sector1_1974
Sector1_1980 Sector1_2005 Sector1_2006 Sector1_2021 Sector1_2036 Sector1_351
Sector1_381 Sector1_383 Sector1_415 Sector1_447 Sector1_478 Sector1_479
Sector1_509 Sector1_510 Sector1_831 Sector1_861 Sector1_862 Sector1_863
Sector1_879 Sector1_893 Sector1_894 Sector1_926 Sector1_927 Sector1_943
Sector1_951 Sector1_957 Sector1_958 Sector1_988 Sector1_989 Sector1_990
"

/-- The parameters of the test of the row 360; the multiple of the row needs digits of 86 bits. -/
noncomputable def params360 : PackParams := { Upper24.params 0 with w := 86 }

/-- The row 360, its elimination and its sum belong together. -/
theorem rowTest360 : RowTest RowFactors.factors params360 (pathRow 360) (Upper24.row 0) 34
    (fun j => Upper24.record j 0) row360 f360 (rowPowers 360) where
  side := by decide +kernel
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows09

namespace QED.FourLoop.GroupV.SetThree.Path

/-- The row 360 has its stored value. -/
theorem hasRowValue_row360 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 360)
    (rowPowers 360) (RowValues.value 360) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper24.upper Upper24.first_eq.1 Upper24.first_eq.2
    Upper24.relations Rows09.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows09.haveValues) (by decide)
    (List.mem_of_getElem? (i := 0) rfl) Rows09.rowTest360

end QED.FourLoop.GroupV.SetThree.Path

end
