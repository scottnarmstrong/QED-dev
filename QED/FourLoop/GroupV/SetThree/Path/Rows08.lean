/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows08Test
public import QED.FourLoop.GroupV.SetThree.Path.Chain
public import QED.FourLoop.GroupV.SetThree.Path.UpperOrigins
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.Upper01
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# Rows of the path of set 3 that have their stored values

For the rows 0, 375, 376, 379 and 438 the stored values in `RowValues.lean` are the values of the
row: a multiple of the row is a combination of labels by relations of integration by parts, the
labels have their values from the sectors, and the sums are right. The theorems `hasRowValue_row…`
are the input of `pathTables`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetThree.Path.Rows08

path_rows_places "
Sector0_1715 Sector0_1717 Sector0_1719 Sector0_1721 Sector0_1723 Sector0_1777
Sector0_1780 Sector0_1781 Sector0_1784 Sector0_1785 Sector0_1788 Sector0_607
Sector0_671 Sector0_687 Sector0_695 Sector0_699 Sector0_701 Sector0_703
Sector0_727 Sector0_731 Sector0_733 Sector0_735 Sector0_749 Sector0_757
Sector0_758 Sector0_761 Sector0_764 Sector0_765 Sector0_831 Sector0_885
Sector0_889 Sector0_892 Sector0_893 Sector0_923 Sector0_947 Sector0_954
Sector0_955 Sector0_985 Sector0_987 Sector0_989 Sector1_1343 Sector1_1405
Sector1_1455 Sector1_1463 Sector1_1470 Sector1_1839 Sector1_1853 Sector1_1854
Sector1_1959 Sector1_1965 Sector1_1973 Sector1_1974 Sector1_1980 Sector1_351
Sector1_415 Sector1_447 Sector1_478 Sector1_479 Sector1_831 Sector1_861
Sector1_862 Sector1_863 Sector1_926 Sector1_927 Sector1_943 Sector1_951
Sector1_957 Sector1_958 Sector1_989 Sector1_990
"

/-- The row 0, its elimination and its sum belong together. -/
theorem rowTest0 : RowTest RowFactors.factors (Upper01.params 0) (pathRow 0) (Upper01.row 0) 16
    (fun j => Upper01.record j 0) row0 f0 (rowPowers 0) where
  side := Upper01.side0
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The parameters of the test of the row 375; the multiple of the row needs digits of 69 bits. -/
noncomputable def params375 : PackParams := { Upper01.params 1 with w := 69 }

/-- The row 375, its elimination and its sum belong together. -/
theorem rowTest375 : RowTest RowFactors.factors params375 (pathRow 375) (Upper01.row 1) 16
    (fun j => Upper01.record j 1) row375 f375 (rowPowers 375) where
  side := by decide +kernel
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The parameters of the test of the row 376; the multiple of the row needs digits of 55 bits. -/
noncomputable def params376 : PackParams := { Upper01.params 2 with w := 55 }

/-- The row 376, its elimination and its sum belong together. -/
theorem rowTest376 : RowTest RowFactors.factors params376 (pathRow 376) (Upper01.row 2) 16
    (fun j => Upper01.record j 2) row376 f376 (rowPowers 376) where
  side := by decide +kernel
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The parameters of the test of the row 379; the multiple of the row needs digits of 54 bits. -/
noncomputable def params379 : PackParams := { Upper01.params 3 with w := 54 }

/-- The row 379, its elimination and its sum belong together. -/
theorem rowTest379 : RowTest RowFactors.factors params379 (pathRow 379) (Upper01.row 3) 16
    (fun j => Upper01.record j 3) row379 f379 (rowPowers 379) where
  side := by decide +kernel
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 438, its elimination and its sum belong together. -/
theorem rowTest438 : RowTest RowFactors.factors (Upper01.params 4) (pathRow 438) (Upper01.row 4) 16
    (fun j => Upper01.record j 4) row438 f438 (rowPowers 438) where
  side := Upper01.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows08

namespace QED.FourLoop.GroupV.SetThree.Path

/-- The row 0 has its stored value. -/
theorem hasRowValue_row0 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 0)
    (rowPowers 0) (RowValues.value 0) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper01.upper Upper01.first_eq.1 Upper01.first_eq.2
    Upper01.relations Rows08.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows08.haveValues) (by decide)
    (List.mem_of_getElem? (i := 0) rfl) Rows08.rowTest0

/-- The row 375 has its stored value. -/
theorem hasRowValue_row375 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 375)
    (rowPowers 375) (RowValues.value 375) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper01.upper Upper01.first_eq.1 Upper01.first_eq.2
    Upper01.relations Rows08.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows08.haveValues) (by decide)
    (List.mem_of_getElem? (i := 1) rfl) Rows08.rowTest375

/-- The row 376 has its stored value. -/
theorem hasRowValue_row376 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 376)
    (rowPowers 376) (RowValues.value 376) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper01.upper Upper01.first_eq.1 Upper01.first_eq.2
    Upper01.relations Rows08.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows08.haveValues) (by decide)
    (List.mem_of_getElem? (i := 2) rfl) Rows08.rowTest376

/-- The row 379 has its stored value. -/
theorem hasRowValue_row379 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 379)
    (rowPowers 379) (RowValues.value 379) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper01.upper Upper01.first_eq.1 Upper01.first_eq.2
    Upper01.relations Rows08.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows08.haveValues) (by decide)
    (List.mem_of_getElem? (i := 3) rfl) Rows08.rowTest379

/-- The row 438 has its stored value. -/
theorem hasRowValue_row438 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 438)
    (rowPowers 438) (RowValues.value 438) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper01.upper Upper01.first_eq.1 Upper01.first_eq.2
    Upper01.relations Rows08.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows08.haveValues) (by decide)
    (List.mem_of_getElem? (i := 4) rfl) Rows08.rowTest438

end QED.FourLoop.GroupV.SetThree.Path

end
