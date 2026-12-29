/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows05Test
public import QED.FourLoop.GroupV.SetThree.Path.Chain
public import QED.FourLoop.GroupV.SetThree.Path.UpperOrigins
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.Upper26
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# Rows of the path of set 3 that have their stored values

For the rows 390, 391, 392, 393 and 421 the stored values in `RowValues.lean` are the values of the
row: a multiple of the row is a combination of labels by relations of integration by parts, the
labels have their values from the sectors, and the sums are right. The theorems `hasRowValue_row…`
are the input of `pathTables`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetThree.Path.Rows05

path_rows_places "
Sector0_1715 Sector0_1717 Sector0_1719 Sector0_1780 Sector0_1784 Sector0_1786
Sector0_1788 Sector0_607 Sector0_695 Sector0_699 Sector0_702 Sector0_727
Sector0_733 Sector0_735 Sector0_749 Sector0_764 Sector0_766 Sector0_827
Sector0_889 Sector0_892 Sector0_893 Sector0_923 Sector0_947 Sector0_949
Sector0_951 Sector0_955 Sector0_985 Sector0_987 Sector1_1343 Sector1_1405
Sector1_1455 Sector1_1463 Sector1_1470 Sector1_1959 Sector1_1973 Sector1_1974
Sector1_351 Sector1_415 Sector1_431 Sector1_447 Sector1_861 Sector1_862
Sector1_863 Sector1_927 Sector1_935 Sector1_951 Sector1_989 Sector1_990
Sector2_1455 Sector2_1469 Sector3_1725 Sector3_1965 Sector3_1980 Sector3_703
Sector3_943 Sector3_957 Sector3_958
"

/-- The row 390, its elimination and its sum belong together. -/
theorem rowTest390 : RowTest RowFactors.factors (Upper26.params 0) (pathRow 390) (Upper26.row 0) 10
    (fun j => Upper26.record j 0) row390 f390 (rowPowers 390) where
  side := Upper26.side0
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 391, its elimination and its sum belong together. -/
theorem rowTest391 : RowTest RowFactors.factors (Upper26.params 1) (pathRow 391) (Upper26.row 1) 10
    (fun j => Upper26.record j 1) row391 f391 (rowPowers 391) where
  side := Upper26.side1
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 392, its elimination and its sum belong together. -/
theorem rowTest392 : RowTest RowFactors.factors (Upper26.params 2) (pathRow 392) (Upper26.row 2) 10
    (fun j => Upper26.record j 2) row392 f392 (rowPowers 392) where
  side := Upper26.side2
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 393, its elimination and its sum belong together. -/
theorem rowTest393 : RowTest RowFactors.factors (Upper26.params 3) (pathRow 393) (Upper26.row 3) 10
    (fun j => Upper26.record j 3) row393 f393 (rowPowers 393) where
  side := Upper26.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 421, its elimination and its sum belong together. -/
theorem rowTest421 : RowTest RowFactors.factors (Upper26.params 4) (pathRow 421) (Upper26.row 4) 10
    (fun j => Upper26.record j 4) row421 f421 (rowPowers 421) where
  side := Upper26.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows05

namespace QED.FourLoop.GroupV.SetThree.Path

/-- The row 390 has its stored value. -/
theorem hasRowValue_row390 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 390)
    (rowPowers 390) (RowValues.value 390) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper26.upper Upper26.first_eq.1 Upper26.first_eq.2
    Upper26.relations Rows05.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows05.haveValues) (by decide)
    (List.mem_of_getElem? (i := 0) rfl) Rows05.rowTest390

/-- The row 391 has its stored value. -/
theorem hasRowValue_row391 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 391)
    (rowPowers 391) (RowValues.value 391) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper26.upper Upper26.first_eq.1 Upper26.first_eq.2
    Upper26.relations Rows05.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows05.haveValues) (by decide)
    (List.mem_of_getElem? (i := 1) rfl) Rows05.rowTest391

/-- The row 392 has its stored value. -/
theorem hasRowValue_row392 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 392)
    (rowPowers 392) (RowValues.value 392) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper26.upper Upper26.first_eq.1 Upper26.first_eq.2
    Upper26.relations Rows05.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows05.haveValues) (by decide)
    (List.mem_of_getElem? (i := 2) rfl) Rows05.rowTest392

/-- The row 393 has its stored value. -/
theorem hasRowValue_row393 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 393)
    (rowPowers 393) (RowValues.value 393) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper26.upper Upper26.first_eq.1 Upper26.first_eq.2
    Upper26.relations Rows05.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows05.haveValues) (by decide)
    (List.mem_of_getElem? (i := 3) rfl) Rows05.rowTest393

/-- The row 421 has its stored value. -/
theorem hasRowValue_row421 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 421)
    (rowPowers 421) (RowValues.value 421) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper26.upper Upper26.first_eq.1 Upper26.first_eq.2
    Upper26.relations Rows05.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows05.haveValues) (by decide)
    (List.mem_of_getElem? (i := 4) rfl) Rows05.rowTest421

end QED.FourLoop.GroupV.SetThree.Path

end
