/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows06Test
public import QED.FourLoop.GroupV.SetThree.Path.Chain
public import QED.FourLoop.GroupV.SetThree.Path.UpperOrigins
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.Upper16
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# Rows of the path of set 3 that have their stored values

For 12 rows, from 55 to 496 the stored values in `RowValues.lean` are the values of the row: a
multiple of the row is a combination of labels by relations of integration by parts, the labels have
their values from the sectors, and the sums are right. The theorems `hasRowValue_row…` are the input
of `pathTables`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetThree.Path.Rows06

path_rows_places "
Sector0_1013 Sector0_671 Sector0_687 Sector0_695 Sector0_701 Sector0_703
Sector0_733 Sector0_749 Sector0_757 Sector0_758 Sector0_765 Sector0_885
Sector0_949 Sector0_951 Sector1_1455 Sector1_1502 Sector1_1839 Sector1_1959
Sector1_1965 Sector1_2006 Sector1_478 Sector1_862 Sector1_926 Sector1_943
Sector1_990
"

/-- The row 55, its elimination and its sum belong together. -/
theorem rowTest55 : RowTest RowFactors.factors (Upper16.params 0) (pathRow 55) (Upper16.row 0) 6
    (fun j => Upper16.record j 0) row55 f55 (rowPowers 55) where
  side := Upper16.side0
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 56, its elimination and its sum belong together. -/
theorem rowTest56 : RowTest RowFactors.factors (Upper16.params 1) (pathRow 56) (Upper16.row 1) 6
    (fun j => Upper16.record j 1) row56 f56 (rowPowers 56) where
  side := Upper16.side1
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 57, its elimination and its sum belong together. -/
theorem rowTest57 : RowTest RowFactors.factors (Upper16.params 2) (pathRow 57) (Upper16.row 2) 6
    (fun j => Upper16.record j 2) row57 f57 (rowPowers 57) where
  side := Upper16.side2
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 58, its elimination and its sum belong together. -/
theorem rowTest58 : RowTest RowFactors.factors (Upper16.params 3) (pathRow 58) (Upper16.row 3) 6
    (fun j => Upper16.record j 3) row58 f56 (rowPowers 58) where
  side := Upper16.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 382, its elimination and its sum belong together. -/
theorem rowTest382 : RowTest RowFactors.factors (Upper16.params 4) (pathRow 382) (Upper16.row 4) 6
    (fun j => Upper16.record j 4) row382 f382 (rowPowers 382) where
  side := Upper16.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 383, its elimination and its sum belong together. -/
theorem rowTest383 : RowTest RowFactors.factors (Upper16.params 5) (pathRow 383) (Upper16.row 5) 6
    (fun j => Upper16.record j 5) row383 f383 (rowPowers 383) where
  side := Upper16.side5
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 491, its elimination and its sum belong together. -/
theorem rowTest491 : RowTest RowFactors.factors (Upper16.params 6) (pathRow 491) (Upper16.row 6) 6
    (fun j => Upper16.record j 6) row491 f491 (rowPowers 491) where
  side := Upper16.side6
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 492, its elimination and its sum belong together. -/
theorem rowTest492 : RowTest RowFactors.factors (Upper16.params 7) (pathRow 492) (Upper16.row 7) 6
    (fun j => Upper16.record j 7) row492 f492 (rowPowers 492) where
  side := Upper16.side7
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 493, its elimination and its sum belong together. -/
theorem rowTest493 : RowTest RowFactors.factors (Upper16.params 8) (pathRow 493) (Upper16.row 8) 6
    (fun j => Upper16.record j 8) row493 f493 (rowPowers 493) where
  side := Upper16.side8
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 494, its elimination and its sum belong together. -/
theorem rowTest494 : RowTest RowFactors.factors (Upper16.params 9) (pathRow 494) (Upper16.row 9) 6
    (fun j => Upper16.record j 9) row494 f494 (rowPowers 494) where
  side := Upper16.side9
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 495, its elimination and its sum belong together. -/
theorem rowTest495 : RowTest RowFactors.factors (Upper16.params 10) (pathRow 495) (Upper16.row 10) 6
    (fun j => Upper16.record j 10) row495 f495 (rowPowers 495) where
  side := Upper16.side10
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 496, its elimination and its sum belong together. -/
theorem rowTest496 : RowTest RowFactors.factors (Upper16.params 11) (pathRow 496) (Upper16.row 11) 6
    (fun j => Upper16.record j 11) row496 f496 (rowPowers 496) where
  side := Upper16.side11
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows06

namespace QED.FourLoop.GroupV.SetThree.Path

/-- The row 55 has its stored value. -/
theorem hasRowValue_row55 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 55)
    (rowPowers 55) (RowValues.value 55) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 0) rfl) Rows06.rowTest55

/-- The row 56 has its stored value. -/
theorem hasRowValue_row56 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 56)
    (rowPowers 56) (RowValues.value 56) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 1) rfl) Rows06.rowTest56

/-- The row 57 has its stored value. -/
theorem hasRowValue_row57 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 57)
    (rowPowers 57) (RowValues.value 57) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 2) rfl) Rows06.rowTest57

/-- The row 58 has its stored value. -/
theorem hasRowValue_row58 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 58)
    (rowPowers 58) (RowValues.value 58) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 3) rfl) Rows06.rowTest58

/-- The row 382 has its stored value. -/
theorem hasRowValue_row382 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 382)
    (rowPowers 382) (RowValues.value 382) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 4) rfl) Rows06.rowTest382

/-- The row 383 has its stored value. -/
theorem hasRowValue_row383 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 383)
    (rowPowers 383) (RowValues.value 383) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 5) rfl) Rows06.rowTest383

/-- The row 491 has its stored value. -/
theorem hasRowValue_row491 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 491)
    (rowPowers 491) (RowValues.value 491) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 6) rfl) Rows06.rowTest491

/-- The row 492 has its stored value. -/
theorem hasRowValue_row492 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 492)
    (rowPowers 492) (RowValues.value 492) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 7) rfl) Rows06.rowTest492

/-- The row 493 has its stored value. -/
theorem hasRowValue_row493 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 493)
    (rowPowers 493) (RowValues.value 493) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 8) rfl) Rows06.rowTest493

/-- The row 494 has its stored value. -/
theorem hasRowValue_row494 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 494)
    (rowPowers 494) (RowValues.value 494) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 9) rfl) Rows06.rowTest494

/-- The row 495 has its stored value. -/
theorem hasRowValue_row495 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 495)
    (rowPowers 495) (RowValues.value 495) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 10) rfl) Rows06.rowTest495

/-- The row 496 has its stored value. -/
theorem hasRowValue_row496 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 496)
    (rowPowers 496) (RowValues.value 496) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper16.upper Upper16.first_eq.1 Upper16.first_eq.2
    Upper16.relations Rows06.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows06.haveValues) (by decide)
    (List.mem_of_getElem? (i := 11) rfl) Rows06.rowTest496

end QED.FourLoop.GroupV.SetThree.Path

end
