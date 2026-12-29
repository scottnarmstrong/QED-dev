/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows04Test
public import QED.FourLoop.GroupV.SetThree.Path.Chain
public import QED.FourLoop.GroupV.SetThree.Path.UpperOrigins
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.Upper18
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# Rows of the path of set 3 that have their stored values

For the rows 63, 501, 502, 503, 504 and 505 the stored values in `RowValues.lean` are the values of
the row: a multiple of the row is a combination of labels by relations of integration by parts, the
labels have their values from the sectors, and the sums are right. The theorems `hasRowValue_row…`
are the input of `pathTables`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetThree.Path.Rows04

path_rows_places "
Sector0_1715 Sector0_1721 Sector0_1723 Sector0_1777 Sector0_1784 Sector0_1785
Sector0_699 Sector0_727 Sector0_731 Sector0_733 Sector0_761 Sector0_885
Sector0_989 Sector1_1405 Sector1_1853 Sector1_1965 Sector1_1973 Sector1_1980
Sector1_957
"

/-- The row 63, its elimination and its sum belong together. -/
theorem rowTest63 : RowTest RowFactors.factors (Upper18.params 0) (pathRow 63) (Upper18.row 0) 4
    (fun j => Upper18.record j 0) row63 f63 (rowPowers 63) where
  side := Upper18.side0
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 501, its elimination and its sum belong together. -/
theorem rowTest501 : RowTest RowFactors.factors (Upper18.params 1) (pathRow 501) (Upper18.row 1) 4
    (fun j => Upper18.record j 1) row501 f501 (rowPowers 501) where
  side := Upper18.side1
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 502, its elimination and its sum belong together. -/
theorem rowTest502 : RowTest RowFactors.factors (Upper18.params 2) (pathRow 502) (Upper18.row 2) 4
    (fun j => Upper18.record j 2) row502 f502 (rowPowers 502) where
  side := Upper18.side2
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 503, its elimination and its sum belong together. -/
theorem rowTest503 : RowTest RowFactors.factors (Upper18.params 3) (pathRow 503) (Upper18.row 3) 4
    (fun j => Upper18.record j 3) row503 f503 (rowPowers 503) where
  side := Upper18.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 504, its elimination and its sum belong together. -/
theorem rowTest504 : RowTest RowFactors.factors (Upper18.params 4) (pathRow 504) (Upper18.row 4) 4
    (fun j => Upper18.record j 4) row504 f504 (rowPowers 504) where
  side := Upper18.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 505, its elimination and its sum belong together. -/
theorem rowTest505 : RowTest RowFactors.factors (Upper18.params 5) (pathRow 505) (Upper18.row 5) 4
    (fun j => Upper18.record j 5) row505 f505 (rowPowers 505) where
  side := Upper18.side5
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows04

namespace QED.FourLoop.GroupV.SetThree.Path

/-- The row 63 has its stored value. -/
theorem hasRowValue_row63 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 63)
    (rowPowers 63) (RowValues.value 63) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper18.upper Upper18.first_eq.1 Upper18.first_eq.2
    Upper18.relations Rows04.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows04.haveValues) (by decide)
    (List.mem_of_getElem? (i := 0) rfl) Rows04.rowTest63

/-- The row 501 has its stored value. -/
theorem hasRowValue_row501 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 501)
    (rowPowers 501) (RowValues.value 501) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper18.upper Upper18.first_eq.1 Upper18.first_eq.2
    Upper18.relations Rows04.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows04.haveValues) (by decide)
    (List.mem_of_getElem? (i := 1) rfl) Rows04.rowTest501

/-- The row 502 has its stored value. -/
theorem hasRowValue_row502 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 502)
    (rowPowers 502) (RowValues.value 502) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper18.upper Upper18.first_eq.1 Upper18.first_eq.2
    Upper18.relations Rows04.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows04.haveValues) (by decide)
    (List.mem_of_getElem? (i := 2) rfl) Rows04.rowTest502

/-- The row 503 has its stored value. -/
theorem hasRowValue_row503 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 503)
    (rowPowers 503) (RowValues.value 503) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper18.upper Upper18.first_eq.1 Upper18.first_eq.2
    Upper18.relations Rows04.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows04.haveValues) (by decide)
    (List.mem_of_getElem? (i := 3) rfl) Rows04.rowTest503

/-- The row 504 has its stored value. -/
theorem hasRowValue_row504 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 504)
    (rowPowers 504) (RowValues.value 504) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper18.upper Upper18.first_eq.1 Upper18.first_eq.2
    Upper18.relations Rows04.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows04.haveValues) (by decide)
    (List.mem_of_getElem? (i := 4) rfl) Rows04.rowTest504

/-- The row 505 has its stored value. -/
theorem hasRowValue_row505 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 505)
    (rowPowers 505) (RowValues.value 505) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper18.upper Upper18.first_eq.1 Upper18.first_eq.2
    Upper18.relations Rows04.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows04.haveValues) (by decide)
    (List.mem_of_getElem? (i := 5) rfl) Rows04.rowTest505

end QED.FourLoop.GroupV.SetThree.Path

end
