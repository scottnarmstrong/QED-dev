/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows03Test
public import QED.FourLoop.GroupV.SetThree.Path.Chain
public import QED.FourLoop.GroupV.SetThree.Path.UpperOrigins
public import QED.FourLoop.GroupV.SetThree.PathTables
public import QED.FourLoop.GroupV.SetThree.Path.RowValues
public import QED.FourLoop.GroupV.SetThree.Path.RowPowers
public import QED.FourLoop.GroupV.SetThree.Path.Upper07
public import QED.FourLoop.GroupV.SetThree.Path.Upper08
public import QED.FourLoop.GroupV.SetThree.Path.Upper12
public import QED.FourLoop.GroupV.SetThree.Path.Upper14
public import QED.FourLoop.GroupV.SetThree.Path.Upper15
public import QED.FourLoop.GroupV.SetThree.Path.Upper19
public import QED.FourLoop.GroupV.SetThree.Path.Upper28
public import QED.FourLoop.GroupV.SetThree.Path.Upper29
public meta import QED.FourLoop.GroupV.Path.RowText

/-!
# Rows of the path of set 3 that have their stored values

For 55 rows, from 7 to 619 the stored values in `RowValues.lean` are the values of the row: a
multiple of the row is a combination of labels by relations of integration by parts, the labels have
their values from the sectors, and the sums are right. The theorems `hasRowValue_row…` are the input
of `pathTables`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.GroupV.SetThree.Path.Rows03

path_rows_places "
Sector0_1009 Sector0_1011 Sector0_1013 Sector0_1017 Sector0_1018 Sector0_1404
Sector0_1405 Sector0_1467 Sector0_1529 Sector0_1530 Sector0_1777 Sector0_575
Sector0_637 Sector0_639 Sector0_667 Sector0_699 Sector0_703 Sector0_727
Sector0_731 Sector0_749 Sector0_753 Sector0_757 Sector0_761 Sector0_763
Sector0_765 Sector0_831 Sector0_863 Sector0_885 Sector0_887 Sector0_893
Sector0_923 Sector0_949 Sector0_951 Sector0_953 Sector0_954 Sector0_955
Sector0_985 Sector0_987 Sector0_989 Sector1_1005 Sector1_1013 Sector1_1020
Sector1_1343 Sector1_1374 Sector1_1375 Sector1_1391 Sector1_1405 Sector1_1406
Sector1_1494 Sector1_1495 Sector1_1502 Sector1_1839 Sector1_1853 Sector1_1854
Sector1_1901 Sector1_1916 Sector1_317 Sector1_380 Sector1_381 Sector1_383
Sector1_447 Sector1_478 Sector1_479 Sector1_509 Sector1_831 Sector1_861
Sector1_862 Sector1_863 Sector1_879 Sector1_893 Sector1_894 Sector1_927
Sector1_943 Sector1_951 Sector1_957 Sector1_958 Sector1_989 Sector2_1973
Sector2_2033
"

/-- The row 7, its elimination and its sum belong together. -/
theorem rowTest7 : RowTest RowFactors.factors (Upper07.params 0) (pathRow 7) (Upper07.row 0) 5
    (fun j => Upper07.record j 0) row7 f7 (rowPowers 7) where
  side := Upper07.side0
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 25, its elimination and its sum belong together. -/
theorem rowTest25 : RowTest RowFactors.factors (Upper12.params 0) (pathRow 25) (Upper12.row 0) 4
    (fun j => Upper12.record j 0) row25 f25 (rowPowers 25) where
  side := Upper12.side0
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 26, its elimination and its sum belong together. -/
theorem rowTest26 : RowTest RowFactors.factors (Upper12.params 1) (pathRow 26) (Upper12.row 1) 4
    (fun j => Upper12.record j 1) row26 f26 (rowPowers 26) where
  side := Upper12.side1
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 27, its elimination and its sum belong together. -/
theorem rowTest27 : RowTest RowFactors.factors (Upper12.params 2) (pathRow 27) (Upper12.row 2) 4
    (fun j => Upper12.record j 2) row27 f26 (rowPowers 27) where
  side := Upper12.side2
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 48, its elimination and its sum belong together. -/
theorem rowTest48 : RowTest RowFactors.factors (Upper15.params 0) (pathRow 48) (Upper15.row 0) 5
    (fun j => Upper15.record j 0) row48 f48 (rowPowers 48) where
  side := Upper15.side0
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 95, its elimination and its sum belong together. -/
theorem rowTest95 : RowTest RowFactors.factors (Upper19.params 1) (pathRow 95) (Upper19.row 1) 2
    (fun j => Upper19.record j 1) row95 f95 (rowPowers 95) where
  side := Upper19.side1
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 372, its elimination and its sum belong together. -/
theorem rowTest372 : RowTest RowFactors.factors (Upper15.params 1) (pathRow 372) (Upper15.row 1) 5
    (fun j => Upper15.record j 1) row372 f372 (rowPowers 372) where
  side := Upper15.side1
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 385, its elimination and its sum belong together. -/
theorem rowTest385 : RowTest RowFactors.factors (Upper14.params 2) (pathRow 385) (Upper14.row 2) 3
    (fun j => Upper14.record j 2) row385 f385 (rowPowers 385) where
  side := Upper14.side2
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 386, its elimination and its sum belong together. -/
theorem rowTest386 : RowTest RowFactors.factors (Upper12.params 3) (pathRow 386) (Upper12.row 3) 4
    (fun j => Upper12.record j 3) row386 f386 (rowPowers 386) where
  side := Upper12.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 405, its elimination and its sum belong together. -/
theorem rowTest405 : RowTest RowFactors.factors (Upper14.params 3) (pathRow 405) (Upper14.row 3) 3
    (fun j => Upper14.record j 3) row405 f405 (rowPowers 405) where
  side := Upper14.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 435, its elimination and its sum belong together. -/
theorem rowTest435 : RowTest RowFactors.factors (Upper08.params 29) (pathRow 435) (Upper08.row 29) 1
    (fun j => Upper08.record j 29) row435 f435 (rowPowers 435) where
  side := Upper08.side29
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 436, its elimination and its sum belong together. -/
theorem rowTest436 : RowTest RowFactors.factors (Upper08.params 30) (pathRow 436) (Upper08.row 30) 1
    (fun j => Upper08.record j 30) row436 f436 (rowPowers 436) where
  side := Upper08.side30
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 443, its elimination and its sum belong together. -/
theorem rowTest443 : RowTest RowFactors.factors (Upper07.params 1) (pathRow 443) (Upper07.row 1) 5
    (fun j => Upper07.record j 1) row443 f443 (rowPowers 443) where
  side := Upper07.side1
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 444, its elimination and its sum belong together. -/
theorem rowTest444 : RowTest RowFactors.factors (Upper07.params 2) (pathRow 444) (Upper07.row 2) 5
    (fun j => Upper07.record j 2) row444 f444 (rowPowers 444) where
  side := Upper07.side2
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 445, its elimination and its sum belong together. -/
theorem rowTest445 : RowTest RowFactors.factors (Upper07.params 3) (pathRow 445) (Upper07.row 3) 5
    (fun j => Upper07.record j 3) row445 f445 (rowPowers 445) where
  side := Upper07.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 450, its elimination and its sum belong together. -/
theorem rowTest450 : RowTest RowFactors.factors (Upper08.params 34) (pathRow 450) (Upper08.row 34) 1
    (fun j => Upper08.record j 34) row450 f450 (rowPowers 450) where
  side := Upper08.side34
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 462, its elimination and its sum belong together. -/
theorem rowTest462 : RowTest RowFactors.factors (Upper12.params 4) (pathRow 462) (Upper12.row 4) 4
    (fun j => Upper12.record j 4) row462 f462 (rowPowers 462) where
  side := Upper12.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 463, its elimination and its sum belong together. -/
theorem rowTest463 : RowTest RowFactors.factors (Upper12.params 5) (pathRow 463) (Upper12.row 5) 4
    (fun j => Upper12.record j 5) row463 f463 (rowPowers 463) where
  side := Upper12.side5
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 464, its elimination and its sum belong together. -/
theorem rowTest464 : RowTest RowFactors.factors (Upper12.params 6) (pathRow 464) (Upper12.row 6) 4
    (fun j => Upper12.record j 6) row464 f464 (rowPowers 464) where
  side := Upper12.side6
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 465, its elimination and its sum belong together. -/
theorem rowTest465 : RowTest RowFactors.factors (Upper12.params 7) (pathRow 465) (Upper12.row 7) 4
    (fun j => Upper12.record j 7) row465 f464 (rowPowers 465) where
  side := Upper12.side7
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 466, its elimination and its sum belong together. -/
theorem rowTest466 : RowTest RowFactors.factors (Upper12.params 8) (pathRow 466) (Upper12.row 8) 4
    (fun j => Upper12.record j 8) row466 f466 (rowPowers 466) where
  side := Upper12.side8
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 470, its elimination and its sum belong together. -/
theorem rowTest470 : RowTest RowFactors.factors (Upper07.params 4) (pathRow 470) (Upper07.row 4) 5
    (fun j => Upper07.record j 4) row470 f470 (rowPowers 470) where
  side := Upper07.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 471, its elimination and its sum belong together. -/
theorem rowTest471 : RowTest RowFactors.factors (Upper07.params 5) (pathRow 471) (Upper07.row 5) 5
    (fun j => Upper07.record j 5) row471 f471 (rowPowers 471) where
  side := Upper07.side5
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 472, its elimination and its sum belong together. -/
theorem rowTest472 : RowTest RowFactors.factors (Upper07.params 6) (pathRow 472) (Upper07.row 6) 5
    (fun j => Upper07.record j 6) row472 f472 (rowPowers 472) where
  side := Upper07.side6
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 473, its elimination and its sum belong together. -/
theorem rowTest473 : RowTest RowFactors.factors (Upper07.params 7) (pathRow 473) (Upper07.row 7) 5
    (fun j => Upper07.record j 7) row473 f473 (rowPowers 473) where
  side := Upper07.side7
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 485, its elimination and its sum belong together. -/
theorem rowTest485 : RowTest RowFactors.factors (Upper15.params 2) (pathRow 485) (Upper15.row 2) 5
    (fun j => Upper15.record j 2) row485 f485 (rowPowers 485) where
  side := Upper15.side2
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 486, its elimination and its sum belong together. -/
theorem rowTest486 : RowTest RowFactors.factors (Upper15.params 3) (pathRow 486) (Upper15.row 3) 5
    (fun j => Upper15.record j 3) row486 f486 (rowPowers 486) where
  side := Upper15.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 487, its elimination and its sum belong together. -/
theorem rowTest487 : RowTest RowFactors.factors (Upper15.params 4) (pathRow 487) (Upper15.row 4) 5
    (fun j => Upper15.record j 4) row487 f487 (rowPowers 487) where
  side := Upper15.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 488, its elimination and its sum belong together. -/
theorem rowTest488 : RowTest RowFactors.factors (Upper15.params 5) (pathRow 488) (Upper15.row 5) 5
    (fun j => Upper15.record j 5) row488 f488 (rowPowers 488) where
  side := Upper15.side5
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 489, its elimination and its sum belong together. -/
theorem rowTest489 : RowTest RowFactors.factors (Upper15.params 6) (pathRow 489) (Upper15.row 6) 5
    (fun j => Upper15.record j 6) row489 f489 (rowPowers 489) where
  side := Upper15.side6
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 490, its elimination and its sum belong together. -/
theorem rowTest490 : RowTest RowFactors.factors (Upper15.params 7) (pathRow 490) (Upper15.row 7) 5
    (fun j => Upper15.record j 7) row490 f490 (rowPowers 490) where
  side := Upper15.side7
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 522, its elimination and its sum belong together. -/
theorem rowTest522 : RowTest RowFactors.factors (Upper08.params 41) (pathRow 522) (Upper08.row 41) 1
    (fun j => Upper08.record j 41) row522 f450 (rowPowers 522) where
  side := Upper08.side41
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 524, its elimination and its sum belong together. -/
theorem rowTest524 : RowTest RowFactors.factors (Upper08.params 42) (pathRow 524) (Upper08.row 42) 1
    (fun j => Upper08.record j 42) row524 f450 (rowPowers 524) where
  side := Upper08.side42
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 531, its elimination and its sum belong together. -/
theorem rowTest531 : RowTest RowFactors.factors (Upper19.params 5) (pathRow 531) (Upper19.row 5) 2
    (fun j => Upper19.record j 5) row531 f531 (rowPowers 531) where
  side := Upper19.side5
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 532, its elimination and its sum belong together. -/
theorem rowTest532 : RowTest RowFactors.factors (Upper19.params 6) (pathRow 532) (Upper19.row 6) 2
    (fun j => Upper19.record j 6) row532 f532 (rowPowers 532) where
  side := Upper19.side6
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 533, its elimination and its sum belong together. -/
theorem rowTest533 : RowTest RowFactors.factors (Upper19.params 7) (pathRow 533) (Upper19.row 7) 2
    (fun j => Upper19.record j 7) row533 f533 (rowPowers 533) where
  side := Upper19.side7
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 549, its elimination and its sum belong together. -/
theorem rowTest549 : RowTest RowFactors.factors (Upper28.params 8) (pathRow 549) (Upper28.row 8) 2
    (fun j => Upper28.record j 8) row549 f549 (rowPowers 549) where
  side := Upper28.side8
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 550, its elimination and its sum belong together. -/
theorem rowTest550 : RowTest RowFactors.factors (Upper28.params 9) (pathRow 550) (Upper28.row 9) 2
    (fun j => Upper28.record j 9) row550 f549 (rowPowers 550) where
  side := Upper28.side9
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 554, its elimination and its sum belong together. -/
theorem rowTest554 : RowTest RowFactors.factors (Upper28.params 13) (pathRow 554) (Upper28.row 13) 2
    (fun j => Upper28.record j 13) row554 f549 (rowPowers 554) where
  side := Upper28.side13
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 573, its elimination and its sum belong together. -/
theorem rowTest573 : RowTest RowFactors.factors (Upper29.params 3) (pathRow 573) (Upper29.row 3) 1
    (fun j => Upper29.record j 3) row573 f549 (rowPowers 573) where
  side := Upper29.side3
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 574, its elimination and its sum belong together. -/
theorem rowTest574 : RowTest RowFactors.factors (Upper29.params 4) (pathRow 574) (Upper29.row 4) 1
    (fun j => Upper29.record j 4) row574 f549 (rowPowers 574) where
  side := Upper29.side4
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 575, its elimination and its sum belong together. -/
theorem rowTest575 : RowTest RowFactors.factors (Upper29.params 5) (pathRow 575) (Upper29.row 5) 1
    (fun j => Upper29.record j 5) row575 f549 (rowPowers 575) where
  side := Upper29.side5
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 577, its elimination and its sum belong together. -/
theorem rowTest577 : RowTest RowFactors.factors (Upper29.params 7) (pathRow 577) (Upper29.row 7) 1
    (fun j => Upper29.record j 7) row577 f549 (rowPowers 577) where
  side := Upper29.side7
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 582, its elimination and its sum belong together. -/
theorem rowTest582 : RowTest RowFactors.factors (Upper29.params 12) (pathRow 582) (Upper29.row 12) 1
    (fun j => Upper29.record j 12) row582 f549 (rowPowers 582) where
  side := Upper29.side12
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 590, its elimination and its sum belong together. -/
theorem rowTest590 : RowTest RowFactors.factors (Upper29.params 19) (pathRow 590) (Upper29.row 19) 1
    (fun j => Upper29.record j 19) row590 f549 (rowPowers 590) where
  side := Upper29.side19
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 591, its elimination and its sum belong together. -/
theorem rowTest591 : RowTest RowFactors.factors (Upper29.params 20) (pathRow 591) (Upper29.row 20) 1
    (fun j => Upper29.record j 20) row591 f549 (rowPowers 591) where
  side := Upper29.side20
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 595, its elimination and its sum belong together. -/
theorem rowTest595 : RowTest RowFactors.factors (Upper29.params 23) (pathRow 595) (Upper29.row 23) 1
    (fun j => Upper29.record j 23) row595 f549 (rowPowers 595) where
  side := Upper29.side23
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 610, its elimination and its sum belong together. -/
theorem rowTest610 : RowTest RowFactors.factors (Upper29.params 33) (pathRow 610) (Upper29.row 33) 1
    (fun j => Upper29.record j 33) row610 f549 (rowPowers 610) where
  side := Upper29.side33
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 611, its elimination and its sum belong together. -/
theorem rowTest611 : RowTest RowFactors.factors (Upper29.params 34) (pathRow 611) (Upper29.row 34) 1
    (fun j => Upper29.record j 34) row611 f549 (rowPowers 611) where
  side := Upper29.side34
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 614, its elimination and its sum belong together. -/
theorem rowTest614 : RowTest RowFactors.factors (Upper29.params 37) (pathRow 614) (Upper29.row 37) 1
    (fun j => Upper29.record j 37) row614 f549 (rowPowers 614) where
  side := Upper29.side37
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 615, its elimination and its sum belong together. -/
theorem rowTest615 : RowTest RowFactors.factors (Upper29.params 38) (pathRow 615) (Upper29.row 38) 1
    (fun j => Upper29.record j 38) row615 f549 (rowPowers 615) where
  side := Upper29.side38
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 616, its elimination and its sum belong together. -/
theorem rowTest616 : RowTest RowFactors.factors (Upper29.params 39) (pathRow 616) (Upper29.row 39) 1
    (fun j => Upper29.record j 39) row616 f549 (rowPowers 616) where
  side := Upper29.side39
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 617, its elimination and its sum belong together. -/
theorem rowTest617 : RowTest RowFactors.factors (Upper29.params 40) (pathRow 617) (Upper29.row 40) 1
    (fun j => Upper29.record j 40) row617 f549 (rowPowers 617) where
  side := Upper29.side40
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 618, its elimination and its sum belong together. -/
theorem rowTest618 : RowTest RowFactors.factors (Upper29.params 41) (pathRow 618) (Upper29.row 41) 1
    (fun j => Upper29.record j 41) row618 f549 (rowPowers 618) where
  side := Upper29.side41
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

/-- The row 619, its elimination and its sum belong together. -/
theorem rowTest619 : RowTest RowFactors.factors (Upper29.params 42) (pathRow 619) (Upper29.row 42) 1
    (fun j => Upper29.record j 42) row619 f549 (rowPowers 619) where
  side := Upper29.side42
  records := rfl
  factor := by decide +kernel
  integer_eq := by decide +kernel
  integer_ne_zero := by decide +kernel
  powers_eq := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows03

namespace QED.FourLoop.GroupV.SetThree.Path

/-- The row 7 has its stored value. -/
theorem hasRowValue_row7 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 7)
    (rowPowers 7) (RowValues.value 7) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper07.upper Upper07.first_eq.1 Upper07.first_eq.2
    Upper07.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 0) rfl) Rows03.rowTest7

/-- The row 25 has its stored value. -/
theorem hasRowValue_row25 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 25)
    (rowPowers 25) (RowValues.value 25) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 1) rfl) Rows03.rowTest25

/-- The row 26 has its stored value. -/
theorem hasRowValue_row26 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 26)
    (rowPowers 26) (RowValues.value 26) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 2) rfl) Rows03.rowTest26

/-- The row 27 has its stored value. -/
theorem hasRowValue_row27 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 27)
    (rowPowers 27) (RowValues.value 27) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 3) rfl) Rows03.rowTest27

/-- The row 48 has its stored value. -/
theorem hasRowValue_row48 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 48)
    (rowPowers 48) (RowValues.value 48) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper15.upper Upper15.first_eq.1 Upper15.first_eq.2
    Upper15.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 4) rfl) Rows03.rowTest48

/-- The row 95 has its stored value. -/
theorem hasRowValue_row95 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 95)
    (rowPowers 95) (RowValues.value 95) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper19.upper Upper19.first_eq.1 Upper19.first_eq.2
    Upper19.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 5) rfl) Rows03.rowTest95

/-- The row 372 has its stored value. -/
theorem hasRowValue_row372 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 372)
    (rowPowers 372) (RowValues.value 372) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper15.upper Upper15.first_eq.1 Upper15.first_eq.2
    Upper15.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 6) rfl) Rows03.rowTest372

/-- The row 385 has its stored value. -/
theorem hasRowValue_row385 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 385)
    (rowPowers 385) (RowValues.value 385) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper14.upper Upper14.first_eq.1 Upper14.first_eq.2
    Upper14.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 7) rfl) Rows03.rowTest385

/-- The row 386 has its stored value. -/
theorem hasRowValue_row386 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 386)
    (rowPowers 386) (RowValues.value 386) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 8) rfl) Rows03.rowTest386

/-- The row 405 has its stored value. -/
theorem hasRowValue_row405 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 405)
    (rowPowers 405) (RowValues.value 405) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper14.upper Upper14.first_eq.1 Upper14.first_eq.2
    Upper14.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 9) rfl) Rows03.rowTest405

/-- The row 435 has its stored value. -/
theorem hasRowValue_row435 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 435)
    (rowPowers 435) (RowValues.value 435) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper08.upper Upper08.first_eq.1 Upper08.first_eq.2
    Upper08.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 10) rfl) Rows03.rowTest435

/-- The row 436 has its stored value. -/
theorem hasRowValue_row436 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 436)
    (rowPowers 436) (RowValues.value 436) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper08.upper Upper08.first_eq.1 Upper08.first_eq.2
    Upper08.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 11) rfl) Rows03.rowTest436

/-- The row 443 has its stored value. -/
theorem hasRowValue_row443 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 443)
    (rowPowers 443) (RowValues.value 443) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper07.upper Upper07.first_eq.1 Upper07.first_eq.2
    Upper07.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 12) rfl) Rows03.rowTest443

/-- The row 444 has its stored value. -/
theorem hasRowValue_row444 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 444)
    (rowPowers 444) (RowValues.value 444) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper07.upper Upper07.first_eq.1 Upper07.first_eq.2
    Upper07.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 13) rfl) Rows03.rowTest444

/-- The row 445 has its stored value. -/
theorem hasRowValue_row445 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 445)
    (rowPowers 445) (RowValues.value 445) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper07.upper Upper07.first_eq.1 Upper07.first_eq.2
    Upper07.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 14) rfl) Rows03.rowTest445

/-- The row 450 has its stored value. -/
theorem hasRowValue_row450 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 450)
    (rowPowers 450) (RowValues.value 450) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper08.upper Upper08.first_eq.1 Upper08.first_eq.2
    Upper08.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 15) rfl) Rows03.rowTest450

/-- The row 462 has its stored value. -/
theorem hasRowValue_row462 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 462)
    (rowPowers 462) (RowValues.value 462) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 16) rfl) Rows03.rowTest462

/-- The row 463 has its stored value. -/
theorem hasRowValue_row463 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 463)
    (rowPowers 463) (RowValues.value 463) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 17) rfl) Rows03.rowTest463

/-- The row 464 has its stored value. -/
theorem hasRowValue_row464 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 464)
    (rowPowers 464) (RowValues.value 464) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 18) rfl) Rows03.rowTest464

/-- The row 465 has its stored value. -/
theorem hasRowValue_row465 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 465)
    (rowPowers 465) (RowValues.value 465) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 19) rfl) Rows03.rowTest465

/-- The row 466 has its stored value. -/
theorem hasRowValue_row466 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 466)
    (rowPowers 466) (RowValues.value 466) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper12.upper Upper12.first_eq.1 Upper12.first_eq.2
    Upper12.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 20) rfl) Rows03.rowTest466

/-- The row 470 has its stored value. -/
theorem hasRowValue_row470 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 470)
    (rowPowers 470) (RowValues.value 470) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper07.upper Upper07.first_eq.1 Upper07.first_eq.2
    Upper07.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 21) rfl) Rows03.rowTest470

/-- The row 471 has its stored value. -/
theorem hasRowValue_row471 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 471)
    (rowPowers 471) (RowValues.value 471) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper07.upper Upper07.first_eq.1 Upper07.first_eq.2
    Upper07.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 22) rfl) Rows03.rowTest471

/-- The row 472 has its stored value. -/
theorem hasRowValue_row472 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 472)
    (rowPowers 472) (RowValues.value 472) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper07.upper Upper07.first_eq.1 Upper07.first_eq.2
    Upper07.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 23) rfl) Rows03.rowTest472

/-- The row 473 has its stored value. -/
theorem hasRowValue_row473 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 473)
    (rowPowers 473) (RowValues.value 473) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper07.upper Upper07.first_eq.1 Upper07.first_eq.2
    Upper07.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 24) rfl) Rows03.rowTest473

/-- The row 485 has its stored value. -/
theorem hasRowValue_row485 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 485)
    (rowPowers 485) (RowValues.value 485) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper15.upper Upper15.first_eq.1 Upper15.first_eq.2
    Upper15.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 25) rfl) Rows03.rowTest485

/-- The row 486 has its stored value. -/
theorem hasRowValue_row486 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 486)
    (rowPowers 486) (RowValues.value 486) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper15.upper Upper15.first_eq.1 Upper15.first_eq.2
    Upper15.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 26) rfl) Rows03.rowTest486

/-- The row 487 has its stored value. -/
theorem hasRowValue_row487 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 487)
    (rowPowers 487) (RowValues.value 487) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper15.upper Upper15.first_eq.1 Upper15.first_eq.2
    Upper15.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 27) rfl) Rows03.rowTest487

/-- The row 488 has its stored value. -/
theorem hasRowValue_row488 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 488)
    (rowPowers 488) (RowValues.value 488) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper15.upper Upper15.first_eq.1 Upper15.first_eq.2
    Upper15.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 28) rfl) Rows03.rowTest488

/-- The row 489 has its stored value. -/
theorem hasRowValue_row489 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 489)
    (rowPowers 489) (RowValues.value 489) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper15.upper Upper15.first_eq.1 Upper15.first_eq.2
    Upper15.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 29) rfl) Rows03.rowTest489

/-- The row 490 has its stored value. -/
theorem hasRowValue_row490 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 490)
    (rowPowers 490) (RowValues.value 490) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper15.upper Upper15.first_eq.1 Upper15.first_eq.2
    Upper15.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 30) rfl) Rows03.rowTest490

/-- The row 522 has its stored value. -/
theorem hasRowValue_row522 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 522)
    (rowPowers 522) (RowValues.value 522) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper08.upper Upper08.first_eq.1 Upper08.first_eq.2
    Upper08.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 31) rfl) Rows03.rowTest522

/-- The row 524 has its stored value. -/
theorem hasRowValue_row524 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 524)
    (rowPowers 524) (RowValues.value 524) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper08.upper Upper08.first_eq.1 Upper08.first_eq.2
    Upper08.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 32) rfl) Rows03.rowTest524

/-- The row 531 has its stored value. -/
theorem hasRowValue_row531 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 531)
    (rowPowers 531) (RowValues.value 531) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper19.upper Upper19.first_eq.1 Upper19.first_eq.2
    Upper19.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 33) rfl) Rows03.rowTest531

/-- The row 532 has its stored value. -/
theorem hasRowValue_row532 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 532)
    (rowPowers 532) (RowValues.value 532) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper19.upper Upper19.first_eq.1 Upper19.first_eq.2
    Upper19.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 34) rfl) Rows03.rowTest532

/-- The row 533 has its stored value. -/
theorem hasRowValue_row533 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 533)
    (rowPowers 533) (RowValues.value 533) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper19.upper Upper19.first_eq.1 Upper19.first_eq.2
    Upper19.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 35) rfl) Rows03.rowTest533

/-- The row 549 has its stored value. -/
theorem hasRowValue_row549 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 549)
    (rowPowers 549) (RowValues.value 549) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper28.upper Upper28.first_eq.1 Upper28.first_eq.2
    Upper28.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 36) rfl) Rows03.rowTest549

/-- The row 550 has its stored value. -/
theorem hasRowValue_row550 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 550)
    (rowPowers 550) (RowValues.value 550) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper28.upper Upper28.first_eq.1 Upper28.first_eq.2
    Upper28.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 37) rfl) Rows03.rowTest550

/-- The row 554 has its stored value. -/
theorem hasRowValue_row554 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 554)
    (rowPowers 554) (RowValues.value 554) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper28.upper Upper28.first_eq.1 Upper28.first_eq.2
    Upper28.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 38) rfl) Rows03.rowTest554

/-- The row 573 has its stored value. -/
theorem hasRowValue_row573 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 573)
    (rowPowers 573) (RowValues.value 573) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 39) rfl) Rows03.rowTest573

/-- The row 574 has its stored value. -/
theorem hasRowValue_row574 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 574)
    (rowPowers 574) (RowValues.value 574) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 40) rfl) Rows03.rowTest574

/-- The row 575 has its stored value. -/
theorem hasRowValue_row575 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 575)
    (rowPowers 575) (RowValues.value 575) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 41) rfl) Rows03.rowTest575

/-- The row 577 has its stored value. -/
theorem hasRowValue_row577 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 577)
    (rowPowers 577) (RowValues.value 577) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 42) rfl) Rows03.rowTest577

/-- The row 582 has its stored value. -/
theorem hasRowValue_row582 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 582)
    (rowPowers 582) (RowValues.value 582) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 43) rfl) Rows03.rowTest582

/-- The row 590 has its stored value. -/
theorem hasRowValue_row590 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 590)
    (rowPowers 590) (RowValues.value 590) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 44) rfl) Rows03.rowTest590

/-- The row 591 has its stored value. -/
theorem hasRowValue_row591 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 591)
    (rowPowers 591) (RowValues.value 591) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 45) rfl) Rows03.rowTest591

/-- The row 595 has its stored value. -/
theorem hasRowValue_row595 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 595)
    (rowPowers 595) (RowValues.value 595) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 46) rfl) Rows03.rowTest595

/-- The row 610 has its stored value. -/
theorem hasRowValue_row610 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 610)
    (rowPowers 610) (RowValues.value 610) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 47) rfl) Rows03.rowTest610

/-- The row 611 has its stored value. -/
theorem hasRowValue_row611 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 611)
    (rowPowers 611) (RowValues.value 611) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 48) rfl) Rows03.rowTest611

/-- The row 614 has its stored value. -/
theorem hasRowValue_row614 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 614)
    (rowPowers 614) (RowValues.value 614) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 49) rfl) Rows03.rowTest614

/-- The row 615 has its stored value. -/
theorem hasRowValue_row615 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 615)
    (rowPowers 615) (RowValues.value 615) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 50) rfl) Rows03.rowTest615

/-- The row 616 has its stored value. -/
theorem hasRowValue_row616 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 616)
    (rowPowers 616) (RowValues.value 616) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 51) rfl) Rows03.rowTest616

/-- The row 617 has its stored value. -/
theorem hasRowValue_row617 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 617)
    (rowPowers 617) (RowValues.value 617) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 52) rfl) Rows03.rowTest617

/-- The row 618 has its stored value. -/
theorem hasRowValue_row618 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 618)
    (rowPowers 618) (RowValues.value 618) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 53) rfl) Rows03.rowTest618

/-- The row 619 has its stored value. -/
theorem hasRowValue_row619 : HasRowValue toFour Common.factors RowFactors.factors (pathRow 619)
    (rowPowers 619) (RowValues.value 619) :=
  hasRowValue_pathRow Common.factors_ok RowFactors.factors_ok Common.trueSources
    UpperCommon.trueSources Upper29.upper Upper29.first_eq.1 Upper29.first_eq.2
    Upper29.relations Rows03.inserted _ _
    (entries_of_one _) (List.forall_mem_singleton.2 Rows03.haveValues) (by decide)
    (List.mem_of_getElem? (i := 54) rfl) Rows03.rowTest619

end QED.FourLoop.GroupV.SetThree.Path

end
