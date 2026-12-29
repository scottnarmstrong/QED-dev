/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Columns
public import QED.FourLoop.GroupV.SetThree.Path.ProductRows
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.Path.Limits04
public import QED.FourLoop.GroupV.SetThree.Path.Limits05

/-!
# Products of the rows of the path of set 3 with the change of columns: the rows 379 to 423

The kernel checks for each row that its products with the 438 new columns have the limits of the
table `Limits`, by the test of `RowProducts`. The numbers in a theorem are the bits of a digit, the
number of powers of `z` for which there is room, and the largest power of `d - 4` in the
denominators of the columns.
-/

-- one theorem after the other: together they would need more than 14 GB
set_option Elab.async false

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.Path.Products

open QED.Algebra.RatCert.Replay RowFactors Columns

theorem products379 :
    checkProducts factors groups 432 155 4 ProductRows.row379 Limits.row379 = true := by
  decide +kernel

theorem products380 :
    checkProducts factors groups 432 82 4 ProductRows.row380 Limits.row380 = true := by
  decide +kernel

theorem products381 :
    checkProducts factors groups 432 97 4 ProductRows.row381 Limits.row381 = true := by
  decide +kernel

theorem products382 :
    checkProducts factors groups 432 124 4 ProductRows.row382 Limits.row382 = true := by
  decide +kernel

theorem products383 :
    checkProducts factors groups 432 120 4 ProductRows.row383 Limits.row383 = true := by
  decide +kernel

theorem products384 :
    checkProducts factors groups 432 96 4 ProductRows.row384 Limits.row384 = true := by
  decide +kernel

theorem products385 :
    checkProducts factors groups 432 112 4 ProductRows.row385 Limits.row385 = true := by
  decide +kernel

theorem products386 :
    checkProducts factors groups 432 116 4 ProductRows.row386 Limits.row386 = true := by
  decide +kernel

theorem products387 :
    checkProducts factors groups 432 91 4 ProductRows.row387 Limits.row387 = true := by
  decide +kernel

theorem products388 :
    checkProducts factors groups 432 102 4 ProductRows.row388 Limits.row388 = true := by
  decide +kernel

theorem products389 :
    checkProducts factors groups 432 82 4 ProductRows.row389 Limits.row389 = true := by
  decide +kernel

theorem products390 :
    checkProducts factors groups 432 104 4 ProductRows.row390 Limits.row390 = true := by
  decide +kernel

theorem products391 :
    checkProducts factors groups 432 123 4 ProductRows.row391 Limits.row391 = true := by
  decide +kernel

theorem products392 :
    checkProducts factors groups 432 118 4 ProductRows.row392 Limits.row392 = true := by
  decide +kernel

theorem products393 :
    checkProducts factors groups 432 123 4 ProductRows.row393 Limits.row393 = true := by
  decide +kernel

theorem products394 :
    checkProducts factors groups 432 96 4 ProductRows.row394 Limits.row394 = true := by
  decide +kernel

theorem products395 :
    checkProducts factors groups 432 84 4 ProductRows.row395 Limits.row395 = true := by
  decide +kernel

theorem products396 :
    checkProducts factors groups 432 82 4 ProductRows.row396 Limits.row396 = true := by
  decide +kernel

theorem products397 :
    checkProducts factors groups 432 84 4 ProductRows.row397 Limits.row397 = true := by
  decide +kernel

theorem products398 :
    checkProducts factors groups 432 89 4 ProductRows.row398 Limits.row398 = true := by
  decide +kernel

theorem products399 :
    checkProducts factors groups 432 82 4 ProductRows.row399 Limits.row399 = true := by
  decide +kernel

theorem products400 :
    checkProducts factors groups 432 104 4 ProductRows.row400 Limits.row400 = true := by
  decide +kernel

theorem products401 :
    checkProducts factors groups 432 94 4 ProductRows.row401 Limits.row401 = true := by
  decide +kernel

theorem products402 :
    checkProducts factors groups 432 89 4 ProductRows.row402 Limits.row402 = true := by
  decide +kernel

theorem products403 :
    checkProducts factors groups 432 90 4 ProductRows.row403 Limits.row403 = true := by
  decide +kernel

theorem products404 :
    checkProducts factors groups 432 82 4 ProductRows.row404 Limits.row404 = true := by
  decide +kernel

theorem products405 :
    checkProducts factors groups 432 111 4 ProductRows.row405 Limits.row405 = true := by
  decide +kernel

theorem products406 :
    checkProducts factors groups 432 82 4 ProductRows.row406 Limits.row406 = true := by
  decide +kernel

theorem products407 :
    checkProducts factors groups 432 86 4 ProductRows.row407 Limits.row407 = true := by
  decide +kernel

theorem products408 :
    checkProducts factors groups 432 93 4 ProductRows.row408 Limits.row408 = true := by
  decide +kernel

theorem products409 :
    checkProducts factors groups 432 99 4 ProductRows.row409 Limits.row409 = true := by
  decide +kernel

theorem products410 :
    checkProducts factors groups 432 88 4 ProductRows.row410 Limits.row410 = true := by
  decide +kernel

theorem products411 :
    checkProducts factors groups 432 95 4 ProductRows.row411 Limits.row411 = true := by
  decide +kernel

theorem products412 :
    checkProducts factors groups 432 91 4 ProductRows.row412 Limits.row412 = true := by
  decide +kernel

theorem products413 :
    checkProducts factors groups 432 86 4 ProductRows.row413 Limits.row413 = true := by
  decide +kernel

theorem products414 :
    checkProducts factors groups 432 90 4 ProductRows.row414 Limits.row414 = true := by
  decide +kernel

theorem products415 :
    checkProducts factors groups 432 82 4 ProductRows.row415 Limits.row415 = true := by
  decide +kernel

theorem products416 :
    checkProducts factors groups 432 93 4 ProductRows.row416 Limits.row416 = true := by
  decide +kernel

theorem products417 :
    checkProducts factors groups 432 94 4 ProductRows.row417 Limits.row417 = true := by
  decide +kernel

theorem products418 :
    checkProducts factors groups 432 103 4 ProductRows.row418 Limits.row418 = true := by
  decide +kernel

theorem products419 :
    checkProducts factors groups 432 107 4 ProductRows.row419 Limits.row419 = true := by
  decide +kernel

theorem products420 :
    checkProducts factors groups 432 82 4 ProductRows.row420 Limits.row420 = true := by
  decide +kernel

theorem products421 :
    checkProducts factors groups 432 100 4 ProductRows.row421 Limits.row421 = true := by
  decide +kernel

theorem products422 :
    checkProducts factors groups 432 82 4 ProductRows.row422 Limits.row422 = true := by
  decide +kernel

theorem products423 :
    checkProducts factors groups 432 82 4 ProductRows.row423 Limits.row423 = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Products

end
