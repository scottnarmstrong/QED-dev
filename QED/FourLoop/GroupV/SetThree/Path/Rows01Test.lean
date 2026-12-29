/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows01Data
public import QED.FourLoop.GroupV.SetThree.Path.Rows01Part0
public import QED.FourLoop.GroupV.SetThree.Path.Rows01Part1
public import QED.FourLoop.GroupV.SetThree.Path.Rows01Part2
public import QED.FourLoop.GroupV.SetThree.Path.Rows01Part3

/-!
# Inserted values in rows of the path of set 3: the tests

All tests for 116 rows, from 6 to 685 together. The names of the tests are explained in
`InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows01

/-- **The sums of the rows are right.** -/
theorem inserted : InsertionTest Common.factors RowFactors.factors params 88 (numberAt laneTable)
    label 3438 storedLabels rows incoming where
  params := params_ok
  stored := lazyAnd_of sorted storedForm
  labels := ⟨table_eq, by decide +kernel, rfl, incoming_eq⟩
  shape := shape
  entries := entries_eq
  groups := chosen.groups storedForm (by
    refine forall_lt_step (f := fun g => _) ?_ group87
    refine forall_lt_step (f := fun g => _) ?_ group86
    refine forall_lt_step (f := fun g => _) ?_ group85
    refine forall_lt_step (f := fun g => _) ?_ group84
    refine forall_lt_step (f := fun g => _) ?_ group83
    refine forall_lt_step (f := fun g => _) ?_ group82
    refine forall_lt_step (f := fun g => _) ?_ group81
    refine forall_lt_step (f := fun g => _) ?_ group80
    refine forall_lt_step (f := fun g => _) ?_ group79
    refine forall_lt_step (f := fun g => _) ?_ group78
    refine forall_lt_step (f := fun g => _) ?_ group77
    refine forall_lt_step (f := fun g => _) ?_ group76
    refine forall_lt_step (f := fun g => _) ?_ group75
    refine forall_lt_step (f := fun g => _) ?_ group74
    refine forall_lt_step (f := fun g => _) ?_ group73
    refine forall_lt_step (f := fun g => _) ?_ group72
    refine forall_lt_step (f := fun g => _) ?_ group71
    refine forall_lt_step (f := fun g => _) ?_ group70
    refine forall_lt_step (f := fun g => _) ?_ group69
    refine forall_lt_step (f := fun g => _) ?_ group68
    refine forall_lt_step (f := fun g => _) ?_ group67
    refine forall_lt_step (f := fun g => _) ?_ group66
    refine forall_lt_step (f := fun g => _) ?_ group65
    refine forall_lt_step (f := fun g => _) ?_ group64
    refine forall_lt_step (f := fun g => _) ?_ group63
    refine forall_lt_step (f := fun g => _) ?_ group62
    refine forall_lt_step (f := fun g => _) ?_ group61
    refine forall_lt_step (f := fun g => _) ?_ group60
    refine forall_lt_step (f := fun g => _) ?_ group59
    refine forall_lt_step (f := fun g => _) ?_ group58
    refine forall_lt_step (f := fun g => _) ?_ group57
    refine forall_lt_step (f := fun g => _) ?_ group56
    refine forall_lt_step (f := fun g => _) ?_ group55
    refine forall_lt_step (f := fun g => _) ?_ group54
    refine forall_lt_step (f := fun g => _) ?_ group53
    refine forall_lt_step (f := fun g => _) ?_ group52
    refine forall_lt_step (f := fun g => _) ?_ group51
    refine forall_lt_step (f := fun g => _) ?_ group50
    refine forall_lt_step (f := fun g => _) ?_ group49
    refine forall_lt_step (f := fun g => _) ?_ group48
    refine forall_lt_step (f := fun g => _) ?_ group47
    refine forall_lt_step (f := fun g => _) ?_ group46
    refine forall_lt_step (f := fun g => _) ?_ group45
    refine forall_lt_step (f := fun g => _) ?_ group44
    refine forall_lt_step (f := fun g => _) ?_ group43
    refine forall_lt_step (f := fun g => _) ?_ group42
    refine forall_lt_step (f := fun g => _) ?_ group41
    refine forall_lt_step (f := fun g => _) ?_ group40
    refine forall_lt_step (f := fun g => _) ?_ group39
    refine forall_lt_step (f := fun g => _) ?_ group38
    refine forall_lt_step (f := fun g => _) ?_ group37
    refine forall_lt_step (f := fun g => _) ?_ group36
    refine forall_lt_step (f := fun g => _) ?_ group35
    refine forall_lt_step (f := fun g => _) ?_ group34
    refine forall_lt_step (f := fun g => _) ?_ group33
    refine forall_lt_step (f := fun g => _) ?_ group32
    refine forall_lt_step (f := fun g => _) ?_ group31
    refine forall_lt_step (f := fun g => _) ?_ group30
    refine forall_lt_step (f := fun g => _) ?_ group29
    refine forall_lt_step (f := fun g => _) ?_ group28
    refine forall_lt_step (f := fun g => _) ?_ group27
    refine forall_lt_step (f := fun g => _) ?_ group26
    refine forall_lt_step (f := fun g => _) ?_ group25
    refine forall_lt_step (f := fun g => _) ?_ group24
    refine forall_lt_step (f := fun g => _) ?_ group23
    refine forall_lt_step (f := fun g => _) ?_ group22
    refine forall_lt_step (f := fun g => _) ?_ group21
    refine forall_lt_step (f := fun g => _) ?_ group20
    refine forall_lt_step (f := fun g => _) ?_ group19
    refine forall_lt_step (f := fun g => _) ?_ group18
    refine forall_lt_step (f := fun g => _) ?_ group17
    refine forall_lt_step (f := fun g => _) ?_ group16
    refine forall_lt_step (f := fun g => _) ?_ group15
    refine forall_lt_step (f := fun g => _) ?_ group14
    refine forall_lt_step (f := fun g => _) ?_ group13
    refine forall_lt_step (f := fun g => _) ?_ group12
    refine forall_lt_step (f := fun g => _) ?_ group11
    refine forall_lt_step (f := fun g => _) ?_ group10
    refine forall_lt_step (f := fun g => _) ?_ group09
    refine forall_lt_step (f := fun g => _) ?_ group08
    refine forall_lt_step (f := fun g => _) ?_ group07
    refine forall_lt_step (f := fun g => _) ?_ group06
    refine forall_lt_step (f := fun g => _) ?_ group05
    refine forall_lt_step (f := fun g => _) ?_ group04
    refine forall_lt_step (f := fun g => _) ?_ group03
    refine forall_lt_step (f := fun g => _) ?_ group02
    refine forall_lt_step (f := fun g => _) ?_ group01
    refine forall_lt_step (f := fun g => _) ?_ group00
    exact forall_lt_zero _)

end QED.FourLoop.GroupV.SetThree.Path.Rows01

end
