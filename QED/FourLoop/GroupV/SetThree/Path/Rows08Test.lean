/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows08Data
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part0
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part1
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part2
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part3
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part4
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part5
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part6
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part7
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part8
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part9
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part10
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part11
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part12
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part13
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part14
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part15
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part16
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part17
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part18
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part19
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part20
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part21
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part22
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part23
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part24
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part25
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part26
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part27
public import QED.FourLoop.GroupV.SetThree.Path.Rows08Part28
public meta import QED.FourLoop.GroupV.Path.NumberedProofs

/-!
# Inserted values in rows of the path of set 3: the tests

All tests for the rows 0, 375, 376, 379 and 438 together. The names of the tests are explained in
`InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows08

/-- **The sums of the rows are right.** -/
theorem inserted : InsertionTest Common.factors RowFactors.factors params 267 (numberAt laneTable)
    label 3232 storedLabels rows incoming where
  params := params_ok
  stored := lazyAnd_of sorted storedForm
  labels := ⟨table_eq, by decide +kernel, rfl, incoming_eq⟩
  shape := shape
  entries := entries_eq
  groups := chosen.groups (choice := labelChoice) storedForm (numbered_proofs% group)

end QED.FourLoop.GroupV.SetThree.Path.Rows08

end
