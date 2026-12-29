/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows06Data
public import QED.FourLoop.GroupV.SetThree.Path.Rows06Part0
public import QED.FourLoop.GroupV.SetThree.Path.Rows06Part1
public import QED.FourLoop.GroupV.SetThree.Path.Rows06Part2
public import QED.FourLoop.GroupV.SetThree.Path.Rows06Part3
public import QED.FourLoop.GroupV.SetThree.Path.Rows06Part4
public meta import QED.FourLoop.GroupV.Path.NumberedProofs

/-!
# Inserted values in rows of the path of set 3: the tests

All tests for 12 rows, from 55 to 496 together. The names of the tests are explained in
`InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows06

/-- **The sums of the rows are right.** -/
theorem inserted : InsertionTest Common.factors RowFactors.factors params 100 (numberAt laneTable)
    label 1254 storedLabels rows incoming where
  params := params_ok
  stored := lazyAnd_of sorted storedForm
  labels := ⟨table_eq, by decide +kernel, rfl, incoming_eq⟩
  shape := shape
  entries := entries_eq
  groups := chosen.groups (choice := labelChoice) storedForm (numbered_proofs% group)

end QED.FourLoop.GroupV.SetThree.Path.Rows06

end
