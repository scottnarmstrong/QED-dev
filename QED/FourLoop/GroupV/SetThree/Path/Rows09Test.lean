/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows09Data
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part0
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part1
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part2
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part3
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part4
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part5
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part6
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part7
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part8
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part9
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part10
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part11
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part12
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part13
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part14
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part15
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part16
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part17
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part18
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part19
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part20
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part21
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part22
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part23
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part24
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part25
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part26
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part27
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part28
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part29
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part30
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part31
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part32
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part33
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part34
public import QED.FourLoop.GroupV.SetThree.Path.Rows09Part35
public meta import QED.FourLoop.GroupV.Path.NumberedProofs

/-!
# Inserted values in rows of the path of set 3: the tests

All tests for the row 360 together. The names of the tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows09

/-- **The sums of the rows are right.** -/
theorem inserted : InsertionTest Common.factors RowFactors.factors params 254 (numberAt laneTable)
    label 6573 storedLabels rows incoming where
  params := params_ok
  stored := lazyAnd_of sorted storedForm
  labels := ⟨table_eq, by decide +kernel, rfl, incoming_eq⟩
  shape := shape
  entries := entries_eq
  groups := chosen.groups (choice := labelChoice) storedForm (numbered_proofs% group)

end QED.FourLoop.GroupV.SetThree.Path.Rows09

end
