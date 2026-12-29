/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows04Data
public import QED.FourLoop.GroupV.Path.ChosenGroups
public meta import QED.FourLoop.GroupV.Path.ChoiceText

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for the rows 63, 501, 502, 503, 504 and 505 that need no long numbers. The names of the
tests are explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows04

path_rows_links

path_rows_choices 69

/-- The labels and coefficients that are visited in the groups are all of them. -/
theorem chosen : ChosenTest 69 storedLabels rows labelTree chosenRows visited :=
  ⟨labelTree_eq, chosenRows_eq, terms_eq, by decide +kernel⟩

/-- The parameters of the groups are admissible. -/
theorem params_ok : ∀ g < 69, checkParams (params g) = true := by decide +kernel

/-- The stored values of the labels have the right form, part 0. -/
theorem stored0 : every (checkStoredShape 69 (numberAt laneTable)) [storedLabels.part0] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 1. -/
theorem stored1 : every (checkStoredShape 69 (numberAt laneTable)) [storedLabels.part1] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 2. -/
theorem stored2 : every (checkStoredShape 69 (numberAt laneTable)) [storedLabels.part2] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 3. -/
theorem stored3 : every (checkStoredShape 69 (numberAt laneTable)) [storedLabels.part3] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form. -/
theorem storedForm : every (checkStoredShape 69 (numberAt laneTable)) storedLabels = true :=
  every_of_parts (.cons stored0 (.cons stored1 (.cons stored2 (.cons stored3 .nil))))

/-- The groups of each label increase. -/
theorem sorted : every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) storedLabels =
    true := by decide +kernel

/-- The rows have the right form. -/
theorem shape : every (insertedShape 69 (numberAt laneTable) 780) rows = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows04

end
