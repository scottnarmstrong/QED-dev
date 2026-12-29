/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows02Data
public import QED.FourLoop.GroupV.Path.ChosenGroups
public meta import QED.FourLoop.GroupV.Path.ChoiceText

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for 590 rows, from 1 to 795 that need no long numbers. The names of the tests are
explained in `InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows02

path_rows_links

path_rows_choices 70

/-- The labels and coefficients that are visited in the groups are all of them. -/
theorem chosen : ChosenTest 70 storedLabels rows labelTree chosenRows visited :=
  ⟨labelTree_eq, chosenRows_eq, terms_eq, by decide +kernel⟩

/-- The parameters of the groups are admissible. -/
theorem params_ok : ∀ g < 70, checkParams (params g) = true := by decide +kernel

/-- The stored values of the labels have the right form, part 0. -/
theorem stored0 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part0] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 1. -/
theorem stored1 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part1] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 2. -/
theorem stored2 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part2] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 3. -/
theorem stored3 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part3] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 4. -/
theorem stored4 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part4] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 5. -/
theorem stored5 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part5] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 6. -/
theorem stored6 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part6] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 7. -/
theorem stored7 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part7] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 8. -/
theorem stored8 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part8] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 9. -/
theorem stored9 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part9] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 10. -/
theorem stored10 : every (checkStoredShape 70 (numberAt laneTable)) [storedLabels.part10] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form. -/
theorem storedForm : every (checkStoredShape 70 (numberAt laneTable)) storedLabels = true :=
  every_of_parts (.cons stored0 (.cons stored1 (.cons stored2 (.cons stored3 (.cons stored4
    (.cons stored5 (.cons stored6 (.cons stored7 (.cons stored8 (.cons stored9
    (.cons stored10 .nil)))))))))))

/-- The groups of each label increase. -/
theorem sorted : every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) storedLabels =
    true := by decide +kernel

/-- The rows have the right form. -/
theorem shape : every (insertedShape 70 (numberAt laneTable) 2150) rows = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows02

end
