/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Rows09Data
public import QED.FourLoop.GroupV.Path.ChosenGroups
public meta import QED.FourLoop.GroupV.Path.ChoiceText

/-!
# Inserted values in rows of the path of set 3: the tests

The tests for the row 360 that need no long numbers. The names of the tests are explained in
`InsertedRows.lean`.
-/

@[expose] public section

open QED.Algebra.RatCert.Replay QED.FourLoop.GroupV.Path

namespace QED.FourLoop.GroupV.SetThree.Path.Rows09

path_rows_links

path_rows_choices 254

/-- The labels and coefficients that are visited in the groups are all of them. -/
theorem chosen : ChosenTest 254 storedLabels rows labelTree chosenRows visited :=
  ⟨labelTree_eq, chosenRows_eq, terms_eq, by decide +kernel⟩

/-- The parameters of the groups are admissible. -/
theorem params_ok : ∀ g < 254, checkParams (params g) = true := by decide +kernel

/-- The stored values of the labels have the right form, part 0. -/
theorem stored0 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part0] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 1. -/
theorem stored1 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part1] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 2. -/
theorem stored2 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part2] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 3. -/
theorem stored3 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part3] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 4. -/
theorem stored4 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part4] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 5. -/
theorem stored5 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part5] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 6. -/
theorem stored6 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part6] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 7. -/
theorem stored7 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part7] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 8. -/
theorem stored8 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part8] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 9. -/
theorem stored9 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part9] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 10. -/
theorem stored10 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part10] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 11. -/
theorem stored11 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part11] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 12. -/
theorem stored12 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part12] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 13. -/
theorem stored13 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part13] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 14. -/
theorem stored14 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part14] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 15. -/
theorem stored15 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part15] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 16. -/
theorem stored16 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part16] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 17. -/
theorem stored17 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part17] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 18. -/
theorem stored18 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part18] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 19. -/
theorem stored19 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part19] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 20. -/
theorem stored20 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part20] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 21. -/
theorem stored21 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part21] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 22. -/
theorem stored22 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part22] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 23. -/
theorem stored23 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part23] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 24. -/
theorem stored24 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part24] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 25. -/
theorem stored25 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part25] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 26. -/
theorem stored26 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part26] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 27. -/
theorem stored27 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part27] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 28. -/
theorem stored28 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part28] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 29. -/
theorem stored29 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part29] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 30. -/
theorem stored30 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part30] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 31. -/
theorem stored31 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part31] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form, part 32. -/
theorem stored32 : every (checkStoredShape 254 (numberAt laneTable)) [storedLabels.part32] = true :=
  every_of_namedShape (by decide +kernel)

/-- The stored values of the labels have the right form. -/
theorem storedForm : every (checkStoredShape 254 (numberAt laneTable)) storedLabels = true :=
  every_of_parts (.cons stored0 (.cons stored1 (.cons stored2 (.cons stored3 (.cons stored4
    (.cons stored5 (.cons stored6 (.cons stored7 (.cons stored8 (.cons stored9
    (.cons stored10 (.cons stored11 (.cons stored12 (.cons stored13 (.cons
    stored14 (.cons stored15 (.cons stored16 (.cons stored17 (.cons stored18
    (.cons stored19 (.cons stored20 (.cons stored21 (.cons stored22 (.cons
    stored23 (.cons stored24 (.cons stored25 (.cons stored26 (.cons stored27
    (.cons stored28 (.cons stored29 (.cons stored30 (.cons stored31 (.cons
    stored32 .nil)))))))))))))))))))))))))))))))))

/-- The groups of each label increase. -/
theorem sorted : every (fun s => StoredLabel.rec (fun L _ _ => labelSorted L) s) storedLabels =
    true := by decide +kernel

/-- The rows have the right form. -/
theorem shape : every (insertedShape 254 (numberAt laneTable) 6573) rows = true := by decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.Rows09

end
