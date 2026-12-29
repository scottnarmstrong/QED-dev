/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.DerivativeRows
public import QED.FourLoop.GroupV.SetThree.RowBelow.DerivativeTest0
public import QED.FourLoop.GroupV.SetThree.RowBelow.DerivativeTest1
public import QED.FourLoop.GroupV.SetThree.RowBelow.DerivativeTest2
public import QED.FourLoop.GroupV.SetThree.RowBelow.DerivativeTest3
import Mathlib.Tactic.IntervalCases

/-!
# The derivatives of the functions of the path are functions of the row for `0 < t < 1`

`certificate` shows for each row of `derivativeRows` that it belongs to the function `theta^k G i`,
with `theta = t * d/dt`. The hypotheses say that the row `r` has the stored system and the stored
combinations of the functions of the path. `getElem_used`: the rows that are used in the expansion
of the row are the first 217 ones.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowBelow

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

noncomputable section

variable {r : RowFunctions (n := 358)}

/-- All groups of steps have a true test. -/
theorem groups_test : ∀ a < derivativeRows.groups.length,
    (derivativeRows.group a).test system.all 354 = true := by
  intro a ha
  change a < 4 at ha
  interval_cases a
  · exact group0_test
  · exact group1_test
  · exact group2_test
  · exact group3_test

/-- **The function of the row `t` of `derivativeRows` is `theta^k G i`**, for each row `r` with the
stored system and the stored combinations. -/
def certificate (hN : r.N = size) (hD : r.D.sys = system.all)
    (hS : r.S = storedMatrix r.N 358 functionMatrix) (t : ℕ) (ht : t < derivativeRows.n) :
    ThetaCertificate r ⟨derivativeRows.index t, DerivativeRows.index_lt numbers_test ht⟩
      (derivativeRows.order t) (derivativeRows.row t) :=
  have h : r.N = 354 := hN
  DerivativeRows.certificate hD hS (h ▸ functionMatrix.tree_eq) (h ▸ system_test) numbers_test
    (h ▸ bases_test) (h ▸ groups_test) t ht

/-- The number of the rows that the expansion of the row needs. -/
theorem length_used : further.used.length = 217 := by
  rw [← further.used_eq, List.length_map, List.length_range]

/-- The rows that the expansion of the row needs are the first ones of `derivativeRows`. -/
theorem getElem_used (a : ℕ) (ha : a < further.used.length) :
    further.used[a] = derivativeRows.row a := by
  simp only [← further.used_eq, List.getElem_map, List.getElem_range]
  rfl

end

end QED.FourLoop.GroupV.SetThree.RowBelow
