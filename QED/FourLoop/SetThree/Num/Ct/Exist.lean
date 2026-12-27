/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Pole
public import QED.FourLoop.SetThree.Num.Ct.Sectors

/-!
# The factors of the counterterms: every label has a value

For each sector of `probOne` and `probTwo`: the two polynomials of the lines, the rows of the cone
of their exponents, and a certificate that the rows are complete. It follows that every label has a
value for all dimensions that are not rational and for all positive values of the parameter.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

/-- The polynomials of the sector 0 of `probOne`. -/
def tabOne0 : Tab := ⟨[([0, 1], 1), ([1, 0], 1)], [([0, 2], 1, 0)]⟩

/-- The rows of the sector 0 of `probOne`. -/
def rowsOne0 : List (List ℤ) := [[-2, -1, 2], [1, 0, 0], [1, 1, -1], [-1, -1, 2], [0, 1, 0]]

/-- The completeness of these rows. -/
def coneOne0 : List (List ℤ × List (List ℤ)) := [([-2, -1, 2], [[1, 0, 1]]), ([1, 1, -1], [[0, 1,
  1]])]

/-- Every label of the sector 0 of `probOne` has a value. -/
theorem famsOne0 : probOne.Fams 0 :=
  (Prob.famsOn_of_check (τ := tabOne0) (U := rowsOne0) (w := [1, 3])
    (h := 3) (C := coneOne0) (D := 1)
    (A := [[1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

/-- The polynomials of the sector 1 of `probOne`. -/
def tabOne1 : Tab := ⟨[([0, 1], 1), ([1, 0], 1)], [([0, 2], 1, 0), ([1, 1], 0, 1), ([2, 0], 0,
  1)]⟩

/-- The rows of the sector 1 of `probOne`. -/
def rowsOne1 : List (List ℤ) := [[-1, -1, 2], [0, 1, 0], [1, 0, 0], [1, 1, -1]]

/-- The completeness of these rows. -/
def coneOne1 : List (List ℤ × List (List ℤ)) := [([1, 1, -1], [[0, 1, 1], [1, 0, 1]])]

/-- Every label of the sector 1 of `probOne` has a value. -/
theorem famsOne1 : probOne.Fams 1 :=
  (Prob.famsOn_of_check (τ := tabOne1) (U := rowsOne1) (w := [2, 1])
    (h := 2) (C := coneOne1) (D := 1)
    (A := [[1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

/-- The polynomials of the sector 0 of `probTwo`. -/
def tabTwo0 : Tab := ⟨[([0, 0, 0, 1, 1], 1), ([0, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0], 1), ([0, 1,
  0, 1, 0], 1), ([0, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0], 1), ([1, 1, 0, 0,
  0], 1)], [([0, 0, 0, 1, 2], 1, 0), ([0, 0, 0, 2, 1], 1, 0), ([0, 0, 1, 0, 2], 1, 0), ([0, 0, 1,
  1, 1], 2, 0), ([0, 0, 1, 2, 0], 1, 0), ([0, 0, 2, 0, 1], 1, 0), ([0, 0, 2, 1, 0], 1, 0), ([0, 1,
  0, 2, 0], 1, 0), ([0, 1, 1, 1, 0], 2, 0), ([0, 1, 2, 0, 0], 1, 0), ([1, 0, 0, 0, 2], 1, 0), ([1,
  0, 0, 1, 1], 2, 0), ([1, 0, 0, 2, 0], 1, 0)]⟩

/-- The rows of the sector 0 of `probTwo`. -/
def rowsTwo0 : List (List ℤ) := [[-2, -2, -1, -1, -1, 4], [-2, 0, -1, 0, 0, 2], [-1, -1, -1, -1,
  -1, 3], [0, -2, 0, 0, -1, 2], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1,
  0, 0, 0, 0], [0, 1, 0, 1, 1, -1], [1, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, -1], [1, 1, 1, 0, 1, -1],
  [1, 1, 1, 1, 1, -2]]

/-- The completeness of these rows. -/
def coneTwo0 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -2], [[0, 0, 0, 0, 2, 1], [0, 0,
  0, 2, 0, 1], [0, 0, 2, 0, 0, 1], [0, 2, 0, 0, 0, 1], [2, 0, 0, 0, 0, 1]]), ([-2, -2, -1, -1, -1,
  4], [[0, 1, 0, 0, 2, 1], [0, 1, 0, 2, 0, 1], [0, 1, 2, 0, 0, 1], [1, 0, 0, 0, 2, 1], [1, 0, 0,
  2, 0, 1], [1, 0, 2, 0, 0, 1]]), ([1, 1, 1, 0, 1, -1], [[0, 0, 0, 1, 1, 1], [0, 0, 0, 2, 1, 1],
  [0, 0, 1, 1, 0, 1], [0, 0, 1, 2, 0, 1], [0, 1, 0, 1, 0, 1], [1, 0, 0, 1, 0, 1]]), ([-2, 0, -1,
  0, 0, 2], [[0, 0, 2, 0, 1, 1], [0, 0, 2, 1, 0, 1], [1, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1]]),
  ([0, 1, 0, 1, 1, -1], [[0, 0, 1, 0, 1, 1], [0, 1, 1, 0, 0, 1]]), ([0, -2, 0, 0, -1, 2], [[0, 0,
  0, 1, 2, 1], [0, 0, 1, 0, 2, 1]]), ([1, 0, 1, 1, 0, -1], [])]

/-- Every label of the sector 0 of `probTwo` has a value. -/
theorem famsTwo0 : probTwo.Fams 0 :=
  (Prob.famsOn_of_check (τ := tabTwo0) (U := rowsTwo0) (w := [1, 1, 1, 1, 1])
    (h := 2) (C := coneTwo0) (D := 1)
    (A := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

/-- The polynomials of the sector 1 of `probTwo`. -/
def tabTwo1 : Tab := ⟨[([0, 0, 0, 1, 1], 1), ([0, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0], 1), ([0, 1,
  0, 1, 0], 1), ([0, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0], 1), ([1, 1, 0, 0,
  0], 1)], [([0, 0, 0, 1, 2], 1, 0), ([0, 0, 0, 2, 1], 1, 0), ([0, 0, 1, 0, 2], 1, 0), ([0, 0, 1,
  1, 1], 2, 0), ([0, 0, 1, 2, 0], 1, 0), ([0, 0, 2, 0, 1], 1, 0), ([0, 0, 2, 1, 0], 1, 0), ([0, 1,
  0, 2, 0], 1, 0), ([0, 1, 1, 1, 0], 2, 0), ([0, 1, 2, 0, 0], 1, 0), ([1, 0, 0, 0, 2], 1, 0), ([1,
  0, 0, 1, 1], 2, 1), ([1, 0, 0, 2, 0], 1, 0), ([1, 0, 1, 0, 1], 0, 1), ([1, 0, 1, 1, 0], 0, 1),
  ([1, 1, 0, 1, 0], 0, 1), ([1, 1, 1, 0, 0], 0, 1), ([2, 0, 0, 0, 1], 0, 1), ([2, 0, 0, 1, 0], 0,
  1), ([2, 1, 0, 0, 0], 0, 1)]⟩

/-- The rows of the sector 1 of `probTwo`. -/
def rowsTwo1 : List (List ℤ) := [[-1, -1, -1, -1, -1, 3], [0, -2, 0, 0, -1, 2], [0, 0, 0, 0, 1,
  0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, -1], [1, 0, 0,
  0, 0, 0], [1, 0, 1, 1, 0, -1], [1, 1, 1, 0, 1, -1], [1, 1, 1, 1, 1, -2]]

/-- The completeness of these rows. -/
def coneTwo1 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -2], [[0, 0, 0, 0, 2, 1], [0, 0,
  0, 2, 0, 1], [0, 0, 2, 0, 0, 1], [0, 2, 0, 0, 0, 1], [2, 0, 0, 0, 0, 1]]), ([1, 1, 1, 0, 1, -1],
  [[0, 0, 0, 1, 1, 1], [0, 0, 0, 2, 1, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 2, 0, 1], [0, 1, 0, 1, 0,
  1], [0, 1, 0, 2, 0, 1], [1, 0, 0, 1, 0, 1], [1, 0, 0, 2, 0, 1]]), ([0, -2, 0, 0, -1, 2], [[0, 0,
  0, 1, 2, 1], [0, 0, 1, 0, 2, 1], [0, 1, 1, 0, 0, 1], [0, 1, 2, 0, 0, 1], [1, 0, 0, 0, 2, 1], [1,
  1, 0, 0, 0, 1], [2, 1, 0, 0, 0, 1]]), ([1, 0, 1, 1, 0, -1], [[0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1,
  1]]), ([0, 1, 0, 1, 1, -1], [[0, 0, 2, 0, 1, 1], [0, 0, 2, 1, 0, 1], [2, 0, 0, 0, 1, 1], [2, 0,
  0, 1, 0, 1]])]

/-- Every label of the sector 1 of `probTwo` has a value. -/
theorem famsTwo1 : probTwo.Fams 1 :=
  (Prob.famsOn_of_check (τ := tabTwo1) (U := rowsTwo1) (w := [1, 1, 1, 1, 1])
    (h := 2) (C := coneTwo1) (D := 1)
    (A := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

/-- The polynomials of the sector 2 of `probTwo`. -/
def tabTwo2 : Tab := ⟨[([0, 0, 0, 1, 1], 1), ([0, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0], 1), ([0, 1,
  0, 1, 0], 1), ([0, 1, 1, 0, 0], 1), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0], 1), ([1, 1, 0, 0,
  0], 1)], [([0, 0, 0, 1, 2], 1, 0), ([0, 0, 0, 2, 1], 1, 0), ([0, 0, 1, 0, 2], 1, 0), ([0, 0, 1,
  1, 1], 2, 0), ([0, 0, 1, 2, 0], 1, 0), ([0, 0, 2, 0, 1], 1, 0), ([0, 0, 2, 1, 0], 1, 0), ([0, 1,
  0, 1, 1], 0, 1), ([0, 1, 0, 2, 0], 1, 0), ([0, 1, 1, 0, 1], 0, 1), ([0, 1, 1, 1, 0], 2, 1), ([0,
  1, 2, 0, 0], 1, 0), ([0, 2, 0, 1, 0], 0, 1), ([0, 2, 1, 0, 0], 0, 1), ([1, 0, 0, 0, 2], 1, 0),
  ([1, 0, 0, 1, 1], 2, 0), ([1, 0, 0, 2, 0], 1, 0), ([1, 1, 0, 0, 1], 0, 1), ([1, 1, 0, 1, 0], 0,
  1), ([1, 2, 0, 0, 0], 0, 1)]⟩

/-- The rows of the sector 2 of `probTwo`. -/
def rowsTwo2 : List (List ℤ) := [[-2, 0, -1, 0, 0, 2], [-1, -1, -1, -1, -1, 3], [0, 0, 0, 0, 1,
  0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, -1], [1, 0, 0,
  0, 0, 0], [1, 0, 1, 1, 0, -1], [1, 1, 1, 0, 1, -1], [1, 1, 1, 1, 1, -2]]

/-- The completeness of these rows. -/
def coneTwo2 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -2], [[0, 0, 0, 0, 2, 1], [0, 0,
  0, 2, 0, 1], [0, 0, 2, 0, 0, 1], [0, 2, 0, 0, 0, 1], [2, 0, 0, 0, 0, 1]]), ([1, 1, 1, 0, 1, -1],
  [[0, 0, 0, 1, 1, 1], [0, 0, 0, 2, 1, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 2, 0, 1], [0, 1, 0, 1, 0,
  1], [0, 1, 0, 2, 0, 1], [1, 0, 0, 1, 0, 1], [1, 0, 0, 2, 0, 1]]), ([-2, 0, -1, 0, 0, 2], [[0, 0,
  2, 0, 1, 1], [0, 0, 2, 1, 0, 1], [0, 1, 2, 0, 0, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 2, 1], [1,
  1, 0, 0, 0, 1], [1, 2, 0, 0, 0, 1]]), ([0, 1, 0, 1, 1, -1], [[0, 0, 1, 0, 1, 1], [0, 1, 1, 0, 0,
  1]]), ([1, 0, 1, 1, 0, -1], [[0, 0, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1], [0, 2, 0, 1, 0, 1], [0, 2,
  1, 0, 0, 1]])]

/-- Every label of the sector 2 of `probTwo` has a value. -/
theorem famsTwo2 : probTwo.Fams 2 :=
  (Prob.famsOn_of_check (τ := tabTwo2) (U := rowsTwo2) (w := [1, 1, 1, 1, 1])
    (h := 2) (C := coneTwo2) (D := 1)
    (A := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

/-- The polynomials of the sector 3 of `probTwo`. -/
def tabTwo3 : Tab := ⟨[([0, 0, 1, 1], 1), ([0, 1, 0, 1], 1), ([0, 1, 1, 0], 1), ([1, 0, 0, 1], 1),
  ([1, 1, 0, 0], 1)], [([0, 0, 1, 2], 1, 0), ([0, 0, 2, 1], 1, 0), ([0, 1, 0, 2], 1, 0), ([0, 1,
  1, 1], 2, 0), ([0, 1, 2, 0], 1, 0), ([1, 0, 0, 2], 1, 0)]⟩

/-- The rows of the sector 3 of `probTwo`. -/
def rowsTwo3 : List (List ℤ) := [[-2, -2, -1, -1, 4], [-2, 0, -1, 0, 2], [-1, -1, -1, -1, 3], [0,
  -1, 0, 0, 1], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 1, 0, 1, -1], [1, 0, 0, 0, 0], [1, 1, 1, 0,
  -1], [1, 1, 1, 1, -2], [0, 0, 0, 1, 0]]

/-- The completeness of these rows. -/
def coneTwo3 : List (List ℤ × List (List ℤ)) := [([0, -1, 0, 0, 1], [[0, 1, 0, 0, 1], [0, 1, 0, 2,
  1], [0, 1, 2, 0, 1], [2, 1, 0, 0, 1]]), ([0, 1, 0, 1, -1], [[0, 0, 0, 1, 1], [0, 0, 2, 1, 1],
  [2, 0, 0, 1, 1]]), ([-2, -2, -1, -1, 4], [[1, 0, 0, 2, 1], [1, 0, 1, 1, 1], [1, 1, 0, 0, 1], [3,
  0, 0, 2, 2]]), ([-2, 0, -1, 0, 2], [[1, 0, 0, 1, 1]]), ([1, 1, 1, 0, -1], [[0, 0, 1, 1, 1], [0,
  0, 1, 2, 1]]), ([1, 1, 1, 1, -2], [[0, 1, 0, 1, 1], [0, 1, 1, 0, 1]])]

/-- Every label of the sector 3 of `probTwo` has a value. -/
theorem famsTwo3 : probTwo.Fams 3 :=
  (Prob.famsOn_of_check (τ := tabTwo3) (U := rowsTwo3) (w := [1, 1, 1, 2])
    (h := 2) (C := coneTwo3) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

/-- The polynomials of the sector 4 of `probTwo`. -/
def tabTwo4 : Tab := ⟨[([0, 0, 1, 1], 1), ([0, 1, 0, 1], 1), ([0, 1, 1, 0], 1), ([1, 0, 0, 1], 1),
  ([1, 1, 0, 0], 1)], [([0, 0, 1, 2], 1, 0), ([0, 0, 2, 1], 1, 0), ([0, 1, 0, 2], 1, 0), ([0, 1,
  1, 1], 2, 0), ([0, 1, 2, 0], 1, 0), ([1, 0, 0, 2], 1, 0), ([1, 0, 1, 1], 0, 1), ([1, 1, 0, 1],
  0, 1), ([1, 1, 1, 0], 0, 1), ([2, 0, 0, 1], 0, 1), ([2, 1, 0, 0], 0, 1)]⟩

/-- The rows of the sector 4 of `probTwo`. -/
def rowsTwo4 : List (List ℤ) := [[-1, -1, -1, -1, 3], [0, -1, 0, 0, 1], [0, 0, 1, 0, 0], [0, 1, 0,
  0, 0], [0, 1, 0, 1, -1], [1, 0, 0, 0, 0], [1, 1, 1, 0, -1], [1, 1, 1, 1, -2], [0, 0, 0, 1, 0]]

/-- The completeness of these rows. -/
def coneTwo4 : List (List ℤ × List (List ℤ)) := [([0, -1, 0, 0, 1], [[0, 1, 0, 0, 1], [0, 1, 0, 2,
  1], [0, 1, 2, 0, 1], [2, 1, 0, 0, 1]]), ([0, 1, 0, 1, -1], [[0, 0, 0, 1, 1], [0, 0, 2, 1, 1],
  [2, 0, 0, 1, 1]]), ([1, 1, 1, 0, -1], [[0, 0, 1, 1, 1], [0, 0, 1, 2, 1], [1, 0, 0, 1, 1], [1, 0,
  0, 2, 1]]), ([1, 1, 1, 1, -2], [[0, 1, 0, 1, 1], [0, 1, 1, 0, 1], [1, 1, 0, 0, 1]])]

/-- Every label of the sector 4 of `probTwo` has a value. -/
theorem famsTwo4 : probTwo.Fams 4 :=
  (Prob.famsOn_of_check (τ := tabTwo4) (U := rowsTwo4) (w := [1, 1, 1, 2])
    (h := 2) (C := coneTwo4) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

/-- The polynomials of the sector 5 of `probTwo`. -/
def tabTwo5 : Tab := ⟨[([0, 0, 1, 1], 1), ([0, 1, 0, 1], 1), ([0, 1, 1, 0], 1), ([1, 0, 0, 1], 1),
  ([1, 1, 0, 0], 1)], [([0, 0, 1, 2], 1, 0), ([0, 0, 2, 1], 1, 0), ([0, 1, 0, 2], 1, 0), ([0, 1,
  1, 1], 2, 1), ([0, 1, 2, 0], 1, 0), ([0, 2, 0, 1], 0, 1), ([0, 2, 1, 0], 0, 1), ([1, 0, 0, 2],
  1, 0), ([1, 1, 0, 1], 0, 1), ([1, 2, 0, 0], 0, 1)]⟩

/-- The rows of the sector 5 of `probTwo`. -/
def rowsTwo5 : List (List ℤ) := [[-2, 0, -1, 0, 2], [-1, -1, -1, -1, 3], [0, 0, 0, 1, 0], [0, 0,
  1, 0, 0], [0, 1, 0, 0, 0], [0, 1, 0, 1, -1], [1, 0, 0, 0, 0], [1, 0, 1, 1, -1], [1, 1, 1, 0,
  -1], [1, 1, 1, 1, -2]]

/-- The completeness of these rows. -/
def coneTwo5 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, -2], [[0, 0, 0, 2, 1], [0, 0, 2, 0,
  1], [0, 2, 0, 0, 1], [2, 0, 0, 0, 1]]), ([-2, 0, -1, 0, 2], [[0, 0, 2, 1, 1], [0, 1, 2, 0, 1],
  [1, 0, 0, 1, 1], [1, 0, 0, 2, 1], [1, 1, 0, 0, 1], [1, 2, 0, 0, 1]]), ([0, 1, 0, 1, -1], [[0, 0,
  1, 1, 1], [0, 1, 1, 0, 1]]), ([1, 0, 1, 1, -1], [[0, 1, 0, 1, 1], [0, 2, 0, 1, 1], [0, 2, 1, 0,
  1]]), ([1, 1, 1, 0, -1], [[0, 0, 1, 2, 1], [0, 1, 0, 2, 1]])]

/-- Every label of the sector 5 of `probTwo` has a value. -/
theorem famsTwo5 : probTwo.Fams 5 :=
  (Prob.famsOn_of_check (τ := tabTwo5) (U := rowsTwo5) (w := [1, 2, 1, 1])
    (h := 2) (C := coneTwo5) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

/-- The polynomials of the sector 6 of `probTwo`. -/
def tabTwo6 : Tab := ⟨[([0, 0, 1, 1], 1), ([0, 1, 1, 0], 1), ([1, 0, 0, 1], 1), ([1, 1, 0, 0],
  1)], [([0, 0, 1, 2], 1, 0), ([0, 0, 2, 1], 1, 0), ([0, 1, 2, 0], 1, 0), ([1, 0, 0, 2], 1, 0)]⟩

/-- The rows of the sector 6 of `probTwo`. -/
def rowsTwo6 : List (List ℤ) := [[-2, 0, -1, 0, 2], [-1, -1, -1, -1, 3], [0, -2, 0, -1, 2], [0, 1,
  0, 0, 0], [0, 1, 0, 1, -1], [1, 0, 0, 0, 0], [1, 0, 1, 0, -1], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]

/-- The completeness of these rows. -/
def coneTwo6 : List (List ℤ × List (List ℤ)) := [([-2, 0, -1, 0, 2], [[0, 0, 2, 0, 1], [0, 0, 2,
  1, 1], [0, 1, 2, 0, 1], [1, 0, 0, 0, 1], [1, 0, 0, 2, 1], [1, 2, 0, 0, 1]]), ([1, 0, 1, 0, -1],
  [[0, 0, 1, 0, 1], [0, 0, 1, 2, 1], [0, 2, 1, 0, 1]]), ([0, -2, 0, -1, 2], [[0, 1, 1, 0, 1], [1,
  1, 0, 0, 1]]), ([0, 1, 0, 1, -1], [[0, 0, 1, 1, 1], [1, 0, 0, 1, 1]])]

/-- Every label of the sector 6 of `probTwo` has a value. -/
theorem famsTwo6 : probTwo.Fams 6 :=
  (Prob.famsOn_of_check (τ := tabTwo6) (U := rowsTwo6) (w := [1, 1, 3, 3])
    (h := 3) (C := coneTwo6) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).fams

end QED.FourLoop.SetThree.Num
