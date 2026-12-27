/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartChecked

/-!
# The sectors with one and two loop momenta: every label has a value

For each sector the file contains the two polynomials of the lines, the rows of the cone of their
exponents, a direction in which the integrals converge, and a certificate that the rows are
complete.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-- The polynomials of the sector 0 of `oneLoop`. -/
def oneTab0 : Tab := ⟨[([0, 1], 1), ([1, 0], 1)], [([0, 2], 1, 0), ([1, 1], 0, 1), ([2, 0], 0,
  1)]⟩

/-- The rows of the sector 0 of `oneLoop`. -/
def oneRows0 : List (List ℤ) := [[-1, -1, 2], [0, 1, 0], [1, 0, 0], [1, 1, -1]]

theorem oneOk0 : CheckedOn oneLoop 0 oneTab0 oneRows0 :=
  ⟨[2, 1], 2, [([1, 1, -1], [[0, 1, 1], [1, 0, 1]])], 1, [[1, 0]], by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The polynomials of the sector 1 of `oneLoop`. -/
def oneTab1 : Tab := ⟨[([1], 1)], [([2], 0, 1)]⟩

/-- The rows of the sector 1 of `oneLoop`. -/
def oneRows1 : List (List ℤ) := [[-1, 2], [1, -1], [1, 0]]

theorem oneOk1 : CheckedOn oneLoop 1 oneTab1 oneRows1 :=
  ⟨[3], 2, [([1, -1], [[1, 1]])], 1, [[1]], by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The polynomials of the sector 2 of `oneLoop`. -/
def oneTab2 : Tab := ⟨[([1], 1)], [([2], 1, 0)]⟩

/-- The rows of the sector 2 of `oneLoop`. -/
def oneRows2 : List (List ℤ) := [[-1, 2], [1, -1], [1, 0]]

theorem oneOk2 : CheckedOn oneLoop 2 oneTab2 oneRows2 :=
  ⟨[3], 2, [([1, -1], [[1, 1]])], 1, [[1]], by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The polynomials of the sector 0 of `twoLoop`. -/
def twoTab0 : Tab := ⟨[([0, 1, 1], 1), ([1, 0, 1], 1), ([1, 1, 0], 1)], [([0, 1, 2], 1, 0), ([1,
  0, 2], 1, 0)]⟩

/-- The rows of the sector 0 of `twoLoop`. -/
def twoRows0 : List (List ℤ) := [[-2, -2, -1, 4], [-1, 0, 0, 1], [0, -1, 0, 1], [1, 1, 0, -1], [1,
  1, 1, -2], [-1, -1, -1, 3], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]

theorem twoOk0 : CheckedOn twoLoop 0 twoTab0 twoRows0 :=
  ⟨[2, 2, 3], 3, [([-1, 0, 0, 1], [[1, 0, 0, 1], [1, 0, 2, 1], [1, 2, 0, 1]]), ([1, 1, 0, -1], [[0,
    1, 0, 1], [0, 1, 2, 1]]), ([-2, -2, -1, 4], [[0, 2, 0, 1], [1, 1, 0, 1]]), ([0, -1, 0, 1], []),
    ([1, 1, 1, -2], [[0, 1, 1, 1], [1, 0, 1, 1]])], 1, [[1, 0, 0], [0, 1, 0]], by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The polynomials of the sector 1 of `twoLoop`. -/
def twoTab1 : Tab := ⟨[([0, 1, 1], 1), ([1, 0, 1], 1), ([1, 1, 0], 1)], [([0, 1, 2], 1, 0), ([0,
  2, 1], 1, 0), ([1, 0, 2], 1, 0), ([1, 1, 1], 2, 0), ([1, 2, 0], 1, 0), ([2, 0, 1], 1, 0), ([2,
  1, 0], 1, 0)]⟩

/-- The rows of the sector 1 of `twoLoop`. -/
def twoRows1 : List (List ℤ) := [[-1, -1, -1, 3], [0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, -1], [1,
  0, 0, 0], [1, 0, 1, -1], [1, 1, 0, -1], [1, 1, 1, -2]]

theorem twoOk1 : CheckedOn twoLoop 1 twoTab1 twoRows1 :=
  ⟨[2, 2, 1], 2, [([1, 1, 1, -2], [[0, 0, 2, 1], [0, 2, 0, 1], [2, 0, 0, 1]]), ([0, 1, 1, -1], [[1,
    0, 1, 1], [1, 1, 0, 1], [2, 0, 1, 1], [2, 1, 0, 1]]), ([1, 0, 1, -1], [[0, 1, 1, 1], [0, 2, 1,
    1], [1, 2, 0, 1]]), ([1, 1, 0, -1], [[0, 1, 2, 1], [1, 0, 2, 1]])], 1, [[1, 0, 0], [-1, 1, 0]],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The polynomials of the sector 2 of `twoLoop`. -/
def twoTab2 : Tab := ⟨[([1, 1], 1)], [([1, 2], 1, 0), ([2, 1], 1, 0)]⟩

/-- The rows of the sector 2 of `twoLoop`. -/
def twoRows2 : List (List ℤ) := [[-1, -1, 3], [0, 1, -1], [1, 0, -1], [1, 0, 0], [0, 1, 0]]

theorem twoOk2 : CheckedOn twoLoop 2 twoTab2 twoRows2 :=
  ⟨[4, 4], 3, [([0, 1, -1], [[0, 1, 1], [2, 1, 1]]), ([1, 0, -1], [[1, 1, 1], [1, 2, 1]])], 1, [[1,
    0], [0, 1]], by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The polynomials of the sector 3 of `twoLoop`. -/
def twoTab3 : Tab := ⟨[([0, 1, 1], 1), ([1, 0, 1], 1), ([1, 1, 0], 1)], [([0, 1, 2], 1, 0), ([0,
  2, 1], 1, 0), ([1, 0, 2], 1, 0), ([1, 1, 1], 2, 0), ([1, 2, 0], 1, 0), ([2, 0, 1], 1, 0), ([2,
  1, 0], 1, 0)]⟩

/-- The rows of the sector 3 of `twoLoop`. -/
def twoRows3 : List (List ℤ) := [[-1, -1, -1, 3], [0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, -1], [1,
  0, 0, 0], [1, 0, 1, -1], [1, 1, 0, -1], [1, 1, 1, -2]]

theorem twoOk3 : CheckedOn twoLoop 3 twoTab3 twoRows3 :=
  ⟨[2, 2, 1], 2, [([1, 1, 1, -2], [[0, 0, 2, 1], [0, 2, 0, 1], [2, 0, 0, 1]]), ([0, 1, 1, -1], [[1,
    0, 1, 1], [1, 1, 0, 1], [2, 0, 1, 1], [2, 1, 0, 1]]), ([1, 0, 1, -1], [[0, 1, 1, 1], [0, 2, 1,
    1], [1, 2, 0, 1]]), ([1, 1, 0, -1], [[0, 1, 2, 1], [1, 0, 2, 1]])], 1, [[1, 0, 0], [-1, 1, 0]],
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end QED.FourLoop.SetThree.Num

end
