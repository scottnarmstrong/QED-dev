/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope
public import QED.FourLoop.SetOneD.Num.Rel.Good

/-!
# The sectors with two loop momenta

The lines and numerators of the sectors of the words with one photon and one mass insertion (0 to
3) and of their relations (4 to 7), and the common rows of their polynomials. The numerators are
the doubled scalar products `2 p i · p j`; then all relations have integer coefficients.
`prob_good`: all labels of these sectors have values.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.QuenchedLoop.Num.RelTwo

/-- **The sectors.** The second variable is the square of the external momentum. -/
def prob : Prob := ⟨2, 0, 1, [⟨3, 2, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩,
  ⟨1, 0, [1, -1, 0], [1, -1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩, ⟨0, 0, [0, 2, 0], [0, 0, 1]⟩]⟩,
  ⟨4, 1, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1,
  0]⟩, ⟨1, 0, [1, -1, 0], [1, -1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩]⟩, ⟨5, 0, [⟨0, 0, [1, 0, 0],
  [1, 0, 0]⟩, ⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, -1, 0], [1,
  -1, 0]⟩, ⟨1, 0, [1, -1, 1], [1, -1, 1]⟩]⟩, ⟨4, 1, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1,
  -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, -1, 1], [1, -1, 1]⟩, ⟨0, 0, [2, 0,
  0], [0, 1, 0]⟩]⟩, ⟨2, 3, [⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2,
  0, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩, ⟨0, 0, [0, 2, 0], [0, 0, 1]⟩]⟩, ⟨3, 2, [⟨0, 0,
  [1, 0, 0], [1, 0, 0]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, -1, -1], [1, -1, -1]⟩, ⟨0, 0,
  [2, 0, 0], [0, 1, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 0, 1]⟩]⟩, ⟨3, 2, [⟨1, 0, [0, 1, -1], [0, 1, -1]⟩,
  ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 1, 0]⟩, ⟨0, 0,
  [2, 0, 0], [0, 0, 1]⟩]⟩, ⟨4, 1, [⟨1, 0, [0, 1, -1], [0, 1, -1]⟩, ⟨1, 0, [0, 1, 0], [0, 1, 0]⟩,
  ⟨1, 0, [1, 0, -1], [1, 0, -1]⟩, ⟨1, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [2, 0, 0], [0, 1, 0]⟩]⟩]⟩

/-- The sectors as lines and scalar products. -/
def sectors : List Sector := [⟨2, [(0, [1, 0, 0]), (1, [0, 1, 0]), (1, [1, -1, 0])], [(0, 2), (1,
  2)]⟩, ⟨2, [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 0])], [(0, 2)]⟩, ⟨2,
  [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 0]), (1, [1, -1, 1])], []⟩, ⟨2,
  [(0, [1, 0, 0]), (1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, -1, 1])], [(0, 1)]⟩, ⟨2, [(1, [0, 1,
  0]), (1, [1, 0, 0])], [(0, 1), (0, 2), (1, 2)]⟩, ⟨2, [(0, [1, 0, 0]), (1, [0, 1, 0]), (1, [1,
  -1, -1])], [(0, 1), (0, 2)]⟩, ⟨2, [(1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, 0, 0])], [(0, 1),
  (0, 2)]⟩, ⟨2, [(1, [0, 1, -1]), (1, [0, 1, 0]), (1, [1, 0, -1]), (1, [1, 0, 0])], [(0, 1)]⟩]

theorem prob_sq {t : ℝ} : prob.sq t = t := by simp [Prob.sq, prob]

/-- The polynomials of the sector 0. -/
def tab0 : Tab := ⟨[([0, 1, 1], 1), ([1, 0, 1], 1), ([1, 1, 0], 1)], [([0, 1, 2], 1, 0), ([0, 2,
  1], 1, 0), ([1, 0, 2], 1, 0), ([1, 1, 1], 2, 0), ([1, 2, 0], 1, 0)]⟩

/-- The rows of the sector 0. -/
def rows0 : List (List ℤ) := [[-1, -1, -1, 3], [-1, 0, 0, 1], [1, 0, 0, 0], [1, 0, 1, -1], [1, 1,
  0, -1], [1, 1, 1, -2], [0, 1, 0, 0], [0, 0, 1, 0]]

/-- The completeness of the rows of the sector 0. -/
def cone0 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 1], [[1, 0, 0, 1], [1, 0, 2, 1], [1, 2,
  0, 1]]), ([1, 0, 1, -1], [[0, 0, 1, 1], [0, 2, 1, 1]]), ([1, 1, 0, -1], [[0, 1, 1, 1], [0, 1, 2,
  1]]), ([1, 1, 1, -2], [[1, 0, 1, 1], [1, 1, 0, 1]])]

/-- The sector 0, the lines at rest, has common rows for all positive values of the parameter. -/
theorem fams0 : prob.Fams 0 :=
  Prob.fams_of_ok (τ := tab0) (U := rows0) (w := [5, 8, 8])
    (h := 8) (C := cone0) (D := 1)
    (A := [[1, 0, 0], [0, 1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- The polynomials of the sector 1. -/
def tab1 : Tab := ⟨[([0, 0, 1, 1], 1), ([0, 1, 0, 1], 1), ([1, 0, 0, 1], 1), ([1, 0, 1, 0], 1),
  ([1, 1, 0, 0], 1)], [([0, 0, 1, 2], 1, 0), ([0, 0, 2, 1], 1, 0), ([0, 1, 0, 2], 1, 0), ([0, 1,
  1, 1], 2, 1), ([0, 2, 0, 1], 1, 0), ([1, 0, 0, 2], 1, 0), ([1, 0, 1, 1], 2, 0), ([1, 0, 2, 0],
  1, 0), ([1, 1, 0, 1], 2, 1), ([1, 1, 1, 0], 2, 1), ([1, 2, 0, 0], 1, 0)]⟩

/-- The rows of the sector 1. -/
def rows1 : List (List ℤ) := [[-1, -1, -1, -1, 3], [-1, 0, 0, 0, 1], [0, 0, 1, 0, 0], [0, 1, 0, 0,
  0], [1, 0, 0, 0, 0], [1, 0, 0, 1, -1], [1, 1, 1, 0, -1], [1, 1, 1, 1, -2], [0, 0, 0, 1, 0]]

/-- The completeness of the rows of the sector 1. -/
def cone1 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 2,
  1], [1, 0, 2, 0, 1], [1, 2, 0, 0, 1]]), ([1, 0, 0, 1, -1], [[0, 0, 0, 1, 1], [0, 0, 2, 1, 1],
  [0, 2, 0, 1, 1]]), ([1, 1, 1, 0, -1], [[0, 0, 1, 1, 1], [0, 0, 1, 2, 1], [0, 1, 0, 1, 1], [0, 1,
  0, 2, 1]]), ([1, 1, 1, 1, -2], [[1, 0, 0, 1, 1], [1, 0, 1, 0, 1], [1, 1, 0, 0, 1]])]

/-- The sector 1, the lines of the words 00113, 00131, 00311 and 03011, has common rows for all
positive values of the parameter. -/
theorem fams1 : prob.Fams 1 :=
  Prob.fams_of_ok (τ := tab1) (U := rows1) (w := [9, 10, 10, 14])
    (h := 16) (C := cone1) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- The polynomials of the sector 2. -/
def tab2 : Tab := ⟨[([0, 0, 1, 0, 1], 1), ([0, 0, 1, 1, 0], 1), ([0, 1, 0, 0, 1], 1), ([0, 1, 0,
  1, 0], 1), ([1, 0, 0, 0, 1], 1), ([1, 0, 0, 1, 0], 1), ([1, 0, 1, 0, 0], 1), ([1, 1, 0, 0, 0],
  1)], [([0, 0, 1, 0, 2], 1, 0), ([0, 0, 1, 1, 1], 2, 1), ([0, 0, 1, 2, 0], 1, 0), ([0, 0, 2, 0,
  1], 1, 0), ([0, 0, 2, 1, 0], 1, 0), ([0, 1, 0, 0, 2], 1, 0), ([0, 1, 0, 1, 1], 2, 1), ([0, 1, 0,
  2, 0], 1, 0), ([0, 1, 1, 0, 1], 2, 1), ([0, 1, 1, 1, 0], 2, 1), ([0, 2, 0, 0, 1], 1, 0), ([0, 2,
  0, 1, 0], 1, 0), ([1, 0, 0, 0, 2], 1, 0), ([1, 0, 0, 1, 1], 2, 1), ([1, 0, 0, 2, 0], 1, 0), ([1,
  0, 1, 0, 1], 2, 1), ([1, 0, 1, 1, 0], 2, 0), ([1, 0, 2, 0, 0], 1, 0), ([1, 1, 0, 0, 1], 2, 0),
  ([1, 1, 0, 1, 0], 2, 1), ([1, 1, 1, 0, 0], 2, 1), ([1, 2, 0, 0, 0], 1, 0)]⟩

/-- The rows of the sector 2. -/
def rows2 : List (List ℤ) := [[-1, -1, -1, -1, -1, 3], [-1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0],
  [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 1,
  -1], [1, 1, 1, 0, 0, -1], [1, 1, 1, 1, 1, -2]]

/-- The completeness of the rows of the sector 2. -/
def cone2 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 1], [1, 0, 0,
  0, 2, 1], [1, 0, 0, 2, 0, 1], [1, 0, 2, 0, 0, 1], [1, 2, 0, 0, 0, 1]]), ([1, 0, 0, 1, 1, -1],
  [[0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 1], [0, 0, 2, 0, 1, 1], [0, 0, 2, 1, 0, 1], [0, 2, 0, 0, 1,
  1], [0, 2, 0, 1, 0, 1]]), ([1, 1, 1, 0, 0, -1], [[0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 2, 1], [0, 0,
  1, 1, 0, 1], [0, 0, 1, 2, 0, 1], [0, 1, 0, 0, 1, 1], [0, 1, 0, 0, 2, 1], [0, 1, 0, 1, 0, 1], [0,
  1, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, -2], [[1, 0, 0, 0, 1, 1], [1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0,
  1], [1, 1, 0, 0, 0, 1]])]

/-- The sector 2, the lines of the words 01013, 01031, 01301 and 03101, has common rows for all
positive values of the parameter. -/
theorem fams2 : prob.Fams 2 :=
  Prob.fams_of_ok (τ := tab2) (U := rows2) (w := [14, 17, 17, 17, 17])
    (h := 30) (C := cone2) (D := 1)
    (A := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- The polynomials of the sector 3. -/
def tab3 : Tab := ⟨[([0, 0, 1, 1], 1), ([0, 1, 0, 1], 1), ([1, 0, 0, 1], 1), ([1, 0, 1, 0], 1),
  ([1, 1, 0, 0], 1)], [([0, 0, 1, 2], 1, 0), ([0, 0, 2, 1], 1, 0), ([0, 1, 0, 2], 1, 0), ([0, 1,
  1, 1], 2, 1), ([0, 2, 0, 1], 1, 0), ([1, 0, 0, 2], 1, 0), ([1, 0, 1, 1], 2, 1), ([1, 0, 2, 0],
  1, 0), ([1, 1, 0, 1], 2, 0), ([1, 1, 1, 0], 2, 1), ([1, 2, 0, 0], 1, 0)]⟩

/-- The rows of the sector 3. -/
def rows3 : List (List ℤ) := [[-1, -1, -1, -1, 3], [-1, 0, 0, 0, 1], [0, 0, 1, 0, 0], [0, 1, 0, 0,
  0], [1, 0, 0, 0, 0], [1, 0, 0, 1, -1], [1, 1, 1, 0, -1], [1, 1, 1, 1, -2], [0, 0, 0, 1, 0]]

/-- The completeness of the rows of the sector 3. -/
def cone3 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 2,
  1], [1, 0, 2, 0, 1], [1, 2, 0, 0, 1]]), ([1, 0, 0, 1, -1], [[0, 0, 0, 1, 1], [0, 0, 2, 1, 1],
  [0, 2, 0, 1, 1]]), ([1, 1, 1, 0, -1], [[0, 0, 1, 1, 1], [0, 0, 1, 2, 1], [0, 1, 0, 1, 1], [0, 1,
  0, 2, 1]]), ([1, 1, 1, 1, -2], [[1, 0, 0, 1, 1], [1, 0, 1, 0, 1], [1, 1, 0, 0, 1]])]

/-- The sector 3, the lines of the words 01103, 01130, 01310 and 03110, has common rows for all
positive values of the parameter. -/
theorem fams3 : prob.Fams 3 :=
  Prob.fams_of_ok (τ := tab3) (U := rows3) (w := [9, 10, 10, 14])
    (h := 16) (C := cone3) (D := 1)
    (A := [[1, 0, 0, 0], [0, 1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- The polynomials of the sector 4. -/
def tab4 : Tab := ⟨[([1, 1], 1)], [([1, 2], 1, 0), ([2, 1], 1, 0)]⟩

/-- The rows of the sector 4. -/
def rows4 : List (List ℤ) := [[-1, -1, 3], [0, 1, -1], [1, 0, -1], [1, 0, 0], [0, 1, 0]]

/-- The completeness of the rows of the sector 4. -/
def cone4 : List (List ℤ × List (List ℤ)) := [([0, 1, -1], [[0, 1, 1], [2, 1, 1]]), ([1, 0, -1],
  [[1, 1, 1], [1, 2, 1]])]

/-- The sector 4, two tadpoles, has common rows for all positive values of the parameter. -/
theorem fams4 : prob.Fams 4 :=
  Prob.fams_of_ok (τ := tab4) (U := rows4) (w := [4, 4])
    (h := 3) (C := cone4) (D := -1)
    (A := [[0, -1], [-1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- The polynomials of the sector 5. -/
def tab5 : Tab := ⟨[([0, 1, 1], 1), ([1, 0, 1], 1), ([1, 1, 0], 1)], [([0, 1, 2], 1, 0), ([0, 2,
  1], 1, 0), ([1, 0, 2], 1, 0), ([1, 1, 1], 2, 1), ([1, 2, 0], 1, 0)]⟩

/-- The rows of the sector 5. -/
def rows5 : List (List ℤ) := [[-1, -1, -1, 3], [-1, 0, 0, 1], [1, 0, 0, 0], [1, 0, 1, -1], [1, 1,
  0, -1], [1, 1, 1, -2], [0, 1, 0, 0], [0, 0, 1, 0]]

/-- The completeness of the rows of the sector 5. -/
def cone5 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 1], [[1, 0, 0, 1], [1, 0, 2, 1], [1, 2,
  0, 1]]), ([1, 0, 1, -1], [[0, 0, 1, 1], [0, 2, 1, 1]]), ([1, 1, 0, -1], [[0, 1, 1, 1], [0, 1, 2,
  1]]), ([1, 1, 1, -2], [[1, 0, 1, 1], [1, 1, 0, 1]])]

/-- The sector 5, three lines with the external momentum, has common rows for all positive values
of the parameter. -/
theorem fams5 : prob.Fams 5 :=
  Prob.fams_of_ok (τ := tab5) (U := rows5) (w := [5, 8, 8])
    (h := 8) (C := cone5) (D := 1)
    (A := [[1, 0, 0], [0, 1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- The polynomials of the sector 6. -/
def tab6 : Tab := ⟨[([0, 1, 1], 1), ([1, 0, 1], 1)], [([0, 1, 2], 1, 0), ([0, 2, 1], 1, 0), ([1,
  0, 2], 1, 0), ([1, 1, 1], 2, 1), ([2, 0, 1], 1, 0)]⟩

/-- The rows of the sector 6. -/
def rows6 : List (List ℤ) := [[-1, -1, -1, 3], [0, 0, 1, -1], [0, 1, 0, 0], [1, 0, 0, 0], [1, 1,
  0, -1], [0, 0, 1, 0]]

/-- The completeness of the rows of the sector 6. -/
def cone6 : List (List ℤ × List (List ℤ)) := [([0, 0, 1, -1], [[0, 0, 1, 1], [0, 2, 1, 1], [2, 0,
  1, 1]]), ([1, 1, 0, -1], [[0, 1, 1, 1], [0, 1, 2, 1], [1, 0, 1, 1], [1, 0, 2, 1]])]

/-- The sector 6, a bubble and a tadpole, has common rows for all positive values of the
parameter. -/
theorem fams6 : prob.Fams 6 :=
  Prob.fams_of_ok (τ := tab6) (U := rows6) (w := [5, 5, 9])
    (h := 7) (C := cone6) (D := -1)
    (A := [[0, 0, -1], [-1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- The polynomials of the sector 7. -/
def tab7 : Tab := ⟨[([0, 1, 0, 1], 1), ([0, 1, 1, 0], 1), ([1, 0, 0, 1], 1), ([1, 0, 1, 0], 1)],
  [([0, 1, 0, 2], 1, 0), ([0, 1, 1, 1], 2, 1), ([0, 1, 2, 0], 1, 0), ([0, 2, 0, 1], 1, 0), ([0, 2,
  1, 0], 1, 0), ([1, 0, 0, 2], 1, 0), ([1, 0, 1, 1], 2, 1), ([1, 0, 2, 0], 1, 0), ([1, 1, 0, 1],
  2, 1), ([1, 1, 1, 0], 2, 1), ([2, 0, 0, 1], 1, 0), ([2, 0, 1, 0], 1, 0)]⟩

/-- The rows of the sector 7. -/
def rows7 : List (List ℤ) := [[-1, -1, -1, -1, 3], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 1, 1,
  -1], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [1, 1, 0, 0, -1]]

/-- The completeness of the rows of the sector 7. -/
def cone7 : List (List ℤ × List (List ℤ)) := [([0, 0, 1, 1, -1], [[0, 0, 0, 1, 1], [0, 0, 1, 0,
  1], [0, 2, 0, 1, 1], [0, 2, 1, 0, 1], [2, 0, 0, 1, 1], [2, 0, 1, 0, 1]]), ([1, 1, 0, 0, -1],
  [[0, 1, 0, 1, 1], [0, 1, 0, 2, 1], [0, 1, 1, 0, 1], [0, 1, 2, 0, 1], [1, 0, 0, 1, 1], [1, 0, 0,
  2, 1], [1, 0, 1, 0, 1], [1, 0, 2, 0, 1]])]

/-- The sector 7, two bubbles, has common rows for all positive values of the parameter. -/
theorem fams7 : prob.Fams 7 :=
  Prob.fams_of_ok (τ := tab7) (U := rows7) (w := [11, 11, 11, 11])
    (h := 16) (C := cone7) (D := -1)
    (A := [[0, 0, -1, 0], [-1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

theorem same_sectors : Rel.Same prob sectors := by
  constructor <;> decide +kernel

theorem prob_fams : ∀ k < prob.secs.length, prob.Fams k := by
  intro k hk
  have hk' : k < 8 := hk
  interval_cases k
  · exact fams0
  · exact fams1
  · exact fams2
  · exact fams3
  · exact fams4
  · exact fams5
  · exact fams6
  · exact fams7

theorem prob_le (k : ℕ) : (prob.sec k).N + (prob.sec k).M ≤ 9 := by
  by_cases hk : k < 8
  · have h : ∀ k < 8, (prob.sec k).N + (prob.sec k).M ≤ 9 := by decide +kernel
    exact h k hk
  · have h : prob.secs.length = 8 := rfl
    rw [Prob.sec, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

/-- **All labels of the sectors have values.** -/
theorem prob_good {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) : prob.Good d s where
  pos := by have := hd.1; linarith
  irr := Rel.irr_of_mem hd
  nonneg := hs.le
  le := prob_le
  fine := fun k hk => (prob_fams k hk).fine (Rel.irr_of_mem hd) hs

end QED.FourLoop.QuenchedLoop.Num.RelTwo
end
