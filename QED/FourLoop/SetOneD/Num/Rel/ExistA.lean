/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Pole
public import QED.FourLoop.SetOneD.Num.Rel.Sectors

/-!
# The labels of the sectors have values

The two polynomials of a sector, the rows of its facets and the proof that they are complete, for
the sectors 0, 1, 3, 4, 5, 10, 14, 23.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num.Rel

variable {d t : ℝ}

/-- The polynomials of the sector 0. -/
def tab0 : Tab := ⟨[([1, 1, 1], 1)], [([1, 1, 2], 1, 0), ([1, 2, 1], 1, 0), ([2, 1, 1], 1, 0)]⟩

/-- The rows of the sector 0. -/
def rows0 : List (List ℤ) := [[-1, -1, -1, 4], [0, 0, 1, -1], [0, 1, 0, -1], [1, 0, 0, -1], [1, 0,
  0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]

/-- The completeness of the rows of the sector 0. -/
def cone0 : List (List ℤ × List (List ℤ)) := [([0, 0, 1, -1], [[0, 0, 1, 1], [0, 3, 1, 1], [3, 0,
  1, 1]]), ([0, 1, 0, -1], [[0, 1, 1, 1], [0, 1, 3, 1], [2, 1, 1, 1]]), ([1, 0, 0, -1], [[1, 1, 1,
  1], [1, 1, 2, 1], [1, 2, 1, 1]])]

/-- The sector 0 has common rows for all positive values of the parameter. -/
theorem famsOn0 :
    prob.FamsOn 0 ((tab0.polyU ++ tab0.polyΦ).map Prod.fst) rows0 :=
  Prob.famsOn_of_ok (τ := tab0) (U := rows0) (w := [5, 5, 5])
    (h := 4) (C := cone0) (D := -1)
    (A := [[0, 0, -1], [0, -1, 0], [-1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams0 : prob.Fams 0 := famsOn0.fams

/-- Every label of the sector 0 has a value. -/
theorem fine0 (hd : Irr d) (ht : 0 < t) : prob.Fine d t 0 := fams0.fine hd ht

/-- The polynomials of the sector 1. -/
def tab1 : Tab := ⟨[([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1)],
  [([0, 1, 1, 2], 1, 0), ([0, 1, 2, 1], 1, 0), ([1, 0, 1, 2], 1, 0), ([1, 0, 2, 1], 1, 0), ([1, 1,
  0, 2], 1, 0), ([1, 1, 1, 1], 2, 1), ([1, 1, 2, 0], 1, 0)]⟩

/-- The rows of the sector 1. -/
def rows1 : List (List ℤ) := [[-1, -1, -1, -1, 4], [-1, 0, 0, 0, 1], [0, -1, 0, 0, 1], [1, 1, 0,
  0, -1], [1, 1, 0, 1, -2], [1, 1, 1, 0, -2], [1, 1, 1, 1, -3], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]

/-- The completeness of the rows of the sector 1. -/
def cone1 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 3,
  1], [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1, 1, 0, 0, -1], [[0, 1, 0, 0, 1], [0, 1, 0, 3, 1],
  [0, 1, 3, 0, 1]]), ([0, -1, 0, 0, 1], [[1, 1, 0, 0, 1], [1, 1, 0, 2, 1], [1, 1, 2, 0, 1]]), ([1,
  1, 0, 1, -2], [[0, 1, 0, 1, 1], [0, 1, 2, 1, 1], [1, 0, 0, 1, 1], [1, 0, 2, 1, 1]]), ([1, 1, 1,
  0, -2], [[0, 1, 1, 1, 1], [0, 1, 1, 2, 1], [1, 0, 1, 1, 1], [1, 0, 1, 2, 1]]), ([1, 1, 1, 1,
  -3], [[1, 1, 0, 1, 1], [1, 1, 1, 0, 1]])]

/-- The sector 1 has common rows for all positive values of the parameter. -/
theorem famsOn1 :
    prob.FamsOn 1 ((tab1.polyU ++ tab1.polyΦ).map Prod.fst) rows1 :=
  Prob.famsOn_of_ok (τ := tab1) (U := rows1) (w := [8, 8, 12, 12])
    (h := 11) (C := cone1) (D := -1)
    (A := [[0, -1, 0, 0], [-1, 0, 0, 0], [0, 0, -1, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams1 : prob.Fams 1 := famsOn1.fams

/-- Every label of the sector 1 has a value. -/
theorem fine1 (hd : Irr d) (ht : 0 < t) : prob.Fine d t 1 := fams1.fine hd ht

/-- The polynomials of the sector 3. -/
def tab3 : Tab := ⟨[([0, 1, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1)], [([0, 1, 1, 2], 1,
  0), ([0, 1, 2, 1], 1, 0), ([0, 2, 1, 1], 1, 0), ([1, 1, 0, 2], 1, 0), ([1, 1, 1, 1], 2, 1), ([1,
  1, 2, 0], 1, 0), ([1, 2, 0, 1], 1, 0), ([1, 2, 1, 0], 1, 0)]⟩

/-- The rows of the sector 3. -/
def rows3 : List (List ℤ) := [[-1, -1, -1, -1, 4], [-1, 0, 0, 0, 1], [0, 1, 0, 0, -1], [1, 0, 0,
  0, 0], [1, 0, 0, 1, -1], [1, 0, 1, 0, -1], [1, 0, 1, 1, -2], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0]]

/-- The completeness of the rows of the sector 3. -/
def cone3 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 3,
  1], [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1, 0, 0, 1, -1], [[0, 0, 0, 1, 1], [0, 0, 3, 1, 1],
  [0, 3, 0, 1, 1]]), ([1, 0, 1, 0, -1], [[0, 0, 1, 1, 1], [0, 0, 1, 3, 1], [0, 2, 1, 1, 1]]), ([1,
  0, 1, 1, -2], [[1, 0, 0, 1, 1], [1, 0, 1, 0, 1], [1, 2, 0, 1, 1], [1, 2, 1, 0, 1]]), ([0, 1, 0,
  0, -1], [[0, 1, 1, 1, 1], [0, 1, 1, 2, 1], [0, 1, 2, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 2, 1],
  [1, 1, 1, 0, 1], [1, 1, 2, 0, 1]])]

/-- The sector 3 has common rows for all positive values of the parameter. -/
theorem famsOn3 :
    prob.FamsOn 3 ((tab3.polyU ++ tab3.polyΦ).map Prod.fst) rows3 :=
  Prob.famsOn_of_ok (τ := tab3) (U := rows3) (w := [7, 14, 10, 10])
    (h := 11) (C := cone3) (D := -1)
    (A := [[-1, 0, 0, 0], [0, 0, -1, 0], [0, -1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams3 : prob.Fams 3 := famsOn3.fams

/-- Every label of the sector 3 has a value. -/
theorem fine3 (hd : Irr d) (ht : 0 < t) : prob.Fine d t 3 := fams3.fine hd ht

/-- The polynomials of the sector 4. -/
def tab4 : Tab := ⟨[([0, 1, 1, 1], 1), ([1, 1, 0, 1], 1), ([1, 1, 1, 0], 1)], [([0, 1, 1, 2], 1,
  0), ([0, 1, 2, 1], 1, 0), ([0, 2, 1, 1], 1, 0), ([1, 1, 0, 2], 1, 0), ([1, 1, 1, 1], 2, 0), ([1,
  1, 2, 0], 1, 0), ([1, 2, 0, 1], 1, 0), ([1, 2, 1, 0], 1, 0)]⟩

/-- The rows of the sector 4. -/
def rows4 : List (List ℤ) := [[-1, -1, -1, -1, 4], [-1, 0, 0, 0, 1], [0, 1, 0, 0, -1], [1, 0, 0,
  0, 0], [1, 0, 0, 1, -1], [1, 0, 1, 0, -1], [1, 0, 1, 1, -2], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0]]

/-- The completeness of the rows of the sector 4. -/
def cone4 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 1], [[1, 0, 0, 0, 1], [1, 0, 0, 3,
  1], [1, 0, 3, 0, 1], [1, 3, 0, 0, 1]]), ([1, 0, 0, 1, -1], [[0, 0, 0, 1, 1], [0, 0, 3, 1, 1],
  [0, 3, 0, 1, 1]]), ([1, 0, 1, 0, -1], [[0, 0, 1, 1, 1], [0, 0, 1, 3, 1], [0, 2, 1, 1, 1]]), ([1,
  0, 1, 1, -2], [[1, 0, 0, 1, 1], [1, 0, 1, 0, 1], [1, 2, 0, 1, 1], [1, 2, 1, 0, 1]]), ([0, 1, 0,
  0, -1], [[0, 1, 1, 1, 1], [0, 1, 1, 2, 1], [0, 1, 2, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 2, 1],
  [1, 1, 1, 0, 1], [1, 1, 2, 0, 1]])]

/-- The sector 4 has common rows for all positive values of the parameter. -/
theorem famsOn4 :
    prob.FamsOn 4 ((tab4.polyU ++ tab4.polyΦ).map Prod.fst) rows4 :=
  Prob.famsOn_of_ok (τ := tab4) (U := rows4) (w := [7, 14, 10, 10])
    (h := 11) (C := cone4) (D := -1)
    (A := [[-1, 0, 0, 0], [0, 0, -1, 0], [0, -1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams4 : prob.Fams 4 := famsOn4.fams

/-- Every label of the sector 4 has a value. -/
theorem fine4 (hd : Irr d) (ht : 0 < t) : prob.Fine d t 4 := fams4.fine hd ht

/-- The polynomials of the sector 5. -/
def tab5 : Tab := ⟨[([0, 1, 1, 1], 1), ([1, 0, 1, 1], 1)], [([0, 1, 1, 2], 1, 0), ([0, 1, 2, 1],
  1, 0), ([0, 2, 1, 1], 1, 0), ([1, 0, 1, 2], 1, 0), ([1, 0, 2, 1], 1, 0), ([1, 1, 1, 1], 2, 1),
  ([2, 0, 1, 1], 1, 0)]⟩

/-- The rows of the sector 5. -/
def rows5 : List (List ℤ) := [[-1, -1, -1, -1, 4], [0, 0, 0, 1, -1], [0, 0, 1, 0, -1], [0, 1, 0,
  0, 0], [1, 0, 0, 0, 0], [1, 1, 0, 0, -1], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]

/-- The completeness of the rows of the sector 5. -/
def cone5 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 1, -1], [[0, 0, 0, 1, 1], [0, 0, 3, 1,
  1], [0, 3, 0, 1, 1], [3, 0, 0, 1, 1]]), ([0, 0, 1, 0, -1], [[0, 0, 1, 1, 1], [0, 0, 1, 3, 1],
  [0, 2, 1, 1, 1], [2, 0, 1, 1, 1]]), ([1, 1, 0, 0, -1], [[0, 1, 1, 1, 1], [0, 1, 1, 2, 1], [0, 1,
  2, 1, 1], [1, 0, 1, 1, 1], [1, 0, 1, 2, 1], [1, 0, 2, 1, 1]])]

/-- The sector 5 has common rows for all positive values of the parameter. -/
theorem famsOn5 :
    prob.FamsOn 5 ((tab5.polyU ++ tab5.polyΦ).map Prod.fst) rows5 :=
  Prob.famsOn_of_ok (τ := tab5) (U := rows5) (w := [6, 6, 11, 11])
    (h := 9) (C := cone5) (D := -1)
    (A := [[0, 0, 0, -1], [0, 0, -1, 0], [-1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams5 : prob.Fams 5 := famsOn5.fams

/-- Every label of the sector 5 has a value. -/
theorem fine5 (hd : Irr d) (ht : 0 < t) : prob.Fine d t 5 := fams5.fine hd ht

/-- The polynomials of the sector 10. -/
def tab10 : Tab := ⟨[([0, 0, 1, 1, 1], 1), ([0, 1, 1, 0, 1], 1), ([0, 1, 1, 1, 0], 1), ([1, 0, 0,
  1, 1], 1), ([1, 0, 1, 0, 1], 1), ([1, 1, 0, 0, 1], 1), ([1, 1, 0, 1, 0], 1), ([1, 1, 1, 0, 0],
  1)], [([0, 0, 1, 1, 2], 1, 0), ([0, 0, 1, 2, 1], 1, 0), ([0, 0, 2, 1, 1], 1, 0), ([0, 1, 1, 0,
  2], 1, 0), ([0, 1, 1, 1, 1], 2, 0), ([0, 1, 1, 2, 0], 1, 0), ([0, 1, 2, 0, 1], 1, 0), ([0, 1, 2,
  1, 0], 1, 0), ([1, 0, 0, 1, 2], 1, 0), ([1, 0, 0, 2, 1], 1, 0), ([1, 0, 1, 0, 2], 1, 0), ([1, 0,
  1, 1, 1], 2, 1), ([1, 0, 2, 0, 1], 1, 0), ([1, 1, 0, 0, 2], 1, 0), ([1, 1, 0, 1, 1], 2, 0), ([1,
  1, 0, 2, 0], 1, 0), ([1, 1, 1, 0, 1], 2, 1), ([1, 1, 1, 1, 0], 2, 1), ([1, 1, 2, 0, 0], 1, 0)]⟩

/-- The rows of the sector 10. -/
def rows10 : List (List ℤ) := [[-1, -1, -1, -1, -1, 4], [-1, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 1, -1], [1, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0,
  -1], [1, 1, 0, 1, 0, -1], [1, 1, 0, 1, 1, -2], [1, 1, 1, 1, 0, -2], [1, 1, 1, 1, 1, -3], [0, 0,
  1, 0, 0, 0], [0, 0, 0, 0, 1, 0]]

/-- The completeness of the rows of the sector 10. -/
def cone10 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 1], [1, 0,
  0, 0, 3, 1], [1, 0, 0, 3, 0, 1], [1, 0, 3, 0, 0, 1], [1, 3, 0, 0, 0, 1]]), ([1, 0, 1, 0, 0, -1],
  [[0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0, 0, 1]]), ([1, 1, 0, 1,
  0, -1], [[0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 2, 1], [0, 0, 3, 1, 0, 1], [0, 1, 1, 0, 0, 1], [0, 1,
  1, 0, 2, 1], [0, 1, 3, 0, 0, 1]]), ([1, 1, 1, 1, 0, -2], [[1, 0, 0, 1, 0, 1], [1, 0, 0, 1, 2,
  1], [1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 1], [1, 1, 0, 0, 0, 1], [1, 1, 0, 0, 2, 1]]), ([0, -1,
  0, 0, 0, 1], [[0, 1, 1, 2, 0, 1], [1, 1, 0, 2, 0, 1], [1, 1, 2, 0, 0, 1]]), ([0, 1, 0, 0, 1,
  -1], [[0, 0, 1, 1, 1, 1], [0, 0, 1, 2, 1, 1], [0, 0, 2, 1, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0,
  2, 1, 1], [1, 0, 1, 0, 1, 1], [1, 0, 2, 0, 1, 1]]), ([1, 1, 0, 1, 1, -2], [[0, 1, 1, 0, 1, 1],
  [0, 1, 1, 1, 0, 1], [0, 1, 2, 0, 1, 1], [0, 1, 2, 1, 0, 1]]), ([1, 1, 1, 1, 1, -3], [[1, 1, 0,
  0, 1, 1], [1, 1, 0, 1, 0, 1], [1, 1, 1, 0, 0, 1]])]

/-- The sector 10 has common rows for all positive values of the parameter. -/
theorem famsOn10 :
    prob.FamsOn 10 ((tab10.polyU ++ tab10.polyΦ).map Prod.fst) rows10 :=
  Prob.famsOn_of_ok (τ := tab10) (U := rows10) (w := [16, 16, 24, 20, 24])
    (h := 27) (C := cone10) (D := -1)
    (A := [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams10 : prob.Fams 10 := famsOn10.fams

/-- Every label of the sector 10 has a value. -/
theorem fine10 (hd : Irr d) (ht : 0 < t) : prob.Fine d t 10 := fams10.fine hd ht

/-- The polynomials of the sector 14. -/
def tab14 : Tab := ⟨[([0, 0, 1, 1, 1], 1), ([0, 1, 0, 1, 1], 1), ([1, 0, 0, 1, 1], 1), ([1, 0, 1,
  1, 0], 1), ([1, 1, 0, 1, 0], 1)], [([0, 0, 1, 1, 2], 1, 0), ([0, 0, 1, 2, 1], 1, 0), ([0, 0, 2,
  1, 1], 1, 0), ([0, 1, 0, 1, 2], 1, 0), ([0, 1, 0, 2, 1], 1, 0), ([0, 1, 1, 1, 1], 2, 1), ([0, 2,
  0, 1, 1], 1, 0), ([1, 0, 0, 1, 2], 1, 0), ([1, 0, 0, 2, 1], 1, 0), ([1, 0, 1, 1, 1], 2, 0), ([1,
  0, 1, 2, 0], 1, 0), ([1, 0, 2, 1, 0], 1, 0), ([1, 1, 0, 1, 1], 2, 1), ([1, 1, 0, 2, 0], 1, 0),
  ([1, 1, 1, 1, 0], 2, 1), ([1, 2, 0, 1, 0], 1, 0)]⟩

/-- The rows of the sector 14. -/
def rows14 : List (List ℤ) := [[-1, -1, -1, -1, -1, 4], [-1, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, -1],
  [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, -1], [1, 1, 1, 0, 0,
  -1], [1, 1, 1, 0, 1, -2], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]

/-- The completeness of the rows of the sector 14. -/
def cone14 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 1], [1, 0,
  0, 0, 3, 1], [1, 0, 0, 3, 0, 1], [1, 0, 3, 0, 0, 1], [1, 3, 0, 0, 0, 1]]), ([1, 0, 0, 0, 1, -1],
  [[0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 1, 1], [0, 0, 3, 0, 1, 1], [0, 3, 0, 0, 1, 1]]), ([1, 1, 1, 0,
  0, -1], [[0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 3, 1], [0, 0, 1, 2, 1, 1], [0, 1, 0, 0, 1, 1], [0, 1,
  0, 0, 3, 1], [0, 1, 0, 2, 1, 1]]), ([1, 1, 1, 0, 1, -2], [[1, 0, 0, 0, 1, 1], [1, 0, 0, 2, 1,
  1], [1, 0, 1, 0, 0, 1], [1, 0, 1, 2, 0, 1], [1, 1, 0, 0, 0, 1], [1, 1, 0, 2, 0, 1]]), ([0, 0, 0,
  1, 0, -1], [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 2, 1], [0, 0, 2, 1, 1, 1], [0, 1, 0, 1, 1, 1], [0,
  1, 0, 1, 2, 1], [0, 2, 0, 1, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 1, 0, 1],
  [1, 0, 2, 1, 0, 1], [1, 1, 0, 1, 0, 1], [1, 2, 0, 1, 0, 1]])]

/-- The sector 14 has common rows for all positive values of the parameter. -/
theorem famsOn14 :
    prob.FamsOn 14 ((tab14.polyU ++ tab14.polyΦ).map Prod.fst) rows14 :=
  Prob.famsOn_of_ok (τ := tab14) (U := rows14) (w := [12, 12, 12, 26, 17])
    (h := 21) (C := cone14) (D := -1)
    (A := [[-1, 0, 0, 0, 0], [0, 0, 0, -1, 0], [0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams14 : prob.Fams 14 := famsOn14.fams

/-- Every label of the sector 14 has a value. -/
theorem fine14 (hd : Irr d) (ht : 0 < t) : prob.Fine d t 14 := fams14.fine hd ht

/-- The polynomials of the sector 23. -/
def tab23 : Tab := ⟨[([0, 0, 0, 1, 1, 1], 1), ([0, 0, 1, 0, 1, 1], 1), ([0, 1, 0, 0, 1, 1], 1),
  ([0, 1, 0, 1, 1, 0], 1), ([0, 1, 1, 0, 1, 0], 1), ([1, 0, 0, 0, 1, 1], 1), ([1, 0, 0, 1, 0, 1],
  1), ([1, 0, 1, 0, 0, 1], 1), ([1, 1, 0, 0, 0, 1], 1), ([1, 1, 0, 0, 1, 0], 1), ([1, 1, 0, 1, 0,
  0], 1), ([1, 1, 1, 0, 0, 0], 1)], [([0, 0, 0, 1, 1, 2], 1, 0), ([0, 0, 0, 1, 2, 1], 1, 0), ([0,
  0, 0, 2, 1, 1], 1, 0), ([0, 0, 1, 0, 1, 2], 1, 0), ([0, 0, 1, 0, 2, 1], 1, 0), ([0, 0, 1, 1, 1,
  1], 2, 1), ([0, 0, 2, 0, 1, 1], 1, 0), ([0, 1, 0, 0, 1, 2], 1, 0), ([0, 1, 0, 0, 2, 1], 1, 0),
  ([0, 1, 0, 1, 1, 1], 2, 1), ([0, 1, 0, 1, 2, 0], 1, 0), ([0, 1, 0, 2, 1, 0], 1, 0), ([0, 1, 1,
  0, 1, 1], 2, 0), ([0, 1, 1, 0, 2, 0], 1, 0), ([0, 1, 1, 1, 1, 0], 2, 1), ([0, 1, 2, 0, 1, 0], 1,
  0), ([1, 0, 0, 0, 1, 2], 1, 0), ([1, 0, 0, 0, 2, 1], 1, 0), ([1, 0, 0, 1, 0, 2], 1, 0), ([1, 0,
  0, 1, 1, 1], 2, 0), ([1, 0, 0, 2, 0, 1], 1, 0), ([1, 0, 1, 0, 0, 2], 1, 0), ([1, 0, 1, 0, 1, 1],
  2, 1), ([1, 0, 1, 1, 0, 1], 2, 1), ([1, 0, 2, 0, 0, 1], 1, 0), ([1, 1, 0, 0, 0, 2], 1, 0), ([1,
  1, 0, 0, 1, 1], 2, 1), ([1, 1, 0, 0, 2, 0], 1, 0), ([1, 1, 0, 1, 0, 1], 2, 1), ([1, 1, 0, 1, 1,
  0], 2, 0), ([1, 1, 0, 2, 0, 0], 1, 0), ([1, 1, 1, 0, 0, 1], 2, 0), ([1, 1, 1, 0, 1, 0], 2, 1),
  ([1, 1, 1, 1, 0, 0], 2, 1), ([1, 1, 2, 0, 0, 0], 1, 0)]⟩

/-- The rows of the sector 23. -/
def rows23 : List (List ℤ) := [[-1, -1, -1, -1, -1, -1, 4], [-1, 0, 0, 0, 0, 0, 1], [0, -1, 0, 0,
  0, 0, 1], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0,
  1, -1], [1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, -1], [1, 1, 1, 1, 0, 0, -1], [1, 1, 1, 1, 0,
  1, -2], [1, 1, 1, 1, 1, 0, -2], [1, 1, 1, 1, 1, 1, -3], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0,
  1, 0]]

/-- The completeness of the rows of the sector 23. -/
def cone23 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 3, 0, 1], [1, 0, 0, 3, 0, 0, 1], [1, 0, 3, 0, 0, 0, 1], [1,
  3, 0, 0, 0, 0, 1]]), ([1, 0, 0, 0, 1, 0, -1], [[0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 3, 1], [0,
  0, 0, 3, 1, 0, 1], [0, 0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 1]]), ([1, 1, 1, 1, 0, 0, -1], [[0,
  0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 3, 0, 1], [0, 0, 1, 0, 1, 0, 1], [0, 0,
  1, 0, 1, 2, 1], [0, 0, 1, 0, 3, 0, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0,
  0, 3, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2], [[1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0,
  1, 0, 0, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 0, 2, 1], [1, 1, 0, 0,
  0, 0, 1], [1, 1, 0, 0, 0, 2, 1]]), ([0, -1, 0, 0, 0, 0, 1], [[0, 1, 0, 2, 1, 0, 1], [0, 1, 2, 0,
  1, 0, 1], [1, 1, 0, 0, 2, 0, 1], [1, 1, 0, 2, 0, 0, 1], [1, 1, 2, 0, 0, 0, 1]]), ([0, 1, 0, 0,
  0, 1, -1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 0, 1,
  1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 0, 2, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 1,
  1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 2, 0, 1, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 2, 0, 0, 1,
  1]]), ([1, 1, 1, 1, 0, 1, -2], [[0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 1, 1, 0,
  1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 1,
  -3], [[1, 1, 0, 0, 0, 1, 1], [1, 1, 0, 0, 1, 0, 1], [1, 1, 0, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0,
  1]])]

/-- The sector 23 has common rows for all positive values of the parameter. -/
theorem famsOn23 :
    prob.FamsOn 23 ((tab23.polyU ++ tab23.polyΦ).map Prod.fst) rows23 :=
  Prob.famsOn_of_ok (τ := tab23) (U := rows23) (w := [26, 26, 24, 24, 38, 38])
    (h := 47) (C := cone23) (D := -1)
    (A := [[0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun _ ht => prob_sq ▸ ht.le

/-- Families for all positive values of the parameter, with values for all labels. -/
theorem fams23 : prob.Fams 23 := famsOn23.fams

/-- Every label of the sector 23 has a value. -/
theorem fine23 (hd : Irr d) (ht : 0 < t) : prob.Fine d t 23 := fams23.fine hd ht

end QED.FourLoop.QuenchedLoop.Num.Rel
