/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Solution.Values
public import QED.FourLoop.LoopD.NumD.Solution.Equations
public import QED.FourLoop.LoopD.NumD.Solution.Combinations
public import QED.FourLoop.LoopD.NumD.Solution.Derivs
public import QED.FourLoop.LoopD.NumD.Labels
public import QED.FourLoop.LoopD.NumD.Row.System

/-!
# The comparison of the equations with the stored system

* `funOk`: the function `j` is a single label, and its column has this label;
* `rowTest`: the equation `i` has the stored coefficients.
-/

@[expose] public section

namespace QED.FourLoop.LoopD.NumD.Solution

open QED.FourLoop.LoopB.Passage

/-- The test of the column of the function `j`. The sum of labels has no column. -/
noncomputable def funOk (j : ℕ) : Bool :=
  and (!Nat.beq j 298) (sameLab System.label NumD.label (T.back (D.col j)) j)

/-- The test that the coefficients `e` and `s` are those of the stored equation `i`. -/
noncomputable def coefTest (i : ℕ) (e : List ℤ) (s : Form) : Bool :=
  if h : i < N then and (decide (e = Row.eqLead ⟨i, h⟩))
    (matchCols D.col funOk (extend (Row.eqCoef ⟨i, h⟩)) N s.reverse) else false

/-- The test of the equation `i`. -/
noncomputable def rowTest (i : ℕ) : Bool :=
  and (Nat.beq (D.eq i).c (Nat.add 1418 i)) (coefTest i (D.eq i).a (D.eq i).s)

end QED.FourLoop.LoopD.NumD.Solution
