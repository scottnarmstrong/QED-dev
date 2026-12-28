/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Long.AllRows
public import QED.FourLoop.LoopC.NumC.LongEquations
public import QED.FourLoop.LoopC.NumC.Long.PointValues

/-!
# All equations of the system

The equations of the longer system come from the relations between integrals, and the equations of
the row follow from them and from two values at `x = 1`.

* `badPts`: the points `x` that are left out, a finite set;
* `rows_all`: **the stored equation of every function holds at `d = 4`** outside `badPts`. Only the
  functions of the row and their derivatives occur.
-/

public section

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopC.NumC

variable {bad : Finset ℝ}

/-- The points that are left out: those of the row and those of the equations. -/
noncomputable def badPts : Finset ℝ := by
  classical
  exact Leg.Stored.badSet Long.badList ∪ longBad

/-- **The system at `d = 4`**: the stored equation of every function holds. -/
theorem rows_all (hb : badPts ⊆ bad) (i : Fin N) :
    (rowForm (N + i) (Row.eqLead i) (Row.eqCoef i)).Vanishes bad
      (extVal (fun j => NumberB.one (label j)) N) := by
  classical
  rw [badPts] at hb
  exact Long.rows_of_long (Finset.union_subset_left hb)
    (long_all (Finset.union_subset_right hb)) Long.pointZero i

end QED.FourLoop.LoopC.NumC

end
