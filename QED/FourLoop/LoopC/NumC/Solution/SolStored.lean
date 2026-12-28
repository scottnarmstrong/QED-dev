/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Solution.SolAll
public import QED.FourLoop.LoopC.NumC.Long.Names
public import QED.FourLoop.LoopB.LabelStored

/-!
# The equations are the stored ones

* `rows_ok`: **the stored equations hold at `d = 4`**, outside a finite set of values of `x`.
-/

@[expose] public section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage
open QED.FourLoop.LoopB.Families

namespace QED.FourLoop.LoopC.NumC.Solution

variable {bad : Finset ℝ}

/-- The points `x` that are left out: the zeros of the denominators and determinants of the
solution and of the factors of the rows, and of the leading polynomials of the certificates. -/
noncomputable def badPts : Finset ℝ :=
  sol.badSet rowTab 223 ∪ (headsBad QED.FourLoop.LoopC.NumC.System3.heads ∪
    headsBad QED.FourLoop.LoopC.NumC.System8.heads)

theorem rows_stored : withCols 1 Long.cs (storedOk K Long.N rows) = true := by
  decide +kernel

/-- **The stored equation holds at `d = 4`** for the functions of the list. -/
theorem rows_ok (hb : badPts ⊆ bad) (i : Fin Long.N)
    (h : (rows.any fun q => Nat.beq q.1 i) = true) :
    (rowForm (K + i) (Long.eqLead i) (Long.eqCoef i)).Vanishes bad value :=
  stored_vanishes rows_stored (rows_vanish hb) h

end QED.FourLoop.LoopC.NumC.Solution
