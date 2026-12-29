/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.SystemShapes
public import QED.FourLoop.GroupV.SetThree.Path.RowFactors
public import QED.FourLoop.GroupV.SetThree.PathEquations
public import QED.FourLoop.GroupV.SetThree.PathFunctions
public import QED.FourLoop.GroupV.Path.MatrixCoefficients

/-!
# The coefficients of the system for the limits, set 3: denominators and bounds

What all tests of the coefficients use: the denominators of the functions of the path, the bound for
the denominators of the limits, and that each coefficient of the differential equations has a place
in the rows.
-/

@[expose] public section

open QED.FourLoop.GroupV.Path QED.Algebra.RatCert.Replay

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The denominators of the functions of the path, one or two. The bits say where it is one. -/
noncomputable def denominator (j : ℕ) : ℕ := Nat.sub 2 (Nat.mod (Nat.shiftRight
  0x37ffdfffffffbfff77fffff3fffffffffffffffffffffeffffffeffffffbfffffbbeff9eff7f3efffffddfbfb2
  j) 2)

/-- `denominator` has the denominators of the functions of the path. -/
theorem denominator_eq : ∀ j : Fin 358, hostDenominator (pathFunction j) = denominator j := by
  decide +kernel

/-- The coefficients of the derivative of the function `i`. -/
noncomputable def lead (i : ℕ) : List ℤ := (pathSystem.tree.get i).e.getD 0 []

/-- The entries of the column `j` of the differential equations. -/
noncomputable def columnEntries (j : ℕ) : List (ℕ × List (List ℤ)) := (pathSystem.tree.get j).ent

/-- The bound for the denominators of the limits. -/
theorem bounds : checkDenominators 796 20873541058560000 RowFactors.factors 20 limitRow = true := by
  decide +kernel

/-- The bounds for the rows of the coefficients, for the smaller point of these tests. -/
theorem coefficientShapes' :
    allBelow 358 (fun i => checkCoefficientShape 438 207 7 38 0 (coefficientRow i)) = true := by
  decide +kernel

/-- Each coefficient of the differential equations has a place in the rows. -/
theorem present : checkAllPresent 358 9 columnEntries coefficientRow = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
