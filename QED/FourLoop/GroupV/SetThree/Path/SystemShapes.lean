/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.Path.Limits
public import QED.FourLoop.GroupV.SetThree.Path.SystemRows
public import QED.FourLoop.GroupV.Path.MatrixTest

/-!
# The shape of the rows of the system for the limits, set 3

The bounds for the digits of the limits and of the coefficients, which every test of the system uses.
-/

@[expose] public section

open QED.FourLoop.GroupV.Path QED.Algebra.RatCert.Replay

namespace QED.FourLoop.GroupV.SetThree.Path.System

/-- The numerators of the limits. -/
noncomputable def limitRow (i : ℕ) : LimitRow := (Limits.rows i).Y

/-- The bounds for the rows of the limits. -/
theorem limitShapes : allBelow 796 (fun j => checkShape 323 7 9 128 227 (limitRow j)) = true := by
  decide +kernel

/-- The bounds for the rows of the coefficients. -/
theorem coefficientShapes :
    allBelow 358 (fun i => checkCoefficientShape 438 323 7 38 227 (coefficientRow i)) = true := by
  decide +kernel

end QED.FourLoop.GroupV.SetThree.Path.System

end
