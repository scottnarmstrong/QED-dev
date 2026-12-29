/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Rat.Init

/-!
# The limit at infinity of the row for `t > 1`

The functions of the path that have a weight at infinity tend to real numbers. `infinityCentres` has
a rational number close to each of them, with an error. `limitValue` is a rational number close to
the limit of the row, and `limitError` bounds the distance. A program has written the numbers. The
module `QED.FourLoop.GroupV.@@NS@@.RowAbove.ToInfinity` proves the bound from the errors of the
limits of the functions.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@.RowAbove

/-- For each function of the path with a weight at infinity its number, a rational number close to
its limit, and the error. -/
def infinityCentres : List (ℕ × ℚ × ℚ) := [
@@centres@@]

/-- The rational number close to the limit of the function `i` of the path. -/
def infinityCentre (i : ℕ) : ℚ := ((infinityCentres.lookup i).getD (0, 0)).1

/-- The error of `infinityCentre i`. -/
def infinityError (i : ℕ) : ℚ := ((infinityCentres.lookup i).getD (0, 0)).2

/-- A rational number close to the limit at infinity of the row for `t > 1`. -/
def limitValue : ℚ :=
@@limit@@

/-- The error of `limitValue`. -/
def limitError : ℚ := @@limit_error@@

end QED.FourLoop.GroupV.@@NS@@.RowAbove
