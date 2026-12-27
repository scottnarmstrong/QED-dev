/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.FinalEndData
public import QED.FourLoop.SetOneD.Num.InfinityEnd
public import QED.FourLoop.SetOneD.Num.PassageChain
public import QED.Quadrature.RegularEndStart

/-!
# The end `y = 1`: tests of the start vector and of the result

Evaluated by the kernel. The start vector belongs to the last panel, its coordinates have the
stated bounds, and the leading coefficient of the function 29 is `value` up to `10 ^ (-60)`.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Infinity
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check
open QED.Quadrature.RegularEnd.Check.Data (leadQ leadE)

noncomputable section

/-- The error at `y = 255/256`, multiplied by `2 ^ 360`, as in `passage`. -/
def lastError : ℕ := 1647462828938872012965969146150912

/-- The start vector is the value of the last panel. -/
theorem same_values : ∀ j < 30, (nth zero endData.z j).z =
    codeVal 365 1 (Panel10.sol.getD j nil) := by decide +kernel

/-- The errors are those of the last panel. -/
theorem same_errors : ∀ j < 30, nth 0 endData.del j = Panel10.wt.getD j 0 * lastError := by
  decide +kernel

/-- The coordinates of the start vector and their errors. -/
theorem start : data.testStart noRow endData = true := by decide +kernel

/-- The rate of the system is at most `2 ^ (-223)`. -/
theorem rate : 2 ^ 2 * ((data.d : ℚ) / 2 ^ data.tW * 1 * (1 - 1 / 2 ^ data.tG)⁻¹) /
    (data.d - bound data.nD data.eD) ≤ 1 / 2 ^ 223 := by decide +kernel

/-- The change of the coordinates between `y = 255/256` and `y = 1`. -/
theorem change : 3 * (1 / 2 ^ 223) * (1 / 2 ^ endData.tB + 1 / 2 ^ endData.tS) / (79 / 8) ≤
    (1 / 2 ^ 496 : ℚ) := by decide +kernel

/-- The value of the integral. -/
def value : ℚ :=
  74649637098952336904808960235473495049490528076803276545282655031989941054 / 10 ^ 75

/-- The equation for the integral: the coefficient of `x ^ 0` in the function 29. -/
def last : ℕ × ℕ × ℕ := (29, data.h, 0)

/-- **The leading coefficient** and its error. -/
theorem lead : |leadQ data leadData endData last - value| +
    leadE data leadData last * (1 / 2 ^ endData.tS + 1 / 2 ^ 496) ≤ 1 / 10 ^ 60 := by
  decide +kernel

end
end QED.FourLoop.QuenchedLoop.Num.Infinity
end
