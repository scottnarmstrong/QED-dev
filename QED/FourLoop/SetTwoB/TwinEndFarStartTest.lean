/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinEndFarRowLow
public import QED.FourLoop.SetTwoB.TwinEndFarStart

/-!
# The end point at infinity: tests of the start values

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.EndFar
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The size of the start values and the common multiples. -/
theorem start_test : data.testStart rowLow start = true := by decide +kernel

/-- The value of the integral. -/
theorem value_test : data.testValue rowLow start = true := by decide +kernel

/-- The influence of the errors of the start values. -/
theorem error_test : data.testError rowLow start 195 = true := by decide +kernel

end QED.ChainPilot.Twin.Space.EndFar
end
