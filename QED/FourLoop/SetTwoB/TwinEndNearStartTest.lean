/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinEndNearRow
public import QED.FourLoop.SetTwoB.TwinEndNearStart

/-!
# The end point `u = 1`: tests of the start values

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.EndNear
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The size of the start values and the common multiples. -/
theorem start_test : data.testStart rowData start = true := by decide +kernel

/-- The value of the integral. -/
theorem value_test : data.testValue rowData start = true := by decide +kernel

/-- The influence of the errors of the start values. -/
theorem error_test : data.testError rowData start 200 = true := by decide +kernel

end QED.ChainPilot.Twin.Space.EndNear
end
