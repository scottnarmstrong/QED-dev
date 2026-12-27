/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinEndFarRow

/-!
# The end point at infinity: the rows with a remainder of lower order

`rowData` splits the rows of the integrand at the order 17, the approximate inverse of the system
has the order 14. The theorem on the value of the integral needs an order of the rows that is at
most the order of the system. `rowLow` is the same data split at the order 14, with 65 instead of
62 coefficients in the bound of the remainder.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.EndFar
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The rows of the integrand, split at the order 14. -/
noncomputable def rowLow : RowData := { rowData with g := 14, nE := 65 }

/-- The rows of the integrand. -/
theorem four_low : Data.block (data.testFour rowLow) 0 4 0 54 = true := by decide +kernel

/-- The constants of the rows. -/
theorem norm_low : data.testNorm rowLow = true := by decide +kernel

end QED.ChainPilot.Twin.Space.EndFar
end
