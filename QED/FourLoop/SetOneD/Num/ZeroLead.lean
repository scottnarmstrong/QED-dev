/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.ZeroTable

/-!
# The end `y = 0`: tests

Evaluated by the kernel.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Zero
open QED.Quadrature.Residual QED.Quadrature.RegularEnd.Check

/-- The table of the equations. -/
theorem table_rows : all (fun t => data.testTable leadData 1186 table t) 0 30 = true := by
  decide +kernel

/-- The left inverse. -/
theorem product : all (fun i => data.testProduct leadData 1186 2505 table i) 0 30 = true := by
  decide +kernel

end QED.FourLoop.QuenchedLoop.Num.Zero
end
