/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel1Sol1
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[1/16, 1/8]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel1

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [4682382, 16826422, 57884669, 4638, 24061, 790330, 34, 16, 21042, 8348, 29971, 8708, 25991,
    10107, 159, 44, 5276, 640, 1856, 16, 16, 48474, 151730, 8323, 131404, 101229, 39005, 301797,
    41109, 3191479]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 170 0x100000000000000000 12 4 128 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 170 0x100000000000000000 31 12 4 128 systemNum
    [164, 164, 169, 164, 164, 164, 163, 1, 164, 164, 164, 163, 163, 164, 164, 164, 163, 164, 164,
      1, 1, 163, 164, 163, 164, 164, 164, 164, 163, 164]

end QED.FourLoop.QuenchedLoop.Num.Panel1

end
