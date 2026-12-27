/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel0Sol1
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[1/32, 1/16]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel0

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [254368, 1013577, 5359750, 411, 2035, 64409, 16, 16, 1537, 727, 2357, 848, 1732, 816, 50, 27,
    517, 77, 188, 16, 16, 3781, 10721, 727, 9237, 7878, 3694, 21664, 3523, 135984]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 201 0x100000000000000000 12 4 256 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 201 0x100000000000000000 31 12 4 256 systemNum
    [194, 194, 200, 194, 194, 194, 194, 1, 194, 194, 193, 194, 194, 194, 194, 193, 194, 194, 194,
      1, 1, 194, 194, 193, 194, 194, 194, 194, 194, 194]

end QED.FourLoop.QuenchedLoop.Num.Panel0

end
