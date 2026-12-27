/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel2Sol1
public import QED.FourLoop.SetOneD.Num.Panel2Sol2
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[1/8, 1/4]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel2

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [16353330, 53350396, 201719103, 18428, 101605, 2967310, 296, 16, 86797, 33467, 121844, 34279,
    110493, 41432, 732, 85, 20777, 2496, 7323, 16, 16, 194207, 629017, 33043, 547888, 459098,
    132223, 1207435, 176244, 13156019]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 138 0x100000000000000000 12 4 64 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 138 0x100000000000000000 31 12 4 64 systemNum
    [133, 133, 138, 133, 133, 133, 133, 1, 133, 134, 133, 134, 133, 133, 133, 133, 133, 133, 133,
      1, 1, 133, 134, 133, 133, 133, 133, 134, 133, 133]

end QED.FourLoop.QuenchedLoop.Num.Panel2

end
