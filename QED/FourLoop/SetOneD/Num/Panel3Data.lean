/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel3Sol1
public import QED.FourLoop.SetOneD.Num.Panel3Sol2
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[1/4, 1/2]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel3

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [44457318, 124522655, 969212478, 74639, 549758, 10359371, 7760, 16, 352261, 144305, 499693,
    149105, 457627, 182685, 11884, 754, 90904, 11351, 32430, 16, 16, 772419, 2557080, 134093,
    2274064, 3114299, 443138, 4982558, 1181355, 43141057]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 105 0x100000000000000000 12 4 32 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 105 0x100000000000000000 31 12 4 32 systemNum
    [103, 103, 105, 103, 103, 103, 103, 1, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103,
      1, 1, 103, 103, 103, 103, 103, 103, 103, 103, 103]

end QED.FourLoop.QuenchedLoop.Num.Panel3

end
