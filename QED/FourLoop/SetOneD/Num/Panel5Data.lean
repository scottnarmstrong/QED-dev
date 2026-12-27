/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel5Sol1
public import QED.FourLoop.SetOneD.Num.Panel5Sol2
public import QED.FourLoop.SetOneD.Num.Panel5Sol3
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[3/4, 7/8]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel5

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1877024023, 2816748871, 56703350102, 272861, 7854297, 49439589, 378398, 16, 1469240, 766699,
    2355305, 957094, 2279833, 1117270, 125453, 15984, 486295, 131707, 113139, 16, 16, 2900520,
    13572736, 327860, 13121102, 61102934, 4015446, 51967431, 22195875, 605929780]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 128 0x100000000000000000 52 4 64 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 128 0x100000000000000000 31 52 4 64 systemNum
    [132, 132, 132, 132, 132, 132, 132, 1, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132,
      1, 1, 132, 132, 132, 132, 132, 132, 132, 132, 132]

end QED.FourLoop.QuenchedLoop.Num.Panel5

end
