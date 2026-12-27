/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel4Sol1
public import QED.FourLoop.SetOneD.Num.Panel4Sol2
public import QED.FourLoop.SetOneD.Num.Panel4Sol3
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[1/2, 3/4]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel4

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [238391219, 407628253, 7865150139, 154955, 2570263, 25083130, 82132, 16, 795985, 330027,
    1187017, 374707, 1132855, 494045, 60278, 3644, 227857, 38129, 71822, 16, 16, 1744302, 6577046,
    260499, 6105489, 18183187, 1391045, 17578171, 6610661, 130802588]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 101 0x100000000000000000 20 4 32 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 101 0x100000000000000000 31 20 4 32 systemNum
    [102, 102, 103, 103, 103, 102, 103, 1, 103, 103, 103, 103, 103, 103, 103, 102, 103, 103, 103,
      1, 1, 103, 103, 103, 102, 103, 103, 102, 102, 103]

end QED.FourLoop.QuenchedLoop.Num.Panel4

end
