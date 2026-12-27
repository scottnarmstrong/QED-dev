/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel8Sol1
public import QED.FourLoop.SetOneD.Num.Panel8Sol2
public import QED.FourLoop.SetOneD.Num.Panel8Sol3
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[31/32, 63/64]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel8

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [844234107026, 951869598896, 15864021397121, 5472271, 100549118, 296927408, 27629532, 16,
    10102850, 6826294, 35880741, 42493767, 13926101, 21984432, 4454941, 2243026, 15365256,
    11065385, 1751248, 16, 16, 11108670, 86762544, 7605576, 91968803, 849613928, 55309911,
    1083593083, 361369713, 211042755884]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 217 0x100000000000000000 500 4 512 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 217 0x100000000000000000 31 500 4 512 systemNum
    [220, 221, 221, 220, 220, 220, 221, 1, 221, 220, 221, 221, 220, 221, 220, 220, 221, 220, 221,
      1, 1, 221, 220, 221, 221, 220, 221, 220, 220, 220]

end QED.FourLoop.QuenchedLoop.Num.Panel8

end
