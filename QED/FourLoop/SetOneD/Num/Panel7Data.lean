/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel7Sol1
public import QED.FourLoop.SetOneD.Num.Panel7Sol2
public import QED.FourLoop.SetOneD.Num.Panel7Sol3
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[15/16, 31/32]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel7

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [114125700336, 137970638421, 2380816147767, 1502198, 45076792, 163400187, 5974944, 16, 4760103,
    3277003, 11293632, 9974185, 7597666, 6554019, 1026751, 444536, 3769949, 2282195, 459130, 16,
    16, 6837802, 46891754, 1854063, 48432425, 375176196, 24072692, 390247200, 140646170,
    28928743269]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 187 0x100000000000000000 244 4 256 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 187 0x100000000000000000 31 244 4 256 systemNum
    [191, 191, 191, 191, 191, 191, 191, 1, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191,
      1, 1, 191, 191, 191, 191, 191, 191, 191, 191, 191]

end QED.FourLoop.QuenchedLoop.Num.Panel7

end
