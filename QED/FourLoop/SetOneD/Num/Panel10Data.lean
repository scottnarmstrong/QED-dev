/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel10Sol1
public import QED.FourLoop.SetOneD.Num.Panel10Sol2
public import QED.FourLoop.SetOneD.Num.Panel10Sol3
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[127/128, 255/256]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel10

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [29109850551843, 30540199198047, 494501119528164, 99016500, 431532978, 930698310, 597535680, 16,
    78730070, 28926136, 564118690, 850960345, 45518114, 358627175, 94850054, 50443238, 301620389,
    247488159, 36593879, 16, 16, 33353936, 284359069, 152721960, 311348921, 3689425372, 249666699,
    7396721451, 3340641806, 7242502679237]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 277 0x100000000000000000 2036 4 2048 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 277 0x100000000000000000 31 2036 4 2048 systemNum
    [280, 280, 280, 280, 280, 280, 280, 1, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280,
      1, 1, 280, 280, 280, 280, 280, 280, 280, 280, 280]

end QED.FourLoop.QuenchedLoop.Num.Panel10

end
