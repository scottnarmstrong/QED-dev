/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel6Sol1
public import QED.FourLoop.SetOneD.Num.Panel6Sol2
public import QED.FourLoop.SetOneD.Num.Panel6Sol3
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[7/8, 15/16]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel6

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [10384849981, 14347093780, 267226982192, 510844, 18104843, 86244267, 1262896, 16, 2453829,
    1502254, 4360531, 2465771, 3992012, 2294214, 275967, 72987, 1054047, 444188, 176331, 16, 16,
    4285721, 24232170, 570993, 24191367, 146487017, 9378970, 128975830, 53303148, 2794316873]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 158 0x100000000000000000 116 4 128 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 158 0x100000000000000000 31 116 4 128 systemNum
    [161, 161, 161, 161, 162, 161, 161, 1, 161, 161, 162, 161, 161, 162, 162, 161, 161, 161, 161,
      1, 1, 161, 161, 161, 161, 161, 161, 161, 161, 161]

end QED.FourLoop.QuenchedLoop.Num.Panel6

end
