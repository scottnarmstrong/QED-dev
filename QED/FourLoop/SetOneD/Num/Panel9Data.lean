/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOneD.Num.Panel9Sol1
public import QED.FourLoop.SetOneD.Num.Panel9Sol2
public import QED.FourLoop.SetOneD.Num.Panel9Sol3
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetOneD.Num.SystemData

/-!
# The system in `y`: the equations on `[63/64, 127/128]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.FourLoop.QuenchedLoop.Num.Panel9

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [5197250550532, 5609847744833, 91769849579617, 22564519, 211549528, 528130860, 128282508, 16,
    25390818, 14022665, 135017011, 187896106, 25166602, 84874795, 20401388, 10723663, 66932692,
    52563249, 7847369, 16, 16, 18772575, 157409411, 33619328, 170114784, 1802661972, 119519458,
    2867950266, 1017388355, 1293750162425]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 247 0x100000000000000000 1012 4 1024 systemDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 247 0x100000000000000000 31 1012 4 1024 systemNum
    [250, 250, 250, 250, 250, 250, 250, 1, 250, 250, 250, 250, 250, 250, 250, 251, 250, 250, 251,
      1, 1, 250, 250, 250, 250, 250, 250, 250, 250, 250]

end QED.FourLoop.QuenchedLoop.Num.Panel9

end
