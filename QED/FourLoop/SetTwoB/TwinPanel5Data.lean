/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel5Sol1
public import QED.FourLoop.SetTwoB.TwinPanel5Sol2
public import QED.FourLoop.SetTwoB.TwinPanel5Sol3
public import QED.FourLoop.SetTwoB.TwinPanel5Sol4
public import QED.FourLoop.SetTwoB.TwinPanel5Sol5
public import QED.FourLoop.SetTwoB.TwinPanel5Sol6
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetTwoB.TwinSpacePathData

/-!
# The system in `u`: the equations on `[1/32, 1/16]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel5

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1024, 268436257, 1099511628806, 1099511628419, 1099511628546, 1099511627776, 2744762092507,
    1099781610077, 1099680285682, 1263909783620, 1103074727879, 22494426565741, 22497519067576,
    1175248218278551296, 1754743557719656960, 237042831528640832, 242628167920423840,
    822575330021628672, 272844988396244576, 406304407673182784, 26480967259374260224,
    12381195649760657408, 3000403441402445824, 108154910011225760, 108857873185202320,
    79570494904452560, 28543764097124398006272, 18314396996550061457408, 40683853182558277730304,
    928054793374944067584, 1104449019651931766784, 547300388919892836352, 1260371609493016150016,
    34414990958592184549376, 20125535883270079643648, 1795190242183075856384,
    451975564462947893248, 1315331196652645253120, 1795195679314242437120, 451975564497187504128,
    1329107997215562924032, 198283561153668284416, 87062788721357, 3335573308747664,
    486203728611168, 486203728611168, 439361158154610, 2606309005450340, 410907755982236,
    16409413042452644, 2310950619142412, 2310950619142412, 1666956592176766, 10992458702207960]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 192 0x100000000000000000000000000000000 48 16 1024 pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 192 0x100000000000000000000000000000000 31 48 16 1024 pathNum
    [1, 184, 184, 184, 184, 1, 188, 183, 184, 184, 188, 190, 190, 184, 184, 184, 184, 183, 184,
      184, 184, 185, 185, 183, 184, 183, 191, 191, 189, 186, 187, 186, 187, 190, 190, 188, 186,
      187, 188, 186, 187, 184, 184, 184, 184, 184, 184, 184, 183, 184, 184, 184, 184, 183]

end QED.ChainPilot.Twin.Space.Path.Panel5

end
