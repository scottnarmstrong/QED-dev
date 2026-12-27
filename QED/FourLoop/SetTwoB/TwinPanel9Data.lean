/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel9Sol1
public import QED.FourLoop.SetTwoB.TwinPanel9Sol2
public import QED.FourLoop.SetTwoB.TwinPanel9Sol3
public import QED.FourLoop.SetTwoB.TwinPanel9Sol4
public import QED.FourLoop.SetTwoB.TwinPanel9Sol5
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetTwoB.TwinSpacePathData

/-!
# The system in `u`: the equations on `[5/8, 3/4]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel9

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1024, 268435654, 1099511628309, 1099511627875, 1099511627929, 1099511627776, 1534854468355,
    1099651413782, 1099537474371, 1261248831211, 1099800599414, 2686335241971, 2686228184554,
    13706863749764550, 10874224421228188, 10056236428257176, 9152150889230612, 4717582440238673,
    4991536173810038, 16162870796102616, 6567754230791369, 7344592479036666, 10060211420027490,
    6469807415336863, 9081678272431166, 5870588660464784, 733897323292017152, 481216298499620608,
    883170936482286336, 990005746774876288, 320245348969510592, 3933223816063416320,
    302036614334412608, 1459758679845330944, 309934892539554752, 349334415077807552,
    4327896231141177344, 1049560257022489984, 349339303933083136, 4327896270372745728,
    1050542504503404544, 3716844162781302784, 15599113778652, 27186906152887, 30564970775180,
    30564970775180, 464591194550376, 3419057229125289, 34025255057108, 59975950067114,
    67560316316943, 67560316316943, 1073790821135594, 8048549763241125]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 133 0x100000000000000000000000000000000 176 16 256 pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 133 0x100000000000000000000000000000000 31 176 16 256 pathNum
    [1, 133, 133, 133, 132, 1, 133, 132, 132, 132, 133, 133, 133, 150, 132, 133, 133, 147, 146,
      149, 133, 145, 149, 148, 147, 147, 149, 151, 149, 146, 151, 152, 150, 146, 149, 147, 152,
      150, 147, 152, 150, 148, 137, 132, 137, 137, 145, 160, 133, 133, 133, 133, 137, 153]

end QED.ChainPilot.Twin.Space.Path.Panel9

end
