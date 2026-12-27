/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel10Sol1
public import QED.FourLoop.SetTwoB.TwinPanel10Sol2
public import QED.FourLoop.SetTwoB.TwinPanel10Sol3
public import QED.FourLoop.SetTwoB.TwinPanel10Sol4
public import QED.FourLoop.SetTwoB.TwinPanel10Sol5
public import QED.FourLoop.SetTwoB.TwinPanel10Sol6
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetTwoB.TwinSpacePathData

/-!
# The system in `u`: the equations on `[3/4, 7/8]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel10

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1024, 268435673, 1099511628576, 1099511627877, 1099511627933, 1099511627776, 1766090652667,
    1099721332050, 1099538128457, 1375702913429, 1099820593585, 3267490280311, 3267344764183,
    157392204795980896, 111384854302939072, 110375345258726048, 123063896725617056,
    49678457498574664, 56305629076896120, 218438870263136800, 15219669934949838,
    18893395756430300, 124641563955215872, 78019989717492352, 104235691753876736,
    70027184095439696, 4985799576573099008, 3109767805782771200, 5482358499408766976,
    6833364870824700928, 2363609768342832128, 118914780294577750016, 2203350965908466176,
    9554670114722275328, 2090783484365282816, 2557333082721431040, 128956535831922851840,
    21671179468334927872, 2557338577222642176, 128956535897668730880, 21675725007684808704,
    110926529151381012480, 43453664807487, 58554450791139, 80198083103792, 80198083103792,
    5061398331413184, 154345931022552608, 97358236625516, 131501555355210, 180610878707633,
    180610878707633, 11617062492275036, 355743489498613696]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 136 0x100000000000000000000000000000000 208 16 256 pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 136 0x100000000000000000000000000000000 31 208 16 256 pathNum
    [1, 131, 132, 131, 131, 1, 130, 130, 131, 131, 130, 131, 131, 154, 135, 135, 136, 151, 150,
      154, 132, 148, 153, 153, 152, 152, 154, 155, 154, 149, 155, 157, 155, 150, 152, 149, 157,
      155, 149, 157, 155, 155, 140, 130, 140, 140, 149, 167, 131, 130, 131, 131, 139, 159]

end QED.ChainPilot.Twin.Space.Path.Panel10

end
