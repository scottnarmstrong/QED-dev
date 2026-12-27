/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel6Sol1
public import QED.FourLoop.SetTwoB.TwinPanel6Sol2
public import QED.FourLoop.SetTwoB.TwinPanel6Sol3
public import QED.FourLoop.SetTwoB.TwinPanel6Sol4
public import QED.FourLoop.SetTwoB.TwinPanel6Sol5
public import QED.FourLoop.SetTwoB.TwinPanel6Sol6
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetTwoB.TwinSpacePathData

/-!
# The system in `u`: the equations on `[1/16, 1/8]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel6

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1024, 268436043, 1099511628577, 1099511628219, 1099511628332, 1099511627776, 2169564715433,
    1099721625359, 1099627763872, 1244832305900, 1101270120981, 10848490839059, 10849474900333,
    237986311360272320, 310084253329462528, 65778024841551296, 56538105810808288,
    148213790507958368, 60103221790866024, 92437199518059440, 2189264804974035712,
    1364202074908956672, 335216210228655168, 37505352498440920, 40099153385464656,
    28234710798221716, 525596033461866004480, 282369702057181544448, 739603669055202787328,
    44785358686758944768, 39972731789512024064, 21368155840360648704, 40752423427006930944,
    634560411021847822336, 357809736940836683776, 62775836521034571776, 25111344524944846848,
    46712191844345004032, 62777228309415305216, 25111344556578201600, 47641243869558497280,
    10871241882539194368, 39648723791775, 749488472812750, 196099298775475, 196099298775475,
    240934471585097, 1149994580203313, 161259423727225, 3208563981806300, 811839055960914,
    811839055960914, 820105735470332, 4305095605647354]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 163 0x100000000000000000000000000000000 48 16 512 pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 163 0x100000000000000000000000000000000 31 48 16 512 pathNum
    [1, 157, 157, 157, 157, 1, 160, 158, 158, 157, 160, 162, 162, 158, 157, 157, 158, 157, 157,
      157, 157, 158, 157, 157, 157, 158, 161, 161, 160, 158, 159, 157, 158, 162, 162, 159, 158,
      158, 159, 158, 158, 158, 157, 158, 157, 157, 157, 157, 157, 158, 157, 157, 157, 157]

end QED.ChainPilot.Twin.Space.Path.Panel6

end
