/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel7Sol1
public import QED.FourLoop.SetTwoB.TwinPanel7Sol2
public import QED.FourLoop.SetTwoB.TwinPanel7Sol3
public import QED.FourLoop.SetTwoB.TwinPanel7Sol4
public import QED.FourLoop.SetTwoB.TwinPanel7Sol5
public import QED.FourLoop.SetTwoB.TwinPanel7Sol6
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetTwoB.TwinSpacePathData

/-!
# The system in `u`: the equations on `[1/8, 1/4]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel7

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1024, 268435827, 1099511628330, 1099511628030, 1099511628118, 1099511627776, 1707159943964,
    1099656849864, 1099578118217, 1214259929912, 1100298979652, 5022851962150, 5023010402318,
    37667788048761912, 41546018225528608, 14968303072555574, 10843431716722174, 19839775295311076,
    10631481658835332, 17713271401565514, 141862002689352224, 117916953375703200,
    33056038695918276, 9493689469811272, 11002561156578806, 7440289943661869,
    13570997119316998144, 7123827645664592896, 20034646002584940544, 3507933606155361280,
    2136548114597669376, 1687531236193669632, 1921356827692476672, 17368459755318312960,
    8777923681824296960, 2911631811119939072, 2270515551903562752, 2575662665096810496,
    2911837311456693248, 2270515578241079296, 2603526754934362112, 1210261060514765568,
    15902620826500, 136623151489978, 61901799064022, 61901799064022, 120643686403822,
    456034988758700, 52104232654742, 480248426296068, 210252247965899, 210252247965899,
    356575268418798, 1464174277370078]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 133 0x100000000000000000000000000000000 48 16 256 pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 133 0x100000000000000000000000000000000 31 48 16 256 pathNum
    [1, 131, 131, 131, 131, 1, 133, 131, 131, 131, 132, 134, 134, 131, 131, 131, 131, 131, 131,
      131, 131, 131, 131, 131, 130, 131, 132, 131, 132, 131, 131, 131, 131, 134, 134, 131, 131,
      131, 131, 131, 131, 131, 131, 130, 130, 130, 131, 131, 130, 131, 131, 131, 131, 131]

end QED.ChainPilot.Twin.Space.Path.Panel7

end
