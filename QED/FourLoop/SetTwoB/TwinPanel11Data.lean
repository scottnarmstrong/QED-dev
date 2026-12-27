/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel11Sol1
public import QED.FourLoop.SetTwoB.TwinPanel11Sol2
public import QED.FourLoop.SetTwoB.TwinPanel11Sol3
public import QED.FourLoop.SetTwoB.TwinPanel11Sol4
public import QED.FourLoop.SetTwoB.TwinPanel11Sol5
public import QED.FourLoop.SetTwoB.TwinPanel11Sol6
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetTwoB.TwinSpacePathData

/-!
# The system in `u`: the equations on `[7/8, 15/16]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel11

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1024, 268435682, 1099511628849, 1099511627878, 1099511627935, 1099511627776, 2038713205676,
    1099793020611, 1099538267294, 1511693018474, 1099830453340, 3943696186066, 3943516901971,
    3051940980268809216, 2090241079477406208, 2088559901431787264, 2459112210103586816,
    944808593351282816, 1080232463842086656, 4372991318055367680, 47013599001508200,
    63749551674295512, 2462054369967837184, 1524003951786559488, 1998748346314834944,
    1359233311326161152, 54521612532958052352, 33382789455718940672, 57608201253989949440,
    70633471312874946560, 27374518107595120640, 5903323471680350715904, 24770587352632627200,
    99915849590161620992, 23292799906379292672, 28667067868978974720, 6378879212132270866432,
    965916296701093609472, 28667073957205925888, 6378879212229643730944, 965934446494618615808,
    5524790571274085597184, 108272403744887, 126651854614552, 198549374423740, 198549374423740,
    53646355481138616, 7020755421924840448, 245196150267779, 286946557507650, 450823658242777,
    450823658242777, 122905748620643184, 16117349107634888704]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 168 0x100000000000000000000000000000000 464 16 512 pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 168 0x100000000000000000000000000000000 31 464 16 512 pathNum
    [1, 156, 158, 156, 156, 1, 156, 156, 156, 156, 156, 156, 156, 181, 163, 163, 165, 178, 177,
      181, 158, 172, 180, 180, 179, 179, 181, 182, 181, 174, 182, 186, 182, 176, 179, 177, 186,
      182, 177, 186, 182, 184, 168, 156, 168, 168, 178, 199, 158, 156, 158, 158, 168, 189]

end QED.ChainPilot.Twin.Space.Path.Panel11

end
