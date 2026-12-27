/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel4Sol1
public import QED.FourLoop.SetTwoB.TwinPanel4Sol2
public import QED.FourLoop.SetTwoB.TwinPanel4Sol3
public import QED.FourLoop.SetTwoB.TwinPanel4Sol4
public import QED.FourLoop.SetTwoB.TwinPanel4Sol5
public import QED.FourLoop.SetTwoB.TwinPanel4Sol6
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetTwoB.TwinSpacePathData

/-!
# The system in `u`: the equations on `[1/64, 1/32]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel4

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1024, 268436439, 1099511628993, 1099511628595, 1099511628727, 1099511627776, 3335907560089,
    1099830757570, 1099726275198, 1273721052203, 1106034325604, 41599186643840, 41606191650698,
    3982279810053315584, 5850271119751797760, 612675783289248384, 721651509861868288,
    2907751168780019200, 850449565806781312, 1275356581296546048, 171057671459922051072,
    72292270847699247104, 19513181942953050112, 216983877261529184, 206687449782236736,
    159237590676172960, 355868447198387399294976, 275232574703891023659008,
    490337741238209364361216, 5464580682192408018944, 7480819314820974116864,
    3811663206643943342080, 9130919136056770035712, 390878943764481900019712,
    245736274115427496361984, 12265301705578768236544, 2045542831146271244288,
    8925123018593280196608, 12265314472129986560000, 2045542831181898186752,
    9028314024121430179840, 1033757120408116002816, 147512689788356, 10226947877655768,
    880074062278129, 880074062278129, 694281238239883, 4806623938169836, 754771545672924,
    54148003657832400, 4514371785802792, 4514371785802792, 2829674133792150, 21842845938271092]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 222 0x100000000000000000000000000000000 48 16 2048 pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 222 0x100000000000000000000000000000000 31 48 16 2048 pathNum
    [1, 210, 210, 210, 210, 1, 215, 210, 210, 210, 215, 218, 217, 211, 210, 210, 210, 211, 210,
      210, 210, 213, 213, 210, 210, 210, 221, 220, 218, 215, 215, 215, 216, 218, 220, 216, 214,
      215, 216, 214, 216, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210, 210]

end QED.ChainPilot.Twin.Space.Path.Panel4

end
