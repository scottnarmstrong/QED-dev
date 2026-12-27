/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinPanel8Sol1
public import QED.FourLoop.SetTwoB.TwinPanel8Sol2
public import QED.FourLoop.SetTwoB.TwinPanel8Sol3
public import QED.FourLoop.SetTwoB.TwinPanel8Sol4
public import QED.FourLoop.SetTwoB.TwinPanel8Sol5
public import QED.FourLoop.SetTwoB.TwinPanel8Sol6
public import QED.FourLoop.SetTwoB.TwinPanel8Sol7
public import QED.FourLoop.SetTwoB.TwinPanel8Sol8
public import QED.Quadrature.ResidualMatch
public import QED.FourLoop.SetTwoB.TwinSpacePathData

/-!
# The system in `u`: the equations on `[1/4, 5/8]`

The approximate solution, the packed equations and the weights of the functions. The numbers are
written by a script.
-/

@[expose] public section

open QED.Quadrature.Residual

namespace QED.ChainPilot.Twin.Space.Path.Panel8

/-- The approximate solution. -/
noncomputable def sol : List Code :=
  [sol0, sol1, sol2, sol3, sol4, sol5, sol6, sol7, sol8, sol9, sol10, sol11, sol12, sol13, sol14,
    sol15, sol16, sol17, sol18, sol19, sol20, sol21, sol22, sol23, sol24, sol25, sol26, sol27,
    sol28, sol29, sol30, sol31, sol32, sol33, sol34, sol35, sol36, sol37, sol38, sol39, sol40,
    sol41, sol42, sol43, sol44, sol45, sol46, sol47, sol48, sol49, sol50, sol51, sol52, sol53]

/-- The weights of the functions. -/
def wt : List ℕ :=
  [1024, 268435612, 1099511628049, 1099511627865, 1099511627910, 1099511627776, 1335237382104,
    1099583109506, 1099534905086, 1165717782714, 1099753551463, 2155713037698, 2155659692250,
    2440454365965548, 2001077798492952, 1421592614158174, 882460545409697, 966239188576285,
    781731799118830, 1607186238502547, 3415891800027076, 3536287889761603, 1632654630367634,
    953039652599596, 1218186966341087, 791859269114315, 164102661584875712, 97661522315891168,
    212135712321006112, 184841311387161760, 50545461948369512, 239563731373010528,
    48770990476924896, 360180051127162624, 79231235950662400, 63005286878981816,
    261726659588483168, 107344090302616000, 63009792726620136, 261726675473837984,
    107137120328833792, 220957462410122016, 4416392584657, 12089704125738, 10171963141548,
    10171963141548, 47087190473186, 141846600855078, 8749256353859, 25573892678040,
    21336392603817, 21336392603817, 110344805210796, 359235609324329]

/-- The denominator of the system on the panel. -/
noncomputable def den : Code :=
  fastCode 126 0x5100000000000000000000000000000000 112 48 256 pathDen

/-- The equations. -/
noncomputable def eqs : List Row :=
  fastRows 126 0x5100000000000000000000000000000000 31 112 48 256 pathNum
    [1, 128, 128, 128, 128, 1, 130, 129, 129, 129, 129, 131, 131, 129, 129, 129, 129, 129, 129,
      129, 129, 129, 129, 129, 128, 129, 129, 129, 129, 129, 129, 129, 129, 131, 131, 129, 128,
      129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 128, 129, 129, 129, 129, 128, 128]

end QED.ChainPilot.Twin.Space.Path.Panel8

end
