/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 33 to 34 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 33: 6 lines -/

/-- The exponents of the class 33. -/
noncomputable def A33 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 69633), (nat_lit 69648), (nat_lit
  69664), (nat_lit 73729), (nat_lit 73744), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169),
  (nat_lit 135184), (nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864), (nat_lit 1052673),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114368),
  (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224),
  (nat_lit 1122304), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424),
  (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 33 with the total power of the variables off the face, packed. -/
def tE33 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf)) (nat_lit 69633)
  (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0)
  .leaf)) (nat_lit 73729) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 73744) (nat_lit 0)
  .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf)) (nat_lit
  135169) (nat_lit 0) (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 1048833)
  (nat_lit 0) .leaf))) (nat_lit 1048848) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  1048864) (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052688)
  (nat_lit 0) .leaf)) (nat_lit 1052704) (nat_lit 0) (.node (.node .leaf (nat_lit 1056769) (nat_lit
  0) .leaf) (nat_lit 1056784) (nat_lit 0) .leaf)) (nat_lit 1114368) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) (.node .leaf
  (nat_lit 1118208) (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0) (.node (.node .leaf (nat_lit
  1118224) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) .leaf)))) (nat_lit 1179904) (nat_lit
  0) (.node (.node (.node (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit
  2097409) (nat_lit 0) (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf)) (nat_lit 2101249)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit
  0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777473) (nat_lit
  0) .leaf) (nat_lit 16777488) (nat_lit 0) (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf))
  (nat_lit 16781313) (nat_lit 0) (.node (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf)
  (nat_lit 16781344) (nat_lit 0) .leaf))) (nat_lit 16785409) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) (.node .leaf
  (nat_lit 16842768) (nat_lit 0) .leaf)) (nat_lit 16842784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16843008) (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0) .leaf)) (nat_lit 16843024)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849)
  (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) (.node (.node .leaf (nat_lit 16850944)
  (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) .leaf))))) (nat_lit 16908304) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf) (nat_lit
  16912384) (nat_lit 0) (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf)) (nat_lit 17825808)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf) (nat_lit 17826048)
  (nat_lit 0) .leaf)) (nat_lit 17826049) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826064)
  (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) (.node .leaf (nat_lit 17829889) (nat_lit 0)
  .leaf)) (nat_lit 17829904) (nat_lit 0) (.node (.node .leaf (nat_lit 17833984) (nat_lit 0) .leaf)
  (nat_lit 17891328) (nat_lit 0) .leaf))) (nat_lit 17891329) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf
  (nat_lit 17895424) (nat_lit 0) .leaf)) (nat_lit 17956864) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384) (nat_lit 0) .leaf)) (nat_lit 18874624)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904)
  (nat_lit 0) (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf)) (nat_lit 33554448) (nat_lit 0)
  (.node (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0)
  .leaf)))) (nat_lit 33554689) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  33554704) (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) (.node .leaf (nat_lit 33558529)
  (nat_lit 0) .leaf)) (nat_lit 33558544) (nat_lit 0) (.node (.node .leaf (nat_lit 33562624)
  (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) .leaf)) (nat_lit 33619969) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node
  .leaf (nat_lit 33624064) (nat_lit 0) .leaf)) (nat_lit 33685504) (nat_lit 0) (.node (.node .leaf
  (nat_lit 34603008) (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) .leaf))) (nat_lit 34603024)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit
  34607104) (nat_lit 0) (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf)) (nat_lit 35651584)
  (nat_lit 0) (.node (.node .leaf (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit 50331649)
  (nat_lit 0) .leaf)) (nat_lit 50331664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331904)
  (nat_lit 0) .leaf) (nat_lit 50335744) (nat_lit 0) .leaf) (nat_lit 50397184) (nat_lit 0) (.node
  (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E33 : List (List ℕ) := (keysK tE33).map (digsK 7)
/-- The rows of the class 33, with the losses. -/
def U33 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 2], [0, 0, -2, -1, 0, 0, 2], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 0, 0,
  -1, 1], [1, 1, 0, 0, 0, 1, -1, 1], [1, 1, 0, 0, 1, 0, -1, 1], [1, 1, 0, 0, 1, 1, -2, 1], [-1,
  -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0,
  1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]
/-- The completeness of the rows of the class 33. -/
def S33 : List (List ℤ × List (List ℤ)) := [([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 0, 1], [0,
  2, 0, 0, 0, 2, 1], [0, 2, 0, 0, 2, 0, 1],
  [0, 2, 0, 2, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 3, 1], [1,
  0, 0, 0, 3, 0, 1], [1, 0, 0, 3, 0, 0, 1], [1, 0, 3, 0, 0, 0, 1]]), ([1, 1, 0, 0, 0, 1, -1, 1],
  [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1], [0,
  1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 3, 0, 1], [0, 1, 0, 3, 0, 0, 1], [0, 1, 3, 0, 0, 0, 1]]), ([1,
  1, 0, 0, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 2, 1, 1, 1], [0,
  0, 2, 0, 1, 1, 1], [0, 1, 0, 0, 0, 3, 1]]), ([1, 1, 0, 0, 1, 1, -2, 1], [[0, 1, 0, 0, 0, 1, 1],
  [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 2, 0, 1, 1], [0, 1, 0, 2, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0,
  1, 2, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 2, 0, 1, 1], [1, 0,
  0, 2, 1, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1, 1], [[0,
  2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2,
  1, 0, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1]]), ([0, 0, -2, -1, 0, 0, 2], [[0, 0, 1, 0, 1, 1, 1], [0,
  0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 2, 1], [0, 1,
  1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 1,
  0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1]]), ([0, 0, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0,
  0, 1, 1, 2, 1], [0, 0, 0, 1, 2, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0,
  1, 1, 0, 1], [0, 1, 0, 1, 2, 0, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 1,
  1, 0, 1], [1, 0, 0, 1, 2, 0, 1]])]
theorem ok33 : FacetFamily.Ok 6 (A33.map fun a => (a, 1)) U33 ![12, 20, 15, 25, 29, 29] 35 4 S33 :=
  by decide +kernel
/-- The facet family of the class 33. -/
noncomputable def F33 : FacetFamily 6 := FacetFamily.ofCheck (A33.map fun a => (a, 1)) U33 _ _ 4
  S33 ok33
/-- The packed raises of the exponents. -/
def As33 : List ℕ := [(nat_lit 282643208863744), (nat_lit 18760418197505), (nat_lit
  36352622133248), (nat_lit
  4785143324606480), (nat_lit 4521260533940241), (nat_lit 4538852737875984), (nat_lit
  9288742951981056), (nat_lit 9024860161314817), (nat_lit 282711946166528), (nat_lit
  18829155500289), (nat_lit 4785212061909264), (nat_lit 4521329271243025), (nat_lit
  282578783371264), (nat_lit 18695992705025), (nat_lit 36288196640768), (nat_lit
  4785078899114000), (nat_lit 4521196108447761), (nat_lit 4538788312383504), (nat_lit
  9288678526488576), (nat_lit 9024795735822337), (nat_lit 1172526072066), (nat_lit
  282647520674048), (nat_lit 18764730007809), (nat_lit 4503672641814802), (nat_lit
  4785147636416784), (nat_lit 4521264845750545), (nat_lit 9007272269189378), (nat_lit
  1241263374850), (nat_lit 4503741379117586), (nat_lit 282583095181568), (nat_lit 18700304515329),
  (nat_lit 4785083210924304), (nat_lit 4521200420258065), (nat_lit 1176837882370), (nat_lit
  4503676953625106)]
/-- The packed raises of all exponents. -/
def Es33 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 282643208863744)), ((nat_lit 0), (nat_lit
  18760418197505)), ((nat_lit
  0), (nat_lit 36352622133248)), ((nat_lit 0), (nat_lit 4785143324606480)), ((nat_lit 0), (nat_lit
  4521260533940241)), ((nat_lit 0), (nat_lit 4538852737875984)), ((nat_lit 0), (nat_lit
  9288742951981056)), ((nat_lit 0), (nat_lit 9024860161314817)), ((nat_lit 0), (nat_lit
  282711946166528)), ((nat_lit 0), (nat_lit 18829155500289)), ((nat_lit 0), (nat_lit
  4785212061909264)), ((nat_lit 0), (nat_lit 4521329271243025)), ((nat_lit 0), (nat_lit
  282578783371264)), ((nat_lit 0), (nat_lit 18695992705025)), ((nat_lit 0), (nat_lit
  36288196640768)), ((nat_lit 0), (nat_lit 4785078899114000)), ((nat_lit 0), (nat_lit
  4521196108447761)), ((nat_lit 0), (nat_lit 4538788312383504)), ((nat_lit 0), (nat_lit
  9288678526488576)), ((nat_lit 0), (nat_lit 9024795735822337)), ((nat_lit 0), (nat_lit
  1172526072066)), ((nat_lit 0), (nat_lit 282647520674048)), ((nat_lit 0), (nat_lit
  18764730007809)), ((nat_lit 0), (nat_lit 4503672641814802)), ((nat_lit 0), (nat_lit
  4785147636416784)), ((nat_lit 0), (nat_lit 4521264845750545)), ((nat_lit 0), (nat_lit
  9007272269189378)), ((nat_lit 0), (nat_lit 1241263374850)), ((nat_lit 0), (nat_lit
  4503741379117586)), ((nat_lit 0), (nat_lit 282583095181568)), ((nat_lit 0), (nat_lit
  18700304515329)), ((nat_lit 0), (nat_lit 4785083210924304)), ((nat_lit 0), (nat_lit
  4521200420258065)), ((nat_lit 0), (nat_lit 1176837882370)), ((nat_lit 0), (nat_lit
  4503676953625106)), ((nat_lit 16777216), (nat_lit 282574489456640)), ((nat_lit 16777216),
  (nat_lit 18691698790401)), ((nat_lit 16777216), (nat_lit 36283902726144)), ((nat_lit 16777216),
  (nat_lit 4785074605199376)), ((nat_lit 16777216), (nat_lit 4521191814533137)), ((nat_lit
  16777216), (nat_lit 4538784018468880)), ((nat_lit 16777216), (nat_lit 9288674232573952)),
  ((nat_lit 16777216), (nat_lit 9024791441907713)), ((nat_lit 16777216), (nat_lit
  281543715127584)), ((nat_lit 16777216), (nat_lit 17660924461345)), ((nat_lit 16777216), (nat_lit
  35253128397088)), ((nat_lit 16777216), (nat_lit 1168232157442)), ((nat_lit 16777216), (nat_lit
  282643226759424)), ((nat_lit 16777216), (nat_lit 18760436093185)), ((nat_lit 16777216), (nat_lit
  4503668347900178)), ((nat_lit 16777216), (nat_lit 4785143342502160)), ((nat_lit 16777216),
  (nat_lit 4521260551835921)), ((nat_lit 16777216), (nat_lit 9007267975274754)), ((nat_lit
  16777216), (nat_lit 281612452430368)), ((nat_lit 16777216), (nat_lit 17729661764129)), ((nat_lit
  16777216), (nat_lit 1236969460226)), ((nat_lit 16777216), (nat_lit 4503737085202962)), ((nat_lit
  16777216), (nat_lit 281479289635104)), ((nat_lit 16777216), (nat_lit 17596498968865)), ((nat_lit
  16777216), (nat_lit 35188702904608)), ((nat_lit 16777216), (nat_lit 1103806664962)), ((nat_lit
  16777216), (nat_lit 282578801266944)), ((nat_lit 16777216), (nat_lit 18696010600705)), ((nat_lit
  16777216), (nat_lit 4503603922407698)), ((nat_lit 16777216), (nat_lit 4785078917009680)),
  ((nat_lit 16777216), (nat_lit 4521196126343441)), ((nat_lit 16777216), (nat_lit
  9007203549782274)), ((nat_lit 16777216), (nat_lit 73032335906)), ((nat_lit 16777216), (nat_lit
  281548026937888)), ((nat_lit 16777216), (nat_lit 17665236271649)), ((nat_lit 16777216), (nat_lit
  1172543967746)), ((nat_lit 16777216), (nat_lit 4503672659710482)), ((nat_lit 16777216), (nat_lit
  141769638690)), ((nat_lit 16777216), (nat_lit 281483601445408)), ((nat_lit 16777216), (nat_lit
  17600810779169)), ((nat_lit 16777216), (nat_lit 1108118475266)), ((nat_lit 16777216), (nat_lit
  4503608234218002)), ((nat_lit 16777216), (nat_lit 77344146210)), ((nat_lit 33554432), (nat_lit
  281474995720480)), ((nat_lit 33554432), (nat_lit 17592205054241)), ((nat_lit 33554432), (nat_lit
  35184408989984)), ((nat_lit 33554432), (nat_lit 1099512750338)), ((nat_lit 33554432), (nat_lit
  282574507352320)), ((nat_lit 33554432), (nat_lit 18691716686081)), ((nat_lit 33554432), (nat_lit
  4503599628493074)), ((nat_lit 33554432), (nat_lit 4785074623095056)), ((nat_lit 33554432),
  (nat_lit 4521191832428817)), ((nat_lit 33554432), (nat_lit 9007199255867650)), ((nat_lit
  33554432), (nat_lit 68738421282)), ((nat_lit 33554432), (nat_lit 281543733023264)), ((nat_lit
  33554432), (nat_lit 17660942357025)), ((nat_lit 33554432), (nat_lit 1168250053122)), ((nat_lit
  33554432), (nat_lit 4503668365795858)), ((nat_lit 33554432), (nat_lit 137475724066)), ((nat_lit
  33554432), (nat_lit 4312928802)), ((nat_lit 33554432), (nat_lit 281479307530784)), ((nat_lit
  33554432), (nat_lit 17596516864545)), ((nat_lit 33554432), (nat_lit 1103824560642)), ((nat_lit
  33554432), (nat_lit 4503603940303378)), ((nat_lit 33554432), (nat_lit 73050231586)), ((nat_lit
  33554432), (nat_lit 8624739106)), ((nat_lit 50331648), (nat_lit 19014178)), ((nat_lit 50331648),
  (nat_lit 281475013616160)), ((nat_lit 50331648), (nat_lit 17592222949921)), ((nat_lit 50331648),
  (nat_lit 1099530646018)), ((nat_lit 50331648), (nat_lit 4503599646388754)), ((nat_lit 50331648),
  (nat_lit 68756316962)), ((nat_lit 50331648), (nat_lit 4330824482)), ((nat_lit 67108864),
  (nat_lit 36909858))]
/-- The packed raises of the exponents of numerators. -/
def Et33 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 282574489456640)), ((nat_lit 16777216),
  (nat_lit
  18691698790401)), ((nat_lit 16777216), (nat_lit 36283902726144)), ((nat_lit 16777216), (nat_lit
  4785074605199376)), ((nat_lit 16777216), (nat_lit 4521191814533137)), ((nat_lit 16777216),
  (nat_lit 4538784018468880)), ((nat_lit 16777216), (nat_lit 9288674232573952)), ((nat_lit
  16777216), (nat_lit 9024791441907713)), ((nat_lit 16777216), (nat_lit 281543715127584)),
  ((nat_lit 16777216), (nat_lit 17660924461345)), ((nat_lit 16777216), (nat_lit 35253128397088)),
  ((nat_lit 16777216), (nat_lit 1168232157442)), ((nat_lit 16777216), (nat_lit 282643226759424)),
  ((nat_lit 16777216), (nat_lit 18760436093185)), ((nat_lit 16777216), (nat_lit
  4503668347900178)), ((nat_lit 16777216), (nat_lit 4785143342502160)), ((nat_lit 16777216),
  (nat_lit 4521260551835921)), ((nat_lit 16777216), (nat_lit 9007267975274754)), ((nat_lit
  16777216), (nat_lit 281612452430368)), ((nat_lit 16777216), (nat_lit 17729661764129)), ((nat_lit
  16777216), (nat_lit 1236969460226)), ((nat_lit 16777216), (nat_lit 4503737085202962)), ((nat_lit
  16777216), (nat_lit 281479289635104)), ((nat_lit 16777216), (nat_lit 17596498968865)), ((nat_lit
  16777216), (nat_lit 35188702904608)), ((nat_lit 16777216), (nat_lit 1103806664962)), ((nat_lit
  16777216), (nat_lit 282578801266944)), ((nat_lit 16777216), (nat_lit 18696010600705)), ((nat_lit
  16777216), (nat_lit 4503603922407698)), ((nat_lit 16777216), (nat_lit 4785078917009680)),
  ((nat_lit 16777216), (nat_lit 4521196126343441)), ((nat_lit 16777216), (nat_lit
  9007203549782274)), ((nat_lit 16777216), (nat_lit 73032335906)), ((nat_lit 16777216), (nat_lit
  281548026937888)), ((nat_lit 16777216), (nat_lit 17665236271649)), ((nat_lit 16777216), (nat_lit
  1172543967746)), ((nat_lit 16777216), (nat_lit 4503672659710482)), ((nat_lit 16777216), (nat_lit
  141769638690)), ((nat_lit 16777216), (nat_lit 281483601445408)), ((nat_lit 16777216), (nat_lit
  17600810779169)), ((nat_lit 16777216), (nat_lit 1108118475266)), ((nat_lit 16777216), (nat_lit
  4503608234218002)), ((nat_lit 16777216), (nat_lit 77344146210)), ((nat_lit 33554432), (nat_lit
  281474995720480)), ((nat_lit 33554432), (nat_lit 17592205054241)), ((nat_lit 33554432), (nat_lit
  35184408989984)), ((nat_lit 33554432), (nat_lit 1099512750338)), ((nat_lit 33554432), (nat_lit
  282574507352320)), ((nat_lit 33554432), (nat_lit 18691716686081)), ((nat_lit 33554432), (nat_lit
  4503599628493074)), ((nat_lit 33554432), (nat_lit 4785074623095056)), ((nat_lit 33554432),
  (nat_lit 4521191832428817)), ((nat_lit 33554432), (nat_lit 9007199255867650)), ((nat_lit
  33554432), (nat_lit 68738421282)), ((nat_lit 33554432), (nat_lit 281543733023264)), ((nat_lit
  33554432), (nat_lit 17660942357025)), ((nat_lit 33554432), (nat_lit 1168250053122)), ((nat_lit
  33554432), (nat_lit 4503668365795858)), ((nat_lit 33554432), (nat_lit 137475724066)), ((nat_lit
  33554432), (nat_lit 4312928802)), ((nat_lit 33554432), (nat_lit 281479307530784)), ((nat_lit
  33554432), (nat_lit 17596516864545)), ((nat_lit 33554432), (nat_lit 1103824560642)), ((nat_lit
  33554432), (nat_lit 4503603940303378)), ((nat_lit 33554432), (nat_lit 73050231586)), ((nat_lit
  33554432), (nat_lit 8624739106)), ((nat_lit 50331648), (nat_lit 19014178)), ((nat_lit 50331648),
  (nat_lit 281475013616160)), ((nat_lit 50331648), (nat_lit 17592222949921)), ((nat_lit 50331648),
  (nat_lit 1099530646018)), ((nat_lit 50331648), (nat_lit 4503599646388754)), ((nat_lit 50331648),
  (nat_lit 68756316962)), ((nat_lit 50331648), (nat_lit 4330824482)), ((nat_lit 67108864),
  (nat_lit 36909858))]
/-- The rows as pairs of natural numbers. -/
def V33 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C33 : Cols := ⟨[(nat_lit 1329227995784914693466234846894358526), (nat_lit
  1298074214632527469560410696318975),
  (nat_lit 1267650599047637780780365641728), (nat_lit 1361129467683753852672906809010735283200),
  (nat_lit 1237938859847806962002558976), (nat_lit 1207746380916515882926080), (nat_lit
  4720059512859938260994), (nat_lit 1154048505100107776)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 281474994601982),
  (nat_lit 17592203935743), (nat_lit 1099511631840), (nat_lit 4503599627374576), (nat_lit
  68737302784), (nat_lit 4311810304), (nat_lit 0), (nat_lit 17895680)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 34672862), (nat_lit 0)]⟩
/-! ### The class 34: 6 lines -/

/-- The exponents of the class 34. -/
noncomputable def A34 : List (List ℕ) := [(nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833),
  (nat_lit 1048849), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114129),
  (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 34 with the total power of the variables off the face, packed. -/
def tE34 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  1048593) (nat_lit 0) .leaf)
  (nat_lit 1048609) (nat_lit 0) (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf)) (nat_lit
  1048849) (nat_lit 0) (.node (.node .leaf (nat_lit 1049089) (nat_lit 0) .leaf) (nat_lit 1052688)
  (nat_lit 0) (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf))) (nat_lit 1052928) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0)
  (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf)) (nat_lit 1057024) (nat_lit 0) (.node (.node
  .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) (.node .leaf (nat_lit
  1114129) (nat_lit 0) .leaf)))) (nat_lit 1114144) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node .leaf (nat_lit
  1114384) (nat_lit 0) .leaf)) (nat_lit 1114624) (nat_lit 0) (.node (.node .leaf (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0)
  .leaf))) (nat_lit 1122304) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1179649) (nat_lit 0)
  .leaf) (nat_lit 1179664) (nat_lit 0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit
  1183744) (nat_lit 0) (.node (.node .leaf (nat_lit 2097169) (nat_lit 0) .leaf) (nat_lit 2097409)
  (nat_lit 0) .leaf)))) (nat_lit 2101264) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit
  2162704) (nat_lit 0) .leaf)) (nat_lit 2162944) (nat_lit 0) (.node (.node .leaf (nat_lit 2166784)
  (nat_lit 0) .leaf) (nat_lit 16777233) (nat_lit 0) (.node .leaf (nat_lit 16777249) (nat_lit 0)
  .leaf))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777489) (nat_lit
  0) .leaf) (nat_lit 16777729) (nat_lit 0) (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf))
  (nat_lit 16781344) (nat_lit 0) (.node (.node .leaf (nat_lit 16781568) (nat_lit 0) .leaf)
  (nat_lit 16781584) (nat_lit 0) .leaf))) (nat_lit 16781824) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node .leaf
  (nat_lit 16842753) (nat_lit 0) .leaf)) (nat_lit 16842768) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) (.node .leaf (nat_lit
  16843008) (nat_lit 0) .leaf))) (nat_lit 16843009) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16843264) (nat_lit 0) (.node .leaf (nat_lit
  16846848) (nat_lit 0) .leaf)) (nat_lit 16846864) (nat_lit 0) (.node (.node .leaf (nat_lit
  16847104) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) .leaf))))) (nat_lit 16908289)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16908304) (nat_lit 0)
  .leaf) (nat_lit 16908544) (nat_lit 0) (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf))
  (nat_lit 17825793) (nat_lit 0) (.node (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf)
  (nat_lit 17825809) (nat_lit 0) (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf))) (nat_lit
  17826048) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit
  17826064) (nat_lit 0) (.node .leaf (nat_lit 17826304) (nat_lit 0) .leaf)) (nat_lit 17829888)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144)
  (nat_lit 0) .leaf))) (nat_lit 17833984) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) (.node .leaf (nat_lit 17891344)
  (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit 0) (.node (.node .leaf (nat_lit 17895424)
  (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) (.node .leaf (nat_lit 18874369) (nat_lit 0)
  .leaf))) (nat_lit 18874384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18874624) (nat_lit
  0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf))
  (nat_lit 33554433) (nat_lit 0) (.node (.node .leaf (nat_lit 33554448) (nat_lit 0) .leaf)
  (nat_lit 33554449) (nat_lit 0) .leaf)))) (nat_lit 33554464) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node
  .leaf (nat_lit 33554704) (nat_lit 0) .leaf)) (nat_lit 33554944) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0) (.node .leaf (nat_lit
  33558784) (nat_lit 0) .leaf))) (nat_lit 33562624) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node .leaf (nat_lit
  33619984) (nat_lit 0) .leaf)) (nat_lit 33620224) (nat_lit 0) (.node (.node .leaf (nat_lit
  33624064) (nat_lit 0) .leaf) (nat_lit 33685504) (nat_lit 0) .leaf))) (nat_lit 34603008) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 34603009) (nat_lit 0) .leaf) (nat_lit 34603024)
  (nat_lit 0) (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0)
  (.node (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf) (nat_lit 35651584) (nat_lit 0) (.node
  .leaf (nat_lit 50331648) (nat_lit 0) .leaf))) (nat_lit 50331649) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 50331664) (nat_lit 0) .leaf) (nat_lit 50331904) (nat_lit 0) (.node .leaf
  (nat_lit 50335744) (nat_lit 0) .leaf)) (nat_lit 50397184) (nat_lit 0) (.node (.node .leaf
  (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E34 : List (List ℕ) := (keysK tE34).map (digsK 7)
/-- The rows of the class 34, with the losses. -/
def U34 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, 0, 0, 0, 0, 1, -1, 1], [0, 1, 1, 0, 1, 0,
  -1, 1], [1, 0, 0, 1, 1,
  0, -1, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, -1, -1, 4],
  [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1,
  0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 34. -/
def S34 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 3, 0, 1,
  1], [0, 0, 3, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1], [3, 0, 0, 0, 0, 1, 1]]), ([-2, 0, 0, -1, 0, 0,
  2], [[0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 2, 0, 1, 1],
  [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 2, 1, 1], [1,
  0, 2, 0, 0, 1, 1], [1, 2, 0, 0, 0, 1, 1]]), ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 1],
  [0, 0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 2, 1, 1], [0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 0, 3, 1], [0,
  0, 1, 0, 2, 1, 1], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1, 0, 0, 2, 1, 1]]), ([0,
  1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 1], [1, 0, 0, 0, 1, 1, 1], [1,
  0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 1, 0, 0, 0, 1, 1], [1, 1,
  0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0,
  0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 2, 0, 0, 1, 1], [0, 0, 2, 0, 0, 2, 1], [0, 1,
  0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 2, 0,
  0, 0, 1, 1], [0, 2, 0, 0, 0, 2, 1]]), ([1, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 2, 0, 1, 1, 1], [0, 0,
  2, 1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1]])]
theorem ok34 : FacetFamily.Ok 6 (A34.map fun a => (a, 1)) U34 ![12, 19, 19, 18, 24, 44] 36 4 S34 :=
  by decide +kernel
/-- The facet family of the class 34. -/
noncomputable def F34 : FacetFamily 6 := FacetFamily.ofCheck (A34.map fun a => (a, 1)) U34 _ _ 4
  S34 ok34
/-- The packed raises of the exponents. -/
def As34 : List ℕ := [(nat_lit 300166674448384), (nat_lit 301266187190528), (nat_lit
  299135882297344), (nat_lit
  300235395039488), (nat_lit 299204602888448), (nat_lit 282578783371265), (nat_lit
  283678296113409), (nat_lit 281547991220225), (nat_lit 282647503962369), (nat_lit
  281616711811329), (nat_lit 282583079456768), (nat_lit 281552287305728), (nat_lit
  299067431194624), (nat_lit 282574756774146), (nat_lit 300166943936768), (nat_lit
  283674269516290), (nat_lit 281543964623106), (nat_lit 299136151785728), (nat_lit
  282643477365250), (nat_lit 281612685214210), (nat_lit 281479540117505), (nat_lit
  282579052859649), (nat_lit 281548260708609), (nat_lit 281483836203008), (nat_lit
  299067700683008), (nat_lit 282575026262530), (nat_lit 281544234111490), (nat_lit
  281479809605889), (nat_lit 581641651159056), (nat_lit 580610859008016), (nat_lit
  564053760081937), (nat_lit 563022967930897), (nat_lit 580542407905296), (nat_lit
  564049733484818), (nat_lit 563018941333778), (nat_lit 562954516828177)]
/-- The packed raises of all exponents. -/
def Es34 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 300166674448384)), ((nat_lit 0), (nat_lit
  301266187190528)), ((nat_lit
  0), (nat_lit 299135882297344)), ((nat_lit 0), (nat_lit 300235395039488)), ((nat_lit 0), (nat_lit
  299204602888448)), ((nat_lit 0), (nat_lit 282578783371265)), ((nat_lit 0), (nat_lit
  283678296113409)), ((nat_lit 0), (nat_lit 281547991220225)), ((nat_lit 0), (nat_lit
  282647503962369)), ((nat_lit 0), (nat_lit 281616711811329)), ((nat_lit 0), (nat_lit
  282583079456768)), ((nat_lit 0), (nat_lit 281552287305728)), ((nat_lit 0), (nat_lit
  299067431194624)), ((nat_lit 0), (nat_lit 282574756774146)), ((nat_lit 0), (nat_lit
  300166943936768)), ((nat_lit 0), (nat_lit 283674269516290)), ((nat_lit 0), (nat_lit
  281543964623106)), ((nat_lit 0), (nat_lit 299136151785728)), ((nat_lit 0), (nat_lit
  282643477365250)), ((nat_lit 0), (nat_lit 281612685214210)), ((nat_lit 0), (nat_lit
  281479540117505)), ((nat_lit 0), (nat_lit 282579052859649)), ((nat_lit 0), (nat_lit
  281548260708609)), ((nat_lit 0), (nat_lit 281483836203008)), ((nat_lit 0), (nat_lit
  299067700683008)), ((nat_lit 0), (nat_lit 282575026262530)), ((nat_lit 0), (nat_lit
  281544234111490)), ((nat_lit 0), (nat_lit 281479809605889)), ((nat_lit 0), (nat_lit
  581641651159056)), ((nat_lit 0), (nat_lit 580610859008016)), ((nat_lit 0), (nat_lit
  564053760081937)), ((nat_lit 0), (nat_lit 563022967930897)), ((nat_lit 0), (nat_lit
  580542407905296)), ((nat_lit 0), (nat_lit 564049733484818)), ((nat_lit 0), (nat_lit
  563018941333778)), ((nat_lit 0), (nat_lit 562954516828177)), ((nat_lit 16777216), (nat_lit
  18691698856192)), ((nat_lit 16777216), (nat_lit 19791211598336)), ((nat_lit 16777216), (nat_lit
  17660906705152)), ((nat_lit 16777216), (nat_lit 18760419447296)), ((nat_lit 16777216), (nat_lit
  17729627296256)), ((nat_lit 16777216), (nat_lit 1103807779073)), ((nat_lit 16777216), (nat_lit
  2203320521217)), ((nat_lit 16777216), (nat_lit 73015628033)), ((nat_lit 16777216), (nat_lit
  1172528370177)), ((nat_lit 16777216), (nat_lit 141736219137)), ((nat_lit 16777216), (nat_lit
  1108103864576)), ((nat_lit 16777216), (nat_lit 77311713536)), ((nat_lit 16777216), (nat_lit
  17592455602432)), ((nat_lit 16777216), (nat_lit 1099781181954)), ((nat_lit 16777216), (nat_lit
  18691968344576)), ((nat_lit 16777216), (nat_lit 2199293924098)), ((nat_lit 16777216), (nat_lit
  68989030914)), ((nat_lit 16777216), (nat_lit 17661176193536)), ((nat_lit 16777216), (nat_lit
  1168501773058)), ((nat_lit 16777216), (nat_lit 137709622018)), ((nat_lit 16777216), (nat_lit
  4564525313)), ((nat_lit 16777216), (nat_lit 1104077267457)), ((nat_lit 16777216), (nat_lit
  73285116417)), ((nat_lit 16777216), (nat_lit 8860610816)), ((nat_lit 16777216), (nat_lit
  17592725090816)), ((nat_lit 16777216), (nat_lit 1100050670338)), ((nat_lit 16777216), (nat_lit
  69258519298)), ((nat_lit 16777216), (nat_lit 4834013697)), ((nat_lit 16777216), (nat_lit
  299067162824720)), ((nat_lit 16777216), (nat_lit 282574488404242)), ((nat_lit 16777216),
  (nat_lit 300166675566864)), ((nat_lit 16777216), (nat_lit 283674001146386)), ((nat_lit
  16777216), (nat_lit 281543696253202)), ((nat_lit 16777216), (nat_lit 299135883415824)),
  ((nat_lit 16777216), (nat_lit 282643208995346)), ((nat_lit 16777216), (nat_lit
  281612416844306)), ((nat_lit 16777216), (nat_lit 281479271747601)), ((nat_lit 16777216),
  (nat_lit 282578784489745)), ((nat_lit 16777216), (nat_lit 281547992338705)), ((nat_lit
  16777216), (nat_lit 281483567833104)), ((nat_lit 16777216), (nat_lit 281475245150482)),
  ((nat_lit 16777216), (nat_lit 299067432313104)), ((nat_lit 16777216), (nat_lit
  282574757892626)), ((nat_lit 16777216), (nat_lit 281543965741586)), ((nat_lit 16777216),
  (nat_lit 281479541235985)), ((nat_lit 16777216), (nat_lit 281475514638866)), ((nat_lit
  16777216), (nat_lit 580542139535392)), ((nat_lit 16777216), (nat_lit 564049465114914)),
  ((nat_lit 16777216), (nat_lit 563018672963874)), ((nat_lit 16777216), (nat_lit
  562954248458273)), ((nat_lit 16777216), (nat_lit 562950221861154)), ((nat_lit 33554432),
  (nat_lit 17592187232528)), ((nat_lit 33554432), (nat_lit 1099512812050)), ((nat_lit 33554432),
  (nat_lit 18691699974672)), ((nat_lit 33554432), (nat_lit 2199025554194)), ((nat_lit 33554432),
  (nat_lit 68720661010)), ((nat_lit 33554432), (nat_lit 17660907823632)), ((nat_lit 33554432),
  (nat_lit 1168233403154)), ((nat_lit 33554432), (nat_lit 137441252114)), ((nat_lit 33554432),
  (nat_lit 4296155409)), ((nat_lit 33554432), (nat_lit 1103808897553)), ((nat_lit 33554432),
  (nat_lit 73016746513)), ((nat_lit 33554432), (nat_lit 8592240912)), ((nat_lit 33554432),
  (nat_lit 269558290)), ((nat_lit 33554432), (nat_lit 17592456720912)), ((nat_lit 33554432),
  (nat_lit 1099782300434)), ((nat_lit 33554432), (nat_lit 68990149394)), ((nat_lit 33554432),
  (nat_lit 4565643793)), ((nat_lit 33554432), (nat_lit 539046674)), ((nat_lit 33554432), (nat_lit
  281474976780578)), ((nat_lit 33554432), (nat_lit 299067163943200)), ((nat_lit 33554432),
  (nat_lit 282574489522722)), ((nat_lit 33554432), (nat_lit 281543697371682)), ((nat_lit
  33554432), (nat_lit 281479272866081)), ((nat_lit 33554432), (nat_lit 281475246268962)),
  ((nat_lit 33554432), (nat_lit 562949953491250)), ((nat_lit 50331648), (nat_lit 1188386)),
  ((nat_lit 50331648), (nat_lit 17592188351008)), ((nat_lit 50331648), (nat_lit 1099513930530)),
  ((nat_lit 50331648), (nat_lit 68721779490)), ((nat_lit 50331648), (nat_lit 4297273889)),
  ((nat_lit 50331648), (nat_lit 270676770)), ((nat_lit 50331648), (nat_lit 281474977899058)),
  ((nat_lit 67108864), (nat_lit 2306866))]
/-- The packed raises of the exponents of numerators. -/
def Et34 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 18691698856192)), ((nat_lit 16777216),
  (nat_lit 19791211598336)),
  ((nat_lit 16777216), (nat_lit 17660906705152)), ((nat_lit 16777216), (nat_lit 18760419447296)),
  ((nat_lit 16777216), (nat_lit 17729627296256)), ((nat_lit 16777216), (nat_lit 1103807779073)),
  ((nat_lit 16777216), (nat_lit 2203320521217)), ((nat_lit 16777216), (nat_lit 73015628033)),
  ((nat_lit 16777216), (nat_lit 1172528370177)), ((nat_lit 16777216), (nat_lit 141736219137)),
  ((nat_lit 16777216), (nat_lit 1108103864576)), ((nat_lit 16777216), (nat_lit 77311713536)),
  ((nat_lit 16777216), (nat_lit 17592455602432)), ((nat_lit 16777216), (nat_lit 1099781181954)),
  ((nat_lit 16777216), (nat_lit 18691968344576)), ((nat_lit 16777216), (nat_lit 2199293924098)),
  ((nat_lit 16777216), (nat_lit 68989030914)), ((nat_lit 16777216), (nat_lit 17661176193536)),
  ((nat_lit 16777216), (nat_lit 1168501773058)), ((nat_lit 16777216), (nat_lit 137709622018)),
  ((nat_lit 16777216), (nat_lit 4564525313)), ((nat_lit 16777216), (nat_lit 1104077267457)),
  ((nat_lit 16777216), (nat_lit 73285116417)), ((nat_lit 16777216), (nat_lit 8860610816)),
  ((nat_lit 16777216), (nat_lit 17592725090816)), ((nat_lit 16777216), (nat_lit 1100050670338)),
  ((nat_lit 16777216), (nat_lit 69258519298)), ((nat_lit 16777216), (nat_lit 4834013697)),
  ((nat_lit 16777216), (nat_lit 299067162824720)), ((nat_lit 16777216), (nat_lit
  282574488404242)), ((nat_lit 16777216), (nat_lit 300166675566864)), ((nat_lit 16777216),
  (nat_lit 283674001146386)), ((nat_lit 16777216), (nat_lit 281543696253202)), ((nat_lit
  16777216), (nat_lit 299135883415824)), ((nat_lit 16777216), (nat_lit 282643208995346)),
  ((nat_lit 16777216), (nat_lit 281612416844306)), ((nat_lit 16777216), (nat_lit
  281479271747601)), ((nat_lit 16777216), (nat_lit 282578784489745)), ((nat_lit 16777216),
  (nat_lit 281547992338705)), ((nat_lit 16777216), (nat_lit 281483567833104)), ((nat_lit
  16777216), (nat_lit 281475245150482)), ((nat_lit 16777216), (nat_lit 299067432313104)),
  ((nat_lit 16777216), (nat_lit 282574757892626)), ((nat_lit 16777216), (nat_lit
  281543965741586)), ((nat_lit 16777216), (nat_lit 281479541235985)), ((nat_lit 16777216),
  (nat_lit 281475514638866)), ((nat_lit 16777216), (nat_lit 580542139535392)), ((nat_lit
  16777216), (nat_lit 564049465114914)), ((nat_lit 16777216), (nat_lit 563018672963874)),
  ((nat_lit 16777216), (nat_lit 562954248458273)), ((nat_lit 16777216), (nat_lit
  562950221861154)), ((nat_lit 33554432), (nat_lit 17592187232528)), ((nat_lit 33554432), (nat_lit
  1099512812050)), ((nat_lit 33554432), (nat_lit 18691699974672)), ((nat_lit 33554432), (nat_lit
  2199025554194)), ((nat_lit 33554432), (nat_lit 68720661010)), ((nat_lit 33554432), (nat_lit
  17660907823632)), ((nat_lit 33554432), (nat_lit 1168233403154)), ((nat_lit 33554432), (nat_lit
  137441252114)), ((nat_lit 33554432), (nat_lit 4296155409)), ((nat_lit 33554432), (nat_lit
  1103808897553)), ((nat_lit 33554432), (nat_lit 73016746513)), ((nat_lit 33554432), (nat_lit
  8592240912)), ((nat_lit 33554432), (nat_lit 269558290)), ((nat_lit 33554432), (nat_lit
  17592456720912)), ((nat_lit 33554432), (nat_lit 1099782300434)), ((nat_lit 33554432), (nat_lit
  68990149394)), ((nat_lit 33554432), (nat_lit 4565643793)), ((nat_lit 33554432), (nat_lit
  539046674)), ((nat_lit 33554432), (nat_lit 281474976780578)), ((nat_lit 33554432), (nat_lit
  299067163943200)), ((nat_lit 33554432), (nat_lit 282574489522722)), ((nat_lit 33554432),
  (nat_lit 281543697371682)), ((nat_lit 33554432), (nat_lit 281479272866081)), ((nat_lit
  33554432), (nat_lit 281475246268962)), ((nat_lit 33554432), (nat_lit 562949953491250)),
  ((nat_lit 50331648), (nat_lit 1188386)), ((nat_lit 50331648), (nat_lit 17592188351008)),
  ((nat_lit 50331648), (nat_lit 1099513930530)), ((nat_lit 50331648), (nat_lit 68721779490)),
  ((nat_lit 50331648), (nat_lit 4297273889)), ((nat_lit 50331648), (nat_lit 270676770)), ((nat_lit
  50331648), (nat_lit 281474977899058)), ((nat_lit 67108864), (nat_lit 2306866))]
/-- The rows as pairs of natural numbers. -/
def V34 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C34 : Cols := ⟨[(nat_lit 1298074214633705755338119967670270), (nat_lit
  1267650600227077606991515877376),
  (nat_lit 1237940038133585769711796224), (nat_lit 1208924667820125060071423), (nat_lit
  1179439825113786089472), (nat_lit 1329227995784915871750885555673498624), (nat_lit
  4609433118027283458), (nat_lit 1127000493261824)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 17592187162622),
  (nat_lit 1099512742144), (nat_lit 68720591104), (nat_lit 4296085503), (nat_lit 269488384),
  (nat_lit 281474976710672), (nat_lit 0), (nat_lit 1118480)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2167054), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
