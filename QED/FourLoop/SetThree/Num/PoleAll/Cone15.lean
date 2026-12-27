/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 41 to 42 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 41: 6 lines -/

/-- The exponents of the class 41. -/
noncomputable def A41 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69889), (nat_lit 69904), (nat_lit 73729),
  (nat_lit 73744), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184),
  (nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104),
  (nat_lit 1052673), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052929), (nat_lit 1052944),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384),
  (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464),
  (nat_lit 1122304), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424),
  (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 41 with the total power of the variables off the face, packed. -/
def tE41 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf))) (nat_lit
  69889) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 73729)
  (nat_lit 0) (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf)) (nat_lit 131329) (nat_lit 0) (.node
  (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) (.node .leaf
  (nat_lit 135184) (nat_lit 0) .leaf)))) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node .leaf (nat_lit
  1049089) (nat_lit 0) .leaf)) (nat_lit 1049104) (nat_lit 0) (.node (.node .leaf (nat_lit 1052673)
  (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) (.node .leaf (nat_lit 1052704) (nat_lit 0)
  .leaf))) (nat_lit 1052929) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052944) (nat_lit 0)
  .leaf) (nat_lit 1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf)) (nat_lit
  1114368) (nat_lit 0) (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384)
  (nat_lit 0) (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf))))) (nat_lit 1118208) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224)
  (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)) (nat_lit 1122304) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0) (.node
  .leaf (nat_lit 2097409) (nat_lit 0) .leaf))) (nat_lit 2097424) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit
  2162944) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) (.node .leaf (nat_lit 16777504)
  (nat_lit 0) .leaf)))) (nat_lit 16777729) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16777744) (nat_lit 0) .leaf) (nat_lit 16781313) (nat_lit 0) (.node .leaf (nat_lit 16781328)
  (nat_lit 0) .leaf)) (nat_lit 16781344) (nat_lit 0) (.node (.node .leaf (nat_lit 16781569)
  (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit 16785409) (nat_lit 0)
  .leaf))) (nat_lit 16785424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842753) (nat_lit
  0) .leaf) (nat_lit 16842768) (nat_lit 0) (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf))
  (nat_lit 16843008) (nat_lit 0) (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)
  (nat_lit 16843024) (nat_lit 0) (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf)))))) (nat_lit
  16846848) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16846849)
  (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) (.node
  .leaf (nat_lit 16850944) (nat_lit 0) .leaf)) (nat_lit 16908289) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) (.node .leaf (nat_lit
  16912384) (nat_lit 0) .leaf))) (nat_lit 17825793) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) (.node .leaf (nat_lit
  17826048) (nat_lit 0) .leaf)) (nat_lit 17826049) (nat_lit 0) (.node (.node .leaf (nat_lit
  17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) (.node .leaf (nat_lit 17829888)
  (nat_lit 0) .leaf)))) (nat_lit 17829889) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) (.node .leaf (nat_lit 17833984)
  (nat_lit 0) .leaf)) (nat_lit 17891328) (nat_lit 0) (.node (.node .leaf (nat_lit 17891329)
  (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit 17891584) (nat_lit 0)
  .leaf))) (nat_lit 17895424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17956864) (nat_lit
  0) .leaf) (nat_lit 18874369) (nat_lit 0) (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf))
  (nat_lit 18874624) (nat_lit 0) (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf)
  (nat_lit 18939904) (nat_lit 0) (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf))))) (nat_lit
  33554448) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33554464) (nat_lit 0)
  .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf))
  (nat_lit 33554704) (nat_lit 0) (.node (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf)
  (nat_lit 33558528) (nat_lit 0) (.node .leaf (nat_lit 33558529) (nat_lit 0) .leaf))) (nat_lit
  33558544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558784) (nat_lit 0) .leaf) (nat_lit
  33562624) (nat_lit 0) (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf)) (nat_lit 33619969)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33620224)
  (nat_lit 0) (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf)))) (nat_lit 33685504) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 34603008) (nat_lit 0) .leaf) (nat_lit 34603009)
  (nat_lit 0) (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf)) (nat_lit 34603264) (nat_lit 0)
  (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) (.node
  .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit 50331648) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf
  (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf
  (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit
  67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E41 : List (List ℕ) := (keysK tE41).map (digsK 7)
/-- The rows of the class 41, with the losses. -/
def U41 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 0, 0,
  -1, 1], [1, 1, 0, 0, 0,
  1, -1, 1], [1, 1, 0, 0, 1, 0, -1, 1], [1, 1, 0, 0, 1, 1, -2, 1], [-1, -1, -1, -1, -1, -1, 4],
  [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0,
  1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 41. -/
def S41 : List (List ℤ × List (List ℤ)) := [([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 0, 1], [0,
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
  1, 0, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1]]), ([0, 0, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0,
  0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 2, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0,
  1, 0, 2, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0,
  1, 2, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 2, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0,
  2, 0, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 2,
  0, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0,
  1]])]
theorem ok41 : FacetFamily.Ok 6 (A41.map fun a => (a, 1)) U41 ![16, 24, 30, 30, 35, 35] 45 4 S41 :=
  by decide +kernel
/-- The facet family of the class 41. -/
noncomputable def F41 : FacetFamily 6 := FacetFamily.ofCheck (A41.map fun a => (a, 1)) U41 _ _ 4
  S41 ok41
/-- The packed raises of the exponents. -/
def As41 : List ℕ := [(nat_lit 282578783371264), (nat_lit 18695992705025), (nat_lit
  36288179867648), (nat_lit
  283678294999296), (nat_lit 19795504333057), (nat_lit 281547991220224), (nat_lit 17665200553985),
  (nat_lit 35257387716608), (nat_lit 282647502848256), (nat_lit 18764712182017), (nat_lit
  281616710697216), (nat_lit 17733920030977), (nat_lit 282583079452688), (nat_lit 18700288786449),
  (nat_lit 281552287301648), (nat_lit 17669496635409), (nat_lit 282574756777984), (nat_lit
  18691966111745), (nat_lit 36284153274368), (nat_lit 283674268406016), (nat_lit 19791477739777),
  (nat_lit 281543964626944), (nat_lit 17661173960705), (nat_lit 35253361123328), (nat_lit
  282643476254976), (nat_lit 18760685588737), (nat_lit 281612684103936), (nat_lit 17729893437697),
  (nat_lit 1104075030546), (nat_lit 282579052859408), (nat_lit 18696262193169), (nat_lit
  2203586658578), (nat_lit 73282879506), (nat_lit 281548260708368), (nat_lit 17665470042129),
  (nat_lit 1172794507538), (nat_lit 142002356498), (nat_lit 1108371111970), (nat_lit 77578960930),
  (nat_lit 282575026266128), (nat_lit 18692235599889), (nat_lit 281544234115088), (nat_lit
  17661443448849), (nat_lit 1104344518690), (nat_lit 73552367650)]
/-- The packed raises of all exponents. -/
def Es41 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 282578783371264)), ((nat_lit 0), (nat_lit
  18695992705025)), ((nat_lit
  0), (nat_lit 36288179867648)), ((nat_lit 0), (nat_lit 283678294999296)), ((nat_lit 0), (nat_lit
  19795504333057)), ((nat_lit 0), (nat_lit 281547991220224)), ((nat_lit 0), (nat_lit
  17665200553985)), ((nat_lit 0), (nat_lit 35257387716608)), ((nat_lit 0), (nat_lit
  282647502848256)), ((nat_lit 0), (nat_lit 18764712182017)), ((nat_lit 0), (nat_lit
  281616710697216)), ((nat_lit 0), (nat_lit 17733920030977)), ((nat_lit 0), (nat_lit
  282583079452688)), ((nat_lit 0), (nat_lit 18700288786449)), ((nat_lit 0), (nat_lit
  281552287301648)), ((nat_lit 0), (nat_lit 17669496635409)), ((nat_lit 0), (nat_lit
  282574756777984)), ((nat_lit 0), (nat_lit 18691966111745)), ((nat_lit 0), (nat_lit
  36284153274368)), ((nat_lit 0), (nat_lit 283674268406016)), ((nat_lit 0), (nat_lit
  19791477739777)), ((nat_lit 0), (nat_lit 281543964626944)), ((nat_lit 0), (nat_lit
  17661173960705)), ((nat_lit 0), (nat_lit 35253361123328)), ((nat_lit 0), (nat_lit
  282643476254976)), ((nat_lit 0), (nat_lit 18760685588737)), ((nat_lit 0), (nat_lit
  281612684103936)), ((nat_lit 0), (nat_lit 17729893437697)), ((nat_lit 0), (nat_lit
  1104075030546)), ((nat_lit 0), (nat_lit 282579052859408)), ((nat_lit 0), (nat_lit
  18696262193169)), ((nat_lit 0), (nat_lit 2203586658578)), ((nat_lit 0), (nat_lit 73282879506)),
  ((nat_lit 0), (nat_lit 281548260708368)), ((nat_lit 0), (nat_lit 17665470042129)), ((nat_lit 0),
  (nat_lit 1172794507538)), ((nat_lit 0), (nat_lit 142002356498)), ((nat_lit 0), (nat_lit
  1108371111970)), ((nat_lit 0), (nat_lit 77578960930)), ((nat_lit 0), (nat_lit 282575026266128)),
  ((nat_lit 0), (nat_lit 18692235599889)), ((nat_lit 0), (nat_lit 281544234115088)), ((nat_lit 0),
  (nat_lit 17661443448849)), ((nat_lit 0), (nat_lit 1104344518690)), ((nat_lit 0), (nat_lit
  73552367650)), ((nat_lit 16777216), (nat_lit 282574488408320)), ((nat_lit 16777216), (nat_lit
  18691697742081)), ((nat_lit 16777216), (nat_lit 36283884904704)), ((nat_lit 16777216), (nat_lit
  283674000036352)), ((nat_lit 16777216), (nat_lit 19791209370113)), ((nat_lit 16777216), (nat_lit
  281543696257280)), ((nat_lit 16777216), (nat_lit 17660905591041)), ((nat_lit 16777216), (nat_lit
  35253092753664)), ((nat_lit 16777216), (nat_lit 282643207885312)), ((nat_lit 16777216), (nat_lit
  18760417219073)), ((nat_lit 16777216), (nat_lit 281612415734272)), ((nat_lit 16777216), (nat_lit
  17729625068033)), ((nat_lit 16777216), (nat_lit 281479272861712)), ((nat_lit 16777216), (nat_lit
  17596482195473)), ((nat_lit 16777216), (nat_lit 35188669358096)), ((nat_lit 16777216), (nat_lit
  1103806660882)), ((nat_lit 16777216), (nat_lit 282578784489744)), ((nat_lit 16777216), (nat_lit
  18695993823505)), ((nat_lit 16777216), (nat_lit 2203318288914)), ((nat_lit 16777216), (nat_lit
  73014509842)), ((nat_lit 16777216), (nat_lit 281547992338704)), ((nat_lit 16777216), (nat_lit
  17665201672465)), ((nat_lit 16777216), (nat_lit 1172526137874)), ((nat_lit 16777216), (nat_lit
  141733986834)), ((nat_lit 16777216), (nat_lit 281483568943136)), ((nat_lit 16777216), (nat_lit
  17600778276897)), ((nat_lit 16777216), (nat_lit 1108102742306)), ((nat_lit 16777216), (nat_lit
  77310591266)), ((nat_lit 16777216), (nat_lit 281475246268432)), ((nat_lit 16777216), (nat_lit
  17592455602193)), ((nat_lit 16777216), (nat_lit 35184642764816)), ((nat_lit 16777216), (nat_lit
  1099780067602)), ((nat_lit 16777216), (nat_lit 282574757896464)), ((nat_lit 16777216), (nat_lit
  18691967230225)), ((nat_lit 16777216), (nat_lit 2199291695634)), ((nat_lit 16777216), (nat_lit
  68987916562)), ((nat_lit 16777216), (nat_lit 281543965745424)), ((nat_lit 16777216), (nat_lit
  17661175079185)), ((nat_lit 16777216), (nat_lit 1168499544594)), ((nat_lit 16777216), (nat_lit
  137707393554)), ((nat_lit 16777216), (nat_lit 4564520994)), ((nat_lit 16777216), (nat_lit
  281479542349856)), ((nat_lit 16777216), (nat_lit 17596751683617)), ((nat_lit 16777216), (nat_lit
  1104076149026)), ((nat_lit 16777216), (nat_lit 73283997986)), ((nat_lit 16777216), (nat_lit
  8860602418)), ((nat_lit 16777216), (nat_lit 281475515756576)), ((nat_lit 16777216), (nat_lit
  17592725090337)), ((nat_lit 16777216), (nat_lit 1100049555746)), ((nat_lit 16777216), (nat_lit
  69257404706)), ((nat_lit 16777216), (nat_lit 4834009138)), ((nat_lit 33554432), (nat_lit
  281474977898768)), ((nat_lit 33554432), (nat_lit 17592187232529)), ((nat_lit 33554432), (nat_lit
  35184374395152)), ((nat_lit 33554432), (nat_lit 1099511697938)), ((nat_lit 33554432), (nat_lit
  282574489526800)), ((nat_lit 33554432), (nat_lit 18691698860561)), ((nat_lit 33554432), (nat_lit
  2199023325970)), ((nat_lit 33554432), (nat_lit 68719546898)), ((nat_lit 33554432), (nat_lit
  281543697375760)), ((nat_lit 33554432), (nat_lit 17660906709521)), ((nat_lit 33554432), (nat_lit
  1168231174930)), ((nat_lit 33554432), (nat_lit 137439023890)), ((nat_lit 33554432), (nat_lit
  4296151330)), ((nat_lit 33554432), (nat_lit 281479273980192)), ((nat_lit 33554432), (nat_lit
  17596483313953)), ((nat_lit 33554432), (nat_lit 1103807779362)), ((nat_lit 33554432), (nat_lit
  73015628322)), ((nat_lit 33554432), (nat_lit 8592232754)), ((nat_lit 33554432), (nat_lit
  269558050)), ((nat_lit 33554432), (nat_lit 281475247386912)), ((nat_lit 33554432), (nat_lit
  17592456720673)), ((nat_lit 33554432), (nat_lit 1099781186082)), ((nat_lit 33554432), (nat_lit
  68989035042)), ((nat_lit 33554432), (nat_lit 4565639474)), ((nat_lit 33554432), (nat_lit
  539046194)), ((nat_lit 50331648), (nat_lit 1188386)), ((nat_lit 50331648), (nat_lit
  281474979017248)), ((nat_lit 50331648), (nat_lit 17592188351009)), ((nat_lit 50331648), (nat_lit
  1099512816418)), ((nat_lit 50331648), (nat_lit 68720665378)), ((nat_lit 50331648), (nat_lit
  4297269810)), ((nat_lit 50331648), (nat_lit 270676530)), ((nat_lit 67108864), (nat_lit
  2306866))]
/-- The packed raises of the exponents of numerators. -/
def Et41 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 282574488408320)), ((nat_lit 16777216),
  (nat_lit
  18691697742081)), ((nat_lit 16777216), (nat_lit 36283884904704)), ((nat_lit 16777216), (nat_lit
  283674000036352)), ((nat_lit 16777216), (nat_lit 19791209370113)), ((nat_lit 16777216), (nat_lit
  281543696257280)), ((nat_lit 16777216), (nat_lit 17660905591041)), ((nat_lit 16777216), (nat_lit
  35253092753664)), ((nat_lit 16777216), (nat_lit 282643207885312)), ((nat_lit 16777216), (nat_lit
  18760417219073)), ((nat_lit 16777216), (nat_lit 281612415734272)), ((nat_lit 16777216), (nat_lit
  17729625068033)), ((nat_lit 16777216), (nat_lit 281479272861712)), ((nat_lit 16777216), (nat_lit
  17596482195473)), ((nat_lit 16777216), (nat_lit 35188669358096)), ((nat_lit 16777216), (nat_lit
  1103806660882)), ((nat_lit 16777216), (nat_lit 282578784489744)), ((nat_lit 16777216), (nat_lit
  18695993823505)), ((nat_lit 16777216), (nat_lit 2203318288914)), ((nat_lit 16777216), (nat_lit
  73014509842)), ((nat_lit 16777216), (nat_lit 281547992338704)), ((nat_lit 16777216), (nat_lit
  17665201672465)), ((nat_lit 16777216), (nat_lit 1172526137874)), ((nat_lit 16777216), (nat_lit
  141733986834)), ((nat_lit 16777216), (nat_lit 281483568943136)), ((nat_lit 16777216), (nat_lit
  17600778276897)), ((nat_lit 16777216), (nat_lit 1108102742306)), ((nat_lit 16777216), (nat_lit
  77310591266)), ((nat_lit 16777216), (nat_lit 281475246268432)), ((nat_lit 16777216), (nat_lit
  17592455602193)), ((nat_lit 16777216), (nat_lit 35184642764816)), ((nat_lit 16777216), (nat_lit
  1099780067602)), ((nat_lit 16777216), (nat_lit 282574757896464)), ((nat_lit 16777216), (nat_lit
  18691967230225)), ((nat_lit 16777216), (nat_lit 2199291695634)), ((nat_lit 16777216), (nat_lit
  68987916562)), ((nat_lit 16777216), (nat_lit 281543965745424)), ((nat_lit 16777216), (nat_lit
  17661175079185)), ((nat_lit 16777216), (nat_lit 1168499544594)), ((nat_lit 16777216), (nat_lit
  137707393554)), ((nat_lit 16777216), (nat_lit 4564520994)), ((nat_lit 16777216), (nat_lit
  281479542349856)), ((nat_lit 16777216), (nat_lit 17596751683617)), ((nat_lit 16777216), (nat_lit
  1104076149026)), ((nat_lit 16777216), (nat_lit 73283997986)), ((nat_lit 16777216), (nat_lit
  8860602418)), ((nat_lit 16777216), (nat_lit 281475515756576)), ((nat_lit 16777216), (nat_lit
  17592725090337)), ((nat_lit 16777216), (nat_lit 1100049555746)), ((nat_lit 16777216), (nat_lit
  69257404706)), ((nat_lit 16777216), (nat_lit 4834009138)), ((nat_lit 33554432), (nat_lit
  281474977898768)), ((nat_lit 33554432), (nat_lit 17592187232529)), ((nat_lit 33554432), (nat_lit
  35184374395152)), ((nat_lit 33554432), (nat_lit 1099511697938)), ((nat_lit 33554432), (nat_lit
  282574489526800)), ((nat_lit 33554432), (nat_lit 18691698860561)), ((nat_lit 33554432), (nat_lit
  2199023325970)), ((nat_lit 33554432), (nat_lit 68719546898)), ((nat_lit 33554432), (nat_lit
  281543697375760)), ((nat_lit 33554432), (nat_lit 17660906709521)), ((nat_lit 33554432), (nat_lit
  1168231174930)), ((nat_lit 33554432), (nat_lit 137439023890)), ((nat_lit 33554432), (nat_lit
  4296151330)), ((nat_lit 33554432), (nat_lit 281479273980192)), ((nat_lit 33554432), (nat_lit
  17596483313953)), ((nat_lit 33554432), (nat_lit 1103807779362)), ((nat_lit 33554432), (nat_lit
  73015628322)), ((nat_lit 33554432), (nat_lit 8592232754)), ((nat_lit 33554432), (nat_lit
  269558050)), ((nat_lit 33554432), (nat_lit 281475247386912)), ((nat_lit 33554432), (nat_lit
  17592456720673)), ((nat_lit 33554432), (nat_lit 1099781186082)), ((nat_lit 33554432), (nat_lit
  68989035042)), ((nat_lit 33554432), (nat_lit 4565639474)), ((nat_lit 33554432), (nat_lit
  539046194)), ((nat_lit 50331648), (nat_lit 1188386)), ((nat_lit 50331648), (nat_lit
  281474979017248)), ((nat_lit 50331648), (nat_lit 17592188351009)), ((nat_lit 50331648), (nat_lit
  1099512816418)), ((nat_lit 50331648), (nat_lit 68720665378)), ((nat_lit 50331648), (nat_lit
  4297269810)), ((nat_lit 50331648), (nat_lit 270676530)), ((nat_lit 67108864), (nat_lit
  2306866))]
/-- The rows as pairs of natural numbers. -/
def V41 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C41 : Cols := ⟨[(nat_lit 1329227995784915871752012556165709822), (nat_lit
  1298074214633705755338119967670271),
  (nat_lit 1267650600227076479992097406976), (nat_lit 1237940038132458770293325824), (nat_lit
  1208924667820123986330624), (nat_lit 1179439825113785041920), (nat_lit 4609433118027283458),
  (nat_lit 1127000493261824)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 281474977828862), (nat_lit 17592187162623),
  (nat_lit 1099511628032), (nat_lit 68719476992), (nat_lit 4296081424), (nat_lit 269488144),
  (nat_lit 0), (nat_lit 1118480)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 2167054), (nat_lit 0)]⟩
/-! ### The class 42: 6 lines -/

/-- The exponents of the class 42. -/
noncomputable def A42 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit
  65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 131329), (nat_lit 131344), (nat_lit 135424), (nat_lit
  1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit
  1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1114113), (nat_lit 1114114), (nat_lit
  1114128), (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit
  1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit
  1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2101249), (nat_lit
  2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit
  2166784)].map (digsK 6)
/-- The exponents of the class 42 with the total power of the variables off the face, packed. -/
def tE42 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf)) (nat_lit 4384) (nat_lit 0) (.node (.node .leaf (nat_lit 65793) (nat_lit 0)
  .leaf) (nat_lit 65794) (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit
  65809) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69888)
  (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)) (nat_lit 69904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node .leaf
  (nat_lit 135424) (nat_lit 0) .leaf)))) (nat_lit 1052673) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit
  1052689) (nat_lit 0) (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf)) (nat_lit 1052928)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit
  0) (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf))) (nat_lit 1114114) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit 0) (.node
  .leaf (nat_lit 1114144) (nat_lit 0) .leaf)) (nat_lit 1114368) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) (.node .leaf (nat_lit
  1118208) (nat_lit 0) .leaf))))) (nat_lit 1118209) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit
  1179649) (nat_lit 0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)) (nat_lit 1179904)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit
  0) (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf))) (nat_lit 2101504) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node
  .leaf (nat_lit 2162944) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit 16777474) (nat_lit 0) (.node .leaf (nat_lit
  16777488) (nat_lit 0) .leaf)))) (nat_lit 16777489) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16777504) (nat_lit 0) .leaf) (nat_lit 16781313) (nat_lit 0) (.node .leaf (nat_lit
  16781314) (nat_lit 0) .leaf)) (nat_lit 16781328) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781329) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node .leaf (nat_lit 16781568)
  (nat_lit 0) .leaf))) (nat_lit 16781569) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16781584) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) (.node .leaf (nat_lit 16842754)
  (nat_lit 0) .leaf)) (nat_lit 16842768) (nat_lit 0) (.node (.node .leaf (nat_lit 16842769)
  (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) (.node .leaf (nat_lit 16843008) (nat_lit 0)
  .leaf)))))) (nat_lit 16843009) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit
  16846849) (nat_lit 0) (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf)) (nat_lit 16847104)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304)
  (nat_lit 0) (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf))) (nat_lit 16912384) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825794) (nat_lit 0)
  (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf)) (nat_lit 17825809) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17825824) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit 0) (.node .leaf (nat_lit
  17826049) (nat_lit 0) .leaf)))) (nat_lit 17826064) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit 0) (.node (.node .leaf (nat_lit
  17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) (.node .leaf (nat_lit 17891344)
  (nat_lit 0) .leaf))) (nat_lit 17891584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) (.node .leaf (nat_lit 18874369)
  (nat_lit 0) .leaf)) (nat_lit 18874384) (nat_lit 0) (.node (.node .leaf (nat_lit 18874624)
  (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node .leaf (nat_lit 18939904) (nat_lit 0)
  .leaf))))) (nat_lit 33554433) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 33554434) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) .leaf) (nat_lit 33554449)
  (nat_lit 0) (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf)) (nat_lit 33554688) (nat_lit 0)
  (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33554704) (nat_lit 0) (.node
  .leaf (nat_lit 33558528) (nat_lit 0) .leaf))) (nat_lit 33558529) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0) (.node .leaf
  (nat_lit 33619968) (nat_lit 0) .leaf)) (nat_lit 33619969) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node .leaf (nat_lit
  33624064) (nat_lit 0) .leaf)))) (nat_lit 33685504) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 34603008) (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) (.node .leaf (nat_lit
  34603024) (nat_lit 0) .leaf)) (nat_lit 34603264) (nat_lit 0) (.node (.node .leaf (nat_lit
  34607104) (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584)
  (nat_lit 0) .leaf))) (nat_lit 50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904)
  (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit 50397184)
  (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0)
  .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E42 : List (List ℕ) := (keysK tE42).map (digsK 7)
/-- The rows of the class 42, with the losses. -/
def U42 : List (List ℤ) := [[0, 0, -1, 0, 0, 0, 1], [0, 0, 0, -1, 0, 0, 1], [0, 0, 0, 1, 1, 0, -1,
  1], [0, 0, 1, 0, 0, 1,
  -1, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1,
  1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 42. -/
def S42 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 1], [0,
  0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 3, 0, 1],
  [0, 0, 1, 3, 0, 0, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 1, 0, 0, 0, 1]]), ([0, 0, 1, 0, 0, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 0, 1, 1]]), ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 0, 3,
  1], [0, 0, 0, 1, 2, 1, 1], [0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1, 0, 0, 2, 1, 1],
  [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 2, 1, 1]]), ([1, 1, 1, 1, 0, 1, -2,
  1], [[0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 0, 1],
  [0, 1, 1, 0, 0, 0, 1], [0, 1, 1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1, 0, 2, 0, 1]]),
  ([0, 0, 0, -1, 0, 0, 1], [[0, 0, 1, 1, 0, 2, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 1, 0, 0, 1],
  [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 1, 0, 0, 1]]), ([0, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 1, 0, 1, 1,
  1], [0, 0, 1, 0, 1, 2, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 1, 0, 1, 0, 1],
  [0, 2, 0, 0, 1, 1, 1], [0, 2, 1, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1,
  0, 1, 0, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1],
  [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [1,
  0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 1, 0, 1, 1],
  [0, 0, 1, 1, 1, 0, 1], [0, 1, 1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 0, 1]])]
theorem ok42 : FacetFamily.Ok 6 (A42.map fun a => (a, 1)) U42 ![24, 24, 26, 26, 38, 38] 47 4 S42 :=
  by decide +kernel
/-- The facet family of the class 42. -/
noncomputable def F42 : FacetFamily 6 := FacetFamily.ofCheck (A42.map fun a => (a, 1)) U42 _ _ 4
  S42 ok42
/-- The packed raises of the exponents. -/
def As42 : List ℕ := [(nat_lit 282643225772032), (nat_lit 564118488809472), (nat_lit
  18760435105792), (nat_lit
  300235698143232), (nat_lit 36352907476992), (nat_lit 4786174132551696), (nat_lit
  5067649395589136), (nat_lit 4522291341885456), (nat_lit 4803766604922896), (nat_lit
  4539883814256656), (nat_lit 4504767875318016), (nat_lit 4786243138355456), (nat_lit
  4522360347689216), (nat_lit 9289774045135120), (nat_lit 9025891254468880), (nat_lit
  9008367787901440), (nat_lit 72339137735229441), (nat_lit 72620612998266881), (nat_lit
  72075254944563201), (nat_lit 72356730207600641), (nat_lit 72092847416934401), (nat_lit
  72058762270150656), (nat_lit 72340237533188096), (nat_lit 72076354742521856), (nat_lit
  76842668642009105), (nat_lit 77124143905046545), (nat_lit 76578785851342865), (nat_lit
  76860261114380305), (nat_lit 76596378323714065), (nat_lit 76562293176930320), (nat_lit
  76843768439967760), (nat_lit 76579885649301520), (nat_lit 76561262384775425), (nat_lit
  76842737647812865), (nat_lit 76578854857146625), (nat_lit 76562362182734080), (nat_lit
  81346268554592529), (nat_lit 81082385763926289), (nat_lit 81065893089513744), (nat_lit
  81064862297358849), (nat_lit 144396732042645505), (nat_lit 144132849251979265), (nat_lit
  144116356577566720), (nat_lit 148900262949425169), (nat_lit 148636380158758929), (nat_lit
  148619887484346384), (nat_lit 148618856692191489)]
/-- The packed raises of all exponents. -/
def Es42 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 282643225772032)), ((nat_lit 0), (nat_lit
  564118488809472)), ((nat_lit
  0), (nat_lit 18760435105792)), ((nat_lit 0), (nat_lit 300235698143232)), ((nat_lit 0), (nat_lit
  36352907476992)), ((nat_lit 0), (nat_lit 4786174132551696)), ((nat_lit 0), (nat_lit
  5067649395589136)), ((nat_lit 0), (nat_lit 4522291341885456)), ((nat_lit 0), (nat_lit
  4803766604922896)), ((nat_lit 0), (nat_lit 4539883814256656)), ((nat_lit 0), (nat_lit
  4504767875318016)), ((nat_lit 0), (nat_lit 4786243138355456)), ((nat_lit 0), (nat_lit
  4522360347689216)), ((nat_lit 0), (nat_lit 9289774045135120)), ((nat_lit 0), (nat_lit
  9025891254468880)), ((nat_lit 0), (nat_lit 9008367787901440)), ((nat_lit 0), (nat_lit
  72339137735229441)), ((nat_lit 0), (nat_lit 72620612998266881)), ((nat_lit 0), (nat_lit
  72075254944563201)), ((nat_lit 0), (nat_lit 72356730207600641)), ((nat_lit 0), (nat_lit
  72092847416934401)), ((nat_lit 0), (nat_lit 72058762270150656)), ((nat_lit 0), (nat_lit
  72340237533188096)), ((nat_lit 0), (nat_lit 72076354742521856)), ((nat_lit 0), (nat_lit
  76842668642009105)), ((nat_lit 0), (nat_lit 77124143905046545)), ((nat_lit 0), (nat_lit
  76578785851342865)), ((nat_lit 0), (nat_lit 76860261114380305)), ((nat_lit 0), (nat_lit
  76596378323714065)), ((nat_lit 0), (nat_lit 76562293176930320)), ((nat_lit 0), (nat_lit
  76843768439967760)), ((nat_lit 0), (nat_lit 76579885649301520)), ((nat_lit 0), (nat_lit
  76561262384775425)), ((nat_lit 0), (nat_lit 76842737647812865)), ((nat_lit 0), (nat_lit
  76578854857146625)), ((nat_lit 0), (nat_lit 76562362182734080)), ((nat_lit 0), (nat_lit
  81346268554592529)), ((nat_lit 0), (nat_lit 81082385763926289)), ((nat_lit 0), (nat_lit
  81065893089513744)), ((nat_lit 0), (nat_lit 81064862297358849)), ((nat_lit 0), (nat_lit
  144396732042645505)), ((nat_lit 0), (nat_lit 144132849251979265)), ((nat_lit 0), (nat_lit
  144116356577566720)), ((nat_lit 0), (nat_lit 148900262949425169)), ((nat_lit 0), (nat_lit
  148636380158758929)), ((nat_lit 0), (nat_lit 148619887484346384)), ((nat_lit 0), (nat_lit
  148618856692191489)), ((nat_lit 16777216), (nat_lit 282574506299408)), ((nat_lit 16777216),
  (nat_lit 564049769336848)), ((nat_lit 16777216), (nat_lit 18691715633168)), ((nat_lit 16777216),
  (nat_lit 300166978670608)), ((nat_lit 16777216), (nat_lit 36284188004368)), ((nat_lit 16777216),
  (nat_lit 281543714144513)), ((nat_lit 16777216), (nat_lit 563018977181953)), ((nat_lit
  16777216), (nat_lit 17660923478273)), ((nat_lit 16777216), (nat_lit 299136186515713)), ((nat_lit
  16777216), (nat_lit 35253395849473)), ((nat_lit 16777216), (nat_lit 1168249065728)), ((nat_lit
  16777216), (nat_lit 282643512103168)), ((nat_lit 16777216), (nat_lit 18760721436928)), ((nat_lit
  16777216), (nat_lit 4785074620924177)), ((nat_lit 16777216), (nat_lit 5066549883961617)),
  ((nat_lit 16777216), (nat_lit 4521191830257937)), ((nat_lit 16777216), (nat_lit
  4802667093295377)), ((nat_lit 16777216), (nat_lit 4538784302629137)), ((nat_lit 16777216),
  (nat_lit 4504699155845392)), ((nat_lit 16777216), (nat_lit 4786174418882832)), ((nat_lit
  16777216), (nat_lit 4522291628216592)), ((nat_lit 16777216), (nat_lit 4503668363690497)),
  ((nat_lit 16777216), (nat_lit 4785143626727937)), ((nat_lit 16777216), (nat_lit
  4521260836061697)), ((nat_lit 16777216), (nat_lit 4504768161649152)), ((nat_lit 16777216),
  (nat_lit 9288674533507601)), ((nat_lit 16777216), (nat_lit 9024791742841361)), ((nat_lit
  16777216), (nat_lit 9008299068428816)), ((nat_lit 16777216), (nat_lit 9007268276273921)),
  ((nat_lit 16777216), (nat_lit 72339069015756817)), ((nat_lit 16777216), (nat_lit
  72620544278794257)), ((nat_lit 16777216), (nat_lit 72075186225090577)), ((nat_lit 16777216),
  (nat_lit 72356661488128017)), ((nat_lit 16777216), (nat_lit 72092778697461777)), ((nat_lit
  16777216), (nat_lit 72058693550678032)), ((nat_lit 16777216), (nat_lit 72340168813715472)),
  ((nat_lit 16777216), (nat_lit 72076286023049232)), ((nat_lit 16777216), (nat_lit
  72057662758523137)), ((nat_lit 16777216), (nat_lit 72339138021560577)), ((nat_lit 16777216),
  (nat_lit 72075255230894337)), ((nat_lit 16777216), (nat_lit 72058762556481792)), ((nat_lit
  16777216), (nat_lit 76561193665302801)), ((nat_lit 16777216), (nat_lit 76842668928340241)),
  ((nat_lit 16777216), (nat_lit 76578786137674001)), ((nat_lit 16777216), (nat_lit
  76562293463261456)), ((nat_lit 16777216), (nat_lit 76561262671106561)), ((nat_lit 16777216),
  (nat_lit 81064793577886225)), ((nat_lit 16777216), (nat_lit 144396663323172881)), ((nat_lit
  16777216), (nat_lit 144132780532506641)), ((nat_lit 16777216), (nat_lit 144116287858094096)),
  ((nat_lit 16777216), (nat_lit 144115257065939201)), ((nat_lit 16777216), (nat_lit
  148618787972718865)), ((nat_lit 33554432), (nat_lit 281474994671889)), ((nat_lit 33554432),
  (nat_lit 562950257709329)), ((nat_lit 33554432), (nat_lit 17592204005649)), ((nat_lit 33554432),
  (nat_lit 299067467043089)), ((nat_lit 33554432), (nat_lit 35184676376849)), ((nat_lit 33554432),
  (nat_lit 1099529593104)), ((nat_lit 33554432), (nat_lit 282574792630544)), ((nat_lit 33554432),
  (nat_lit 18692001964304)), ((nat_lit 33554432), (nat_lit 68737438209)), ((nat_lit 33554432),
  (nat_lit 281544000475649)), ((nat_lit 33554432), (nat_lit 17661209809409)), ((nat_lit 33554432),
  (nat_lit 1168535396864)), ((nat_lit 33554432), (nat_lit 4503599644217873)), ((nat_lit 33554432),
  (nat_lit 4785074907255313)), ((nat_lit 33554432), (nat_lit 4521192116589073)), ((nat_lit
  33554432), (nat_lit 4504699442176528)), ((nat_lit 33554432), (nat_lit 4503668650021633)),
  ((nat_lit 33554432), (nat_lit 9007199556801297)), ((nat_lit 33554432), (nat_lit
  72057594039050513)), ((nat_lit 33554432), (nat_lit 72339069302087953)), ((nat_lit 33554432),
  (nat_lit 72075186511421713)), ((nat_lit 33554432), (nat_lit 72058693837009168)), ((nat_lit
  33554432), (nat_lit 72057663044854273)), ((nat_lit 33554432), (nat_lit 76561193951633937)),
  ((nat_lit 33554432), (nat_lit 144115188346466577)), ((nat_lit 50331648), (nat_lit 17965585)),
  ((nat_lit 50331648), (nat_lit 281475281003025)), ((nat_lit 50331648), (nat_lit 17592490336785)),
  ((nat_lit 50331648), (nat_lit 1099815924240)), ((nat_lit 50331648), (nat_lit 69023769345)),
  ((nat_lit 50331648), (nat_lit 4503599930549009)), ((nat_lit 50331648), (nat_lit
  72057594325381649)), ((nat_lit 67108864), (nat_lit 304296721))]
/-- The packed raises of the exponents of numerators. -/
def Et42 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 282574506299408)), ((nat_lit 16777216),
  (nat_lit
  564049769336848)), ((nat_lit 16777216), (nat_lit 18691715633168)), ((nat_lit 16777216), (nat_lit
  300166978670608)), ((nat_lit 16777216), (nat_lit 36284188004368)), ((nat_lit 16777216), (nat_lit
  281543714144513)), ((nat_lit 16777216), (nat_lit 563018977181953)), ((nat_lit 16777216),
  (nat_lit 17660923478273)), ((nat_lit 16777216), (nat_lit 299136186515713)), ((nat_lit 16777216),
  (nat_lit 35253395849473)), ((nat_lit 16777216), (nat_lit 1168249065728)), ((nat_lit 16777216),
  (nat_lit 282643512103168)), ((nat_lit 16777216), (nat_lit 18760721436928)), ((nat_lit 16777216),
  (nat_lit 4785074620924177)), ((nat_lit 16777216), (nat_lit 5066549883961617)), ((nat_lit
  16777216), (nat_lit 4521191830257937)), ((nat_lit 16777216), (nat_lit 4802667093295377)),
  ((nat_lit 16777216), (nat_lit 4538784302629137)), ((nat_lit 16777216), (nat_lit
  4504699155845392)), ((nat_lit 16777216), (nat_lit 4786174418882832)), ((nat_lit 16777216),
  (nat_lit 4522291628216592)), ((nat_lit 16777216), (nat_lit 4503668363690497)), ((nat_lit
  16777216), (nat_lit 4785143626727937)), ((nat_lit 16777216), (nat_lit 4521260836061697)),
  ((nat_lit 16777216), (nat_lit 4504768161649152)), ((nat_lit 16777216), (nat_lit
  9288674533507601)), ((nat_lit 16777216), (nat_lit 9024791742841361)), ((nat_lit 16777216),
  (nat_lit 9008299068428816)), ((nat_lit 16777216), (nat_lit 9007268276273921)), ((nat_lit
  16777216), (nat_lit 72339069015756817)), ((nat_lit 16777216), (nat_lit 72620544278794257)),
  ((nat_lit 16777216), (nat_lit 72075186225090577)), ((nat_lit 16777216), (nat_lit
  72356661488128017)), ((nat_lit 16777216), (nat_lit 72092778697461777)), ((nat_lit 16777216),
  (nat_lit 72058693550678032)), ((nat_lit 16777216), (nat_lit 72340168813715472)), ((nat_lit
  16777216), (nat_lit 72076286023049232)), ((nat_lit 16777216), (nat_lit 72057662758523137)),
  ((nat_lit 16777216), (nat_lit 72339138021560577)), ((nat_lit 16777216), (nat_lit
  72075255230894337)), ((nat_lit 16777216), (nat_lit 72058762556481792)), ((nat_lit 16777216),
  (nat_lit 76561193665302801)), ((nat_lit 16777216), (nat_lit 76842668928340241)), ((nat_lit
  16777216), (nat_lit 76578786137674001)), ((nat_lit 16777216), (nat_lit 76562293463261456)),
  ((nat_lit 16777216), (nat_lit 76561262671106561)), ((nat_lit 16777216), (nat_lit
  81064793577886225)), ((nat_lit 16777216), (nat_lit 144396663323172881)), ((nat_lit 16777216),
  (nat_lit 144132780532506641)), ((nat_lit 16777216), (nat_lit 144116287858094096)), ((nat_lit
  16777216), (nat_lit 144115257065939201)), ((nat_lit 16777216), (nat_lit 148618787972718865)),
  ((nat_lit 33554432), (nat_lit 281474994671889)), ((nat_lit 33554432), (nat_lit
  562950257709329)), ((nat_lit 33554432), (nat_lit 17592204005649)), ((nat_lit 33554432), (nat_lit
  299067467043089)), ((nat_lit 33554432), (nat_lit 35184676376849)), ((nat_lit 33554432), (nat_lit
  1099529593104)), ((nat_lit 33554432), (nat_lit 282574792630544)), ((nat_lit 33554432), (nat_lit
  18692001964304)), ((nat_lit 33554432), (nat_lit 68737438209)), ((nat_lit 33554432), (nat_lit
  281544000475649)), ((nat_lit 33554432), (nat_lit 17661209809409)), ((nat_lit 33554432), (nat_lit
  1168535396864)), ((nat_lit 33554432), (nat_lit 4503599644217873)), ((nat_lit 33554432), (nat_lit
  4785074907255313)), ((nat_lit 33554432), (nat_lit 4521192116589073)), ((nat_lit 33554432),
  (nat_lit 4504699442176528)), ((nat_lit 33554432), (nat_lit 4503668650021633)), ((nat_lit
  33554432), (nat_lit 9007199556801297)), ((nat_lit 33554432), (nat_lit 72057594039050513)),
  ((nat_lit 33554432), (nat_lit 72339069302087953)), ((nat_lit 33554432), (nat_lit
  72075186511421713)), ((nat_lit 33554432), (nat_lit 72058693837009168)), ((nat_lit 33554432),
  (nat_lit 72057663044854273)), ((nat_lit 33554432), (nat_lit 76561193951633937)), ((nat_lit
  33554432), (nat_lit 144115188346466577)), ((nat_lit 50331648), (nat_lit 17965585)), ((nat_lit
  50331648), (nat_lit 281475281003025)), ((nat_lit 50331648), (nat_lit 17592490336785)), ((nat_lit
  50331648), (nat_lit 1099815924240)), ((nat_lit 50331648), (nat_lit 69023769345)), ((nat_lit
  50331648), (nat_lit 4503599930549009)), ((nat_lit 50331648), (nat_lit 72057594325381649)),
  ((nat_lit 67108864), (nat_lit 304296721))]
/-- The rows as pairs of natural numbers. -/
def V42 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C42 : Cols := ⟨[(nat_lit 1329227995783708128829861652542259200), (nat_lit
  1298074213425962833187216344219648),
  (nat_lit 1267649392484155456090038861823), (nat_lit 1236732295211434867162086400), (nat_lit
  1361129467683752646109423357319917338624), (nat_lit
  1393796574908163945138237165172511811305472), (nat_lit 4832159195500454851118081), (nat_lit
  1181745669222511411200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 281475263037440), (nat_lit 17592472371200),
  (nat_lit 1099797958655), (nat_lit 69005803760), (nat_lit 4503599912583424), (nat_lit
  72057594307416064), (nat_lit 0), (nat_lit 286331136)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 841027823), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
