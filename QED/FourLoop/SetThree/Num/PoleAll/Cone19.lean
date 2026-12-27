/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 49 to 50 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 49: 6 lines -/

/-- The exponents of the class 49. -/
noncomputable def A49 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184), (nat_lit 135424),
  (nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833), (nat_lit 1048849), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114129),
  (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 49 with the total power of the variables off the face, packed. -/
def tE49 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65553) (nat_lit 0) .leaf)
  (nat_lit 65569) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 66049) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0)
  .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf))) (nat_lit
  69904) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit
  73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node .leaf (nat_lit 131089) (nat_lit 0)
  .leaf)) (nat_lit 131329) (nat_lit 0) (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf)
  (nat_lit 135424) (nat_lit 0) (.node .leaf (nat_lit 1048593) (nat_lit 0) .leaf)))) (nat_lit
  1048609) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1048833) (nat_lit 0)
  .leaf) (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node .leaf (nat_lit
  1052688) (nat_lit 0) .leaf)) (nat_lit 1052704) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928)
  (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) (.node .leaf (nat_lit 1053184) (nat_lit 0)
  .leaf))) (nat_lit 1056784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1057024) (nat_lit 0)
  .leaf) (nat_lit 1114113) (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf)) (nat_lit
  1114129) (nat_lit 0) (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368)
  (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf))))) (nat_lit 1114384) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit
  1118208) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464)
  (nat_lit 0) .leaf)) (nat_lit 1122304) (nat_lit 0) (.node (.node .leaf (nat_lit 1179649) (nat_lit
  0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)))
  (nat_lit 1183744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097169) (nat_lit 0) .leaf)
  (nat_lit 2097409) (nat_lit 0) (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit
  2101504) (nat_lit 0) (.node (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704)
  (nat_lit 0) (.node .leaf (nat_lit 2162944) (nat_lit 0) .leaf)))) (nat_lit 2166784) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 16777233) (nat_lit 0) .leaf) (nat_lit
  16777249) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) (.node .leaf (nat_lit 16777489)
  (nat_lit 0) .leaf)) (nat_lit 16777729) (nat_lit 0) (.node (.node .leaf (nat_lit 16781328)
  (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node .leaf (nat_lit 16781568) (nat_lit 0)
  .leaf))) (nat_lit 16781584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781824) (nat_lit
  0) .leaf) (nat_lit 16785424) (nat_lit 0) (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf))
  (nat_lit 16842753) (nat_lit 0) (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf)
  (nat_lit 16842769) (nat_lit 0) (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf)))))) (nat_lit
  16843008) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16843009)
  (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16843264) (nat_lit 0) (.node
  .leaf (nat_lit 16846848) (nat_lit 0) .leaf)) (nat_lit 16846864) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) (.node .leaf (nat_lit
  16908289) (nat_lit 0) .leaf))) (nat_lit 16908304) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16908544) (nat_lit 0) .leaf) (nat_lit 16912384) (nat_lit 0) (.node .leaf (nat_lit
  17825793) (nat_lit 0) .leaf)) (nat_lit 17825808) (nat_lit 0) (.node (.node .leaf (nat_lit
  17825809) (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) (.node .leaf (nat_lit 17826048)
  (nat_lit 0) .leaf)))) (nat_lit 17826049) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) .leaf) (nat_lit 17829888)
  (nat_lit 0) (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node
  .leaf (nat_lit 17891329) (nat_lit 0) .leaf))) (nat_lit 17891344) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node .leaf
  (nat_lit 17956864) (nat_lit 0) .leaf)) (nat_lit 18874369) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18874384) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) (.node .leaf (nat_lit
  18878464) (nat_lit 0) .leaf))))) (nat_lit 18939904) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) .leaf)
  (nat_lit 33554449) (nat_lit 0) (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf)) (nat_lit
  33554688) (nat_lit 0) (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit
  33554704) (nat_lit 0) (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf))) (nat_lit 33558528)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit 33558784)
  (nat_lit 0) (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf)) (nat_lit 33619968) (nat_lit 0)
  (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0) (.node
  .leaf (nat_lit 33620224) (nat_lit 0) .leaf)))) (nat_lit 33624064) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 33685504) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0)
  .leaf) (nat_lit 34603009) (nat_lit 0) (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf))
  (nat_lit 34603264) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)
  (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit
  50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit
  50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744)
  (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224)
  (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E49 : List (List ℕ) := (keysK tE49).map (digsK 7)
/-- The rows of the class 49, with the losses. -/
def U49 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, 0, 0, 0, 1, 1, -1, 1], [0, 1, 1, 0, 0, 1,
  -1, 1], [0, 1, 1, 0, 1,
  0, -1, 1], [0, 1, 1, 0, 1, 1, -2, 1], [1, 0, 0, 1, 0, 1, -1, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1,
  0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0,
  0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0,
  0, 0, 0]]
/-- The completeness of the rows of the class 49. -/
def S49 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1,
  -2, 1], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 2, 2, 0,
  1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 0, 2, 0, 1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1],
  [2, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 1,
  1], [0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 2, 0, 0, 1, 1],
  [0, 0, 2, 0, 0, 2, 1], [0, 1, 0, 0, 1, 1, 1], [0, 2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 2, 1], [1,
  0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 0, 1, 1], [2, 0, 0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 0, 0, -1, 1],
  [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 2, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 1], [0,
  1, 0, 0, 1, 2, 1], [0, 1, 0, 0, 2, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 2, 1, 1]]), ([0,
  0, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 3, 1, 0, 1], [0, 0, 3, 0, 0, 1, 1], [0,
  0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 0, 1, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 0, 1, 1], [3, 0,
  0, 0, 1, 0, 1]]), ([0, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 2, 0, 1], [0,
  0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0,
  1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 1, 0, 0, 1, 0, 1], [1, 1, 0, 0, 2, 0, 1], [2, 0, 1,
  0, 1, 0, 1], [2, 1, 0, 0, 1, 0, 1]]), ([0, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0,
  1, 1, 0, 1, 1], [0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 1,
  0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 1, 0, 0, 1, 1], [2, 1, 0, 0,
  0, 1, 1]]), ([0, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 1], [1, 0, 1,
  0, 0, 2, 1], [1, 1, 0, 0, 0, 2, 1]]), ([-2, 0, 0, -1, 0, 0, 2], [[1, 0, 2, 0, 0, 1, 1], [1, 0,
  2, 0, 1, 0, 1], [1, 2, 0, 0, 0, 1, 1], [1, 2, 0, 0, 1, 0, 1]]), ([1, 0, 0, 1, 0, 1, -1, 1], [[0,
  0, 2, 1, 1, 0, 1], [0, 2, 0, 1, 1, 0, 1]]), ([1, 0, 0, 1, 1, 1, -2, 1], [[0, 0, 2, 0, 1, 1, 1],
  [0, 0, 2, 1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1]]), ([1, 0, 0, 1, 1, 0, -1,
  1], [])]
theorem ok49 : FacetFamily.Ok 6 (A49.map fun a => (a, 1)) U49 ![19, 30, 30, 29, 44, 44] 52 4 S49 :=
  by decide +kernel
/-- The facet family of the class 49. -/
noncomputable def F49 : FacetFamily 6 := FacetFamily.ofCheck (A49.map fun a => (a, 1)) U49 _ _ 4
  S49 ok49
/-- The packed raises of the exponents. -/
def As49 : List ℕ := [(nat_lit 5017586446746859343872), (nat_lit 5312734370690924355840), (nat_lit
  4740885285641216069632), (nat_lit 5036033209585281081600), (nat_lit 4759332048479637807360),
  (nat_lit 296372885381820977153), (nat_lit 591520809325885989121), (nat_lit
  19671724276177702913), (nat_lit 314819648220242714881), (nat_lit 38118487114599440641), (nat_lit
  297525825651426201600), (nat_lit 20824664545782927360), (nat_lit 5017658523032880226320),
  (nat_lit 4740957361927236952080), (nat_lit 296444961667841859601), (nat_lit
  19743800562198585361), (nat_lit 5017518891721640902912), (nat_lit 5312666815665705914880),
  (nat_lit 4740817730615997628672), (nat_lit 5035965654560062640640), (nat_lit
  4759264493454419366400), (nat_lit 296305330356602536193), (nat_lit 591453254300667548161),
  (nat_lit 19604169250959261953), (nat_lit 314752093195024273921), (nat_lit 38050932089380999681),
  (nat_lit 297458270626207760640), (nat_lit 20757109520564486400), (nat_lit
  4722443044063596773392), (nat_lit 295224466373018194194), (nat_lit 5017590968007661785360),
  (nat_lit 590372390317083206162), (nat_lit 18523305267374919954), (nat_lit
  4740889806902018511120), (nat_lit 313671229211439931922), (nat_lit 36970068105796657682),
  (nat_lit 1229482698558406673), (nat_lit 296377406642623418641), (nat_lit 19676245536980144401),
  (nat_lit 2382422968163631120), (nat_lit 4722515120349617655840), (nat_lit
  295296542659039076642), (nat_lit 18595381553395802402), (nat_lit 1301558984579289121), (nat_lit
  5017523412982443344400), (nat_lit 4740822251876800070160), (nat_lit 296309851617404977681),
  (nat_lit 19608690511761703441), (nat_lit 4722447565324399214880), (nat_lit
  295228987633820635682), (nat_lit 18527826528177361442), (nat_lit 1234003959360848161)]
/-- The packed raises of all exponents. -/
def Es49 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 5017586446746859343872)), ((nat_lit 0), (nat_lit
  5312734370690924355840)), ((nat_lit 0), (nat_lit 4740885285641216069632)), ((nat_lit 0),
  (nat_lit 5036033209585281081600)), ((nat_lit 0), (nat_lit 4759332048479637807360)), ((nat_lit
  0), (nat_lit 296372885381820977153)), ((nat_lit 0), (nat_lit 591520809325885989121)), ((nat_lit
  0), (nat_lit 19671724276177702913)), ((nat_lit 0), (nat_lit 314819648220242714881)), ((nat_lit
  0), (nat_lit 38118487114599440641)), ((nat_lit 0), (nat_lit 297525825651426201600)), ((nat_lit
  0), (nat_lit 20824664545782927360)), ((nat_lit 0), (nat_lit 5017658523032880226320)), ((nat_lit
  0), (nat_lit 4740957361927236952080)), ((nat_lit 0), (nat_lit 296444961667841859601)), ((nat_lit
  0), (nat_lit 19743800562198585361)), ((nat_lit 0), (nat_lit 5017518891721640902912)), ((nat_lit
  0), (nat_lit 5312666815665705914880)), ((nat_lit 0), (nat_lit 4740817730615997628672)),
  ((nat_lit 0), (nat_lit 5035965654560062640640)), ((nat_lit 0), (nat_lit
  4759264493454419366400)), ((nat_lit 0), (nat_lit 296305330356602536193)), ((nat_lit 0), (nat_lit
  591453254300667548161)), ((nat_lit 0), (nat_lit 19604169250959261953)), ((nat_lit 0), (nat_lit
  314752093195024273921)), ((nat_lit 0), (nat_lit 38050932089380999681)), ((nat_lit 0), (nat_lit
  297458270626207760640)), ((nat_lit 0), (nat_lit 20757109520564486400)), ((nat_lit 0), (nat_lit
  4722443044063596773392)), ((nat_lit 0), (nat_lit 295224466373018194194)), ((nat_lit 0), (nat_lit
  5017590968007661785360)), ((nat_lit 0), (nat_lit 590372390317083206162)), ((nat_lit 0), (nat_lit
  18523305267374919954)), ((nat_lit 0), (nat_lit 4740889806902018511120)), ((nat_lit 0), (nat_lit
  313671229211439931922)), ((nat_lit 0), (nat_lit 36970068105796657682)), ((nat_lit 0), (nat_lit
  1229482698558406673)), ((nat_lit 0), (nat_lit 296377406642623418641)), ((nat_lit 0), (nat_lit
  19676245536980144401)), ((nat_lit 0), (nat_lit 2382422968163631120)), ((nat_lit 0), (nat_lit
  4722515120349617655840)), ((nat_lit 0), (nat_lit 295296542659039076642)), ((nat_lit 0), (nat_lit
  18595381553395802402)), ((nat_lit 0), (nat_lit 1301558984579289121)), ((nat_lit 0), (nat_lit
  5017523412982443344400)), ((nat_lit 0), (nat_lit 4740822251876800070160)), ((nat_lit 0),
  (nat_lit 296309851617404977681)), ((nat_lit 0), (nat_lit 19608690511761703441)), ((nat_lit 0),
  (nat_lit 4722447565324399214880)), ((nat_lit 0), (nat_lit 295228987633820635682)), ((nat_lit 0),
  (nat_lit 18527826528177361442)), ((nat_lit 0), (nat_lit 1234003959360848161)), ((nat_lit
  16777216), (nat_lit 5017514389225836908800)), ((nat_lit 16777216), (nat_lit
  5312662313169901920768)), ((nat_lit 16777216), (nat_lit 4740813228120193634560)), ((nat_lit
  16777216), (nat_lit 5035961152064258646528)), ((nat_lit 16777216), (nat_lit
  4759259990958615372288)), ((nat_lit 16777216), (nat_lit 296300827860798542081)), ((nat_lit
  16777216), (nat_lit 591448751804863554049)), ((nat_lit 16777216), (nat_lit
  19599666755155267841)), ((nat_lit 16777216), (nat_lit 314747590699220279809)), ((nat_lit
  16777216), (nat_lit 38046429593577005569)), ((nat_lit 16777216), (nat_lit
  297453768130403766528)), ((nat_lit 16777216), (nat_lit 20752607024760492288)), ((nat_lit
  16777216), (nat_lit 4722438541567792779280)), ((nat_lit 16777216), (nat_lit
  295219963877214200082)), ((nat_lit 16777216), (nat_lit 5017586465511857791248)), ((nat_lit
  16777216), (nat_lit 590367887821279212050)), ((nat_lit 16777216), (nat_lit
  18518802771570925842)), ((nat_lit 16777216), (nat_lit 4740885304406214517008)), ((nat_lit
  16777216), (nat_lit 313666726715635937810)), ((nat_lit 16777216), (nat_lit
  36965565609992663570)), ((nat_lit 16777216), (nat_lit 1224980202754412561)), ((nat_lit
  16777216), (nat_lit 296372904146819424529)), ((nat_lit 16777216), (nat_lit
  19671743041176150289)), ((nat_lit 16777216), (nat_lit 2377920472359637008)), ((nat_lit
  16777216), (nat_lit 4722510617853813661728)), ((nat_lit 16777216), (nat_lit
  295292040163235082530)), ((nat_lit 16777216), (nat_lit 18590879057591808290)), ((nat_lit
  16777216), (nat_lit 1297056488775295009)), ((nat_lit 16777216), (nat_lit
  4722370986542574338320)), ((nat_lit 16777216), (nat_lit 295152408851995759122)), ((nat_lit
  16777216), (nat_lit 5017518910486639350288)), ((nat_lit 16777216), (nat_lit
  590300332796060771090)), ((nat_lit 16777216), (nat_lit 18451247746352484882)), ((nat_lit
  16777216), (nat_lit 4740817749380996076048)), ((nat_lit 16777216), (nat_lit
  313599171690417496850)), ((nat_lit 16777216), (nat_lit 36898010584774222610)), ((nat_lit
  16777216), (nat_lit 1157425177535971601)), ((nat_lit 16777216), (nat_lit
  296305349121600983569)), ((nat_lit 16777216), (nat_lit 19604188015957709329)), ((nat_lit
  16777216), (nat_lit 2310365447141196048)), ((nat_lit 16777216), (nat_lit 76561193951629602)),
  ((nat_lit 16777216), (nat_lit 4722443062828595220768)), ((nat_lit 16777216), (nat_lit
  295224485138016641570)), ((nat_lit 16777216), (nat_lit 18523324032373367330)), ((nat_lit
  16777216), (nat_lit 1229501463556854049)), ((nat_lit 16777216), (nat_lit 148637479972512050)),
  ((nat_lit 16777216), (nat_lit 4722375507803376779808)), ((nat_lit 16777216), (nat_lit
  295156930112798200610)), ((nat_lit 16777216), (nat_lit 18455769007154926370)), ((nat_lit
  16777216), (nat_lit 1161946438338413089)), ((nat_lit 16777216), (nat_lit 81082454754071090)),
  ((nat_lit 33554432), (nat_lit 4722366484046770344208)), ((nat_lit 33554432), (nat_lit
  295147906356191765010)), ((nat_lit 33554432), (nat_lit 5017514407990835356176)), ((nat_lit
  33554432), (nat_lit 590295830300256776978)), ((nat_lit 33554432), (nat_lit
  18446745250548490770)), ((nat_lit 33554432), (nat_lit 4740813246885192081936)), ((nat_lit
  33554432), (nat_lit 313594669194613502738)), ((nat_lit 33554432), (nat_lit
  36893508088970228498)), ((nat_lit 33554432), (nat_lit 1152922681731977489)), ((nat_lit
  33554432), (nat_lit 296300846625796989457)), ((nat_lit 33554432), (nat_lit
  19599685520153715217)), ((nat_lit 33554432), (nat_lit 2305862951337201936)), ((nat_lit
  33554432), (nat_lit 72058698147635490)), ((nat_lit 33554432), (nat_lit 4722438560332791226656)),
  ((nat_lit 33554432), (nat_lit 295219982642212647458)), ((nat_lit 33554432), (nat_lit
  18518821536569373218)), ((nat_lit 33554432), (nat_lit 1224998967752859937)), ((nat_lit
  33554432), (nat_lit 144134984168517938)), ((nat_lit 33554432), (nat_lit 4503672929194530)),
  ((nat_lit 33554432), (nat_lit 4722371005307572785696)), ((nat_lit 33554432), (nat_lit
  295152427616994206498)), ((nat_lit 33554432), (nat_lit 18451266511350932258)), ((nat_lit
  33554432), (nat_lit 1157443942534418977)), ((nat_lit 33554432), (nat_lit 76579958950076978)),
  ((nat_lit 33554432), (nat_lit 9024933731636018)), ((nat_lit 50331648), (nat_lit 1177125200418)),
  ((nat_lit 50331648), (nat_lit 4722366502811768791584)), ((nat_lit 50331648), (nat_lit
  295147925121190212386)), ((nat_lit 50331648), (nat_lit 18446764015546938146)), ((nat_lit
  50331648), (nat_lit 1152941446730424865)), ((nat_lit 50331648), (nat_lit 72077463146082866)),
  ((nat_lit 50331648), (nat_lit 4522437927641906)), ((nat_lit 67108864), (nat_lit
  19942123647794))]
/-- The packed raises of the exponents of numerators. -/
def Et49 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 5017514389225836908800)), ((nat_lit
  16777216), (nat_lit
  5312662313169901920768)), ((nat_lit 16777216), (nat_lit 4740813228120193634560)), ((nat_lit
  16777216), (nat_lit 5035961152064258646528)), ((nat_lit 16777216), (nat_lit
  4759259990958615372288)), ((nat_lit 16777216), (nat_lit 296300827860798542081)), ((nat_lit
  16777216), (nat_lit 591448751804863554049)), ((nat_lit 16777216), (nat_lit
  19599666755155267841)), ((nat_lit 16777216), (nat_lit 314747590699220279809)), ((nat_lit
  16777216), (nat_lit 38046429593577005569)), ((nat_lit 16777216), (nat_lit
  297453768130403766528)), ((nat_lit 16777216), (nat_lit 20752607024760492288)), ((nat_lit
  16777216), (nat_lit 4722438541567792779280)), ((nat_lit 16777216), (nat_lit
  295219963877214200082)), ((nat_lit 16777216), (nat_lit 5017586465511857791248)), ((nat_lit
  16777216), (nat_lit 590367887821279212050)), ((nat_lit 16777216), (nat_lit
  18518802771570925842)), ((nat_lit 16777216), (nat_lit 4740885304406214517008)), ((nat_lit
  16777216), (nat_lit 313666726715635937810)), ((nat_lit 16777216), (nat_lit
  36965565609992663570)), ((nat_lit 16777216), (nat_lit 1224980202754412561)), ((nat_lit
  16777216), (nat_lit 296372904146819424529)), ((nat_lit 16777216), (nat_lit
  19671743041176150289)), ((nat_lit 16777216), (nat_lit 2377920472359637008)), ((nat_lit
  16777216), (nat_lit 4722510617853813661728)), ((nat_lit 16777216), (nat_lit
  295292040163235082530)), ((nat_lit 16777216), (nat_lit 18590879057591808290)), ((nat_lit
  16777216), (nat_lit 1297056488775295009)), ((nat_lit 16777216), (nat_lit
  4722370986542574338320)), ((nat_lit 16777216), (nat_lit 295152408851995759122)), ((nat_lit
  16777216), (nat_lit 5017518910486639350288)), ((nat_lit 16777216), (nat_lit
  590300332796060771090)), ((nat_lit 16777216), (nat_lit 18451247746352484882)), ((nat_lit
  16777216), (nat_lit 4740817749380996076048)), ((nat_lit 16777216), (nat_lit
  313599171690417496850)), ((nat_lit 16777216), (nat_lit 36898010584774222610)), ((nat_lit
  16777216), (nat_lit 1157425177535971601)), ((nat_lit 16777216), (nat_lit
  296305349121600983569)), ((nat_lit 16777216), (nat_lit 19604188015957709329)), ((nat_lit
  16777216), (nat_lit 2310365447141196048)), ((nat_lit 16777216), (nat_lit 76561193951629602)),
  ((nat_lit 16777216), (nat_lit 4722443062828595220768)), ((nat_lit 16777216), (nat_lit
  295224485138016641570)), ((nat_lit 16777216), (nat_lit 18523324032373367330)), ((nat_lit
  16777216), (nat_lit 1229501463556854049)), ((nat_lit 16777216), (nat_lit 148637479972512050)),
  ((nat_lit 16777216), (nat_lit 4722375507803376779808)), ((nat_lit 16777216), (nat_lit
  295156930112798200610)), ((nat_lit 16777216), (nat_lit 18455769007154926370)), ((nat_lit
  16777216), (nat_lit 1161946438338413089)), ((nat_lit 16777216), (nat_lit 81082454754071090)),
  ((nat_lit 33554432), (nat_lit 4722366484046770344208)), ((nat_lit 33554432), (nat_lit
  295147906356191765010)), ((nat_lit 33554432), (nat_lit 5017514407990835356176)), ((nat_lit
  33554432), (nat_lit 590295830300256776978)), ((nat_lit 33554432), (nat_lit
  18446745250548490770)), ((nat_lit 33554432), (nat_lit 4740813246885192081936)), ((nat_lit
  33554432), (nat_lit 313594669194613502738)), ((nat_lit 33554432), (nat_lit
  36893508088970228498)), ((nat_lit 33554432), (nat_lit 1152922681731977489)), ((nat_lit
  33554432), (nat_lit 296300846625796989457)), ((nat_lit 33554432), (nat_lit
  19599685520153715217)), ((nat_lit 33554432), (nat_lit 2305862951337201936)), ((nat_lit
  33554432), (nat_lit 72058698147635490)), ((nat_lit 33554432), (nat_lit 4722438560332791226656)),
  ((nat_lit 33554432), (nat_lit 295219982642212647458)), ((nat_lit 33554432), (nat_lit
  18518821536569373218)), ((nat_lit 33554432), (nat_lit 1224998967752859937)), ((nat_lit
  33554432), (nat_lit 144134984168517938)), ((nat_lit 33554432), (nat_lit 4503672929194530)),
  ((nat_lit 33554432), (nat_lit 4722371005307572785696)), ((nat_lit 33554432), (nat_lit
  295152427616994206498)), ((nat_lit 33554432), (nat_lit 18451266511350932258)), ((nat_lit
  33554432), (nat_lit 1157443942534418977)), ((nat_lit 33554432), (nat_lit 76579958950076978)),
  ((nat_lit 33554432), (nat_lit 9024933731636018)), ((nat_lit 50331648), (nat_lit 1177125200418)),
  ((nat_lit 50331648), (nat_lit 4722366502811768791584)), ((nat_lit 50331648), (nat_lit
  295147925121190212386)), ((nat_lit 50331648), (nat_lit 18446764015546938146)), ((nat_lit
  50331648), (nat_lit 1152941446730424865)), ((nat_lit 50331648), (nat_lit 72077463146082866)),
  ((nat_lit 50331648), (nat_lit 4522437927641906)), ((nat_lit 67108864), (nat_lit
  19942123647794))]
/-- The rows as pairs of natural numbers. -/
def V49 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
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
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C49 : Cols := ⟨[(nat_lit 1532495540865888857030418374469777392702129208687591422), (nat_lit
  1496577676626843260311920588168501149850740089421824), (nat_lit
  1461501637329574989551004299743620742721097957376), (nat_lit
  1427247691378031228377754178532885222886735871), (nat_lit
  1393795246979510026665226369310905702810624), (nat_lit
  1359801537763421512907379883282604753920), (nat_lit 5313015222717470547707361157060754434),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4722366501634643591166),
  (nat_lit 295147923944065011968), (nat_lit 18446762838421737728), (nat_lit 1152940269605224447),
  (nat_lit 72076286020882448), (nat_lit 4521260802441488), (nat_lit 0), (nat_lit 18764998447376)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  55117870141710), (nat_lit 0)]⟩
/-! ### The class 50: 6 lines -/

/-- The exponents of the class 50. -/
noncomputable def A50 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  4609), (nat_lit 4624), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65808), (nat_lit 65824), (nat_lit 66049), (nat_lit
  66064), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit 73984),
  (nat_lit 131329), (nat_lit 131344), (nat_lit 135424), (nat_lit 1052673), (nat_lit 1052688),
  (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304),
  (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2101249),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 50 with the total power of the variables off the face, packed. -/
def tE50 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) (.node .leaf (nat_lit 4609)
  (nat_lit 0) .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node .leaf (nat_lit 8449) (nat_lit 0)
  .leaf) (nat_lit 8464) (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf))) (nat_lit
  65808) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit
  66049) (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0)
  .leaf)) (nat_lit 69889) (nat_lit 0) (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf)
  (nat_lit 70144) (nat_lit 0) (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf)))) (nat_lit 131329)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf)
  (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052688)
  (nat_lit 0) .leaf)) (nat_lit 1052704) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928) (nat_lit
  0) .leaf) (nat_lit 1052929) (nat_lit 0) (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf)))
  (nat_lit 1053184) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf)
  (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf)) (nat_lit
  1114113) (nat_lit 0) (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114144)
  (nat_lit 0) (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf))))) (nat_lit 1114369) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit
  1114624) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) (.node .leaf (nat_lit 1118209)
  (nat_lit 0) .leaf)) (nat_lit 1118224) (nat_lit 0) (.node (.node .leaf (nat_lit 1118464) (nat_lit
  0) .leaf) (nat_lit 1122304) (nat_lit 0) (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf)))
  (nat_lit 1179664) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1179904) (nat_lit 0)
  .leaf) (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) (.node .leaf (nat_lit
  2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node .leaf (nat_lit 2162689)
  (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit 2162944) (nat_lit 0)
  .leaf)))) (nat_lit 2166784) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit
  0) (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf)) (nat_lit 16777744) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf
  (nat_lit 16781344) (nat_lit 0) .leaf))) (nat_lit 16781568) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 16781569) (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit
  16781824) (nat_lit 0) .leaf)) (nat_lit 16785409) (nat_lit 0) (.node (.node .leaf (nat_lit
  16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node .leaf (nat_lit 16842753)
  (nat_lit 0) .leaf)))))) (nat_lit 16842768) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) .leaf)
  (nat_lit 16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf)) (nat_lit
  16843264) (nat_lit 0) (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit
  16846849) (nat_lit 0) (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf))) (nat_lit 16847104)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit
  16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) (.node .leaf (nat_lit 16908544)
  (nat_lit 0) .leaf)) (nat_lit 16912384) (nat_lit 0) (.node (.node .leaf (nat_lit 17825793)
  (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) (.node .leaf (nat_lit 17825824) (nat_lit 0)
  .leaf)))) (nat_lit 17826048) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit
  0) (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf)) (nat_lit 17829889) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) (.node .leaf
  (nat_lit 17833984) (nat_lit 0) .leaf))) (nat_lit 17891328) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit
  17891584) (nat_lit 0) .leaf)) (nat_lit 17895424) (nat_lit 0) (.node (.node .leaf (nat_lit
  17956864) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) (.node .leaf (nat_lit 18874384)
  (nat_lit 0) .leaf))))) (nat_lit 18874624) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit
  33554433) (nat_lit 0) (.node .leaf (nat_lit 33554448) (nat_lit 0) .leaf)) (nat_lit 33554464)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit 33554689)
  (nat_lit 0) (.node .leaf (nat_lit 33554704) (nat_lit 0) .leaf))) (nat_lit 33554944) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529)
  (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0) (.node .leaf (nat_lit 33558784) (nat_lit 0)
  .leaf)) (nat_lit 33562624) (nat_lit 0) (.node (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf)
  (nat_lit 33619969) (nat_lit 0) (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf)))) (nat_lit
  33620224) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33624064) (nat_lit 0)
  .leaf) (nat_lit 33685504) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf
  (nat_lit 34603009) (nat_lit 0) .leaf)) (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf
  (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit 34607104) (nat_lit 0) (.node .leaf (nat_lit
  34668544) (nat_lit 0) .leaf))) (nat_lit 35651584) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit 50331649) (nat_lit 0) (.node .leaf (nat_lit
  50331664) (nat_lit 0) .leaf)) (nat_lit 50331904) (nat_lit 0) (.node (.node .leaf (nat_lit
  50335744) (nat_lit 0) .leaf) (nat_lit 50397184) (nat_lit 0) (.node .leaf (nat_lit 51380224)
  (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E50 : List (List ℕ) := (keysK tE50).map (digsK 7)
/-- The rows of the class 50, with the losses. -/
def U50 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, 1, 1, 0, -1, 1], [0, 0, 1, 0, 0, 1,
  -1, 1], [1, 1, 0, 0, 1,
  1, -1, 1], [1, 1, 0, 1, 0, 1, -1, 1], [1, 1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1,
  1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0,
  0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0,
  0, 0, 0]]
/-- The completeness of the rows of the class 50. -/
def S50 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1]]), ([1, 1, 0, 1, 1, 1,
  -2, 1], [[0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 0, 2, 0, 1], [0, 0, 1, 2, 0, 0, 1], [0, 0, 2, 0, 0, 2,
  1], [0, 0, 2, 0, 2, 0, 1], [0, 0, 2, 2, 0, 0, 1], [0, 2, 1, 0, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1],
  [2, 0, 1, 0, 0, 0, 1], [2, 0, 2, 0, 0, 0, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 1, 0, 2,
  1], [0, 0, 0, 1, 2, 0, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0, 1], [0, 0, 1, 1, 0, 1, 1],
  [0, 0, 1, 1, 1, 0, 1], [0, 1, 1, 1, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1], [0, 2, 0, 2, 0, 0, 1], [1,
  0, 1, 1, 0, 0, 1], [2, 0, 0, 1, 0, 0, 1], [2, 0, 0, 2, 0, 0, 1]]), ([1, 1, 0, 0, 1, 1, -1, 1],
  [[0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 1, 1, 0, 1], [0,
  1, 1, 2, 0, 0, 1], [0, 1, 2, 1, 0, 0, 1], [1, 0, 1, 2, 0, 0, 1], [1, 0, 2, 1, 0, 0, 1]]), ([1,
  1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 3, 0, 1], [0, 0, 1, 0, 0, 3, 1], [0,
  0, 1, 0, 3, 0, 1], [0, 1, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1, 0, 0, 2, 0, 1], [0, 1,
  0, 0, 3, 0, 1], [1, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 2, 0, 1], [1, 0, 0,
  0, 3, 0, 1]]), ([1, 1, 0, 1, 0, 1, -1, 1], [[0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 0,
  2, 0, 1, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 2,
  0, 1, 0, 1]]), ([1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0,
  0, 2, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0,
  2, 0, 1, 1]]), ([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 2, 1], [0, 2,
  0, 0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 2, 1, 0, 1], [1, 0, 1,
  0, 0, 1, 1], [1, 0, 2, 0, 0, 1, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 1, 2, 1, 1], [0, 0,
  1, 1, 2, 0, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1,
  0, 2, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 1, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 1, 0,
  2, 0, 1]]), ([0, 0, 1, 0, 0, 1, -1, 1], [[0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1,
  0, 1, 0, 1], [0, 2, 1, 1, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 0, 1, 2, 1], [0, 0,
  1, 1, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 1, 0, 0, 1, 1], [1, 0, 0,
  0, 1, 2, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 1, 0, 0, 2, 1]]), ([0, 0, 0, 1, 1, 0, -1, 1], [])]
theorem ok50 : FacetFamily.Ok 6 (A50.map fun a => (a, 1)) U50 ![16, 24, 40, 40, 40, 40] 53 4 S50 :=
  by decide +kernel
/-- The facet family of the class 50. -/
noncomputable def F50 : FacetFamily 6 := FacetFamily.ofCheck (A50.map fun a => (a, 1)) U50 _ _ 4
  S50 ok50
/-- The packed raises of the exponents. -/
def As50 : List ℕ := [(nat_lit 4741966149624799494144), (nat_lit 314747571934507106305), (nat_lit
  609895495878858379264), (nat_lit 4760412912463506374912), (nat_lit 333194334773213987073),
  (nat_lit 4743119089894119571472), (nat_lit 315900512203827183633), (nat_lit
  4740885285641501282304), (nat_lit 313666707951208894465), (nat_lit 608814631895560167424),
  (nat_lit 4759332048480208163072), (nat_lit 332113470789915775233), (nat_lit
  19671724276177698834), (nat_lit 4742038225910821359632), (nat_lit 314819648220528971793),
  (nat_lit 38118487114884579602), (nat_lit 20824664545497776162), (nat_lit
  4740957361927523147792), (nat_lit 313738784237230759953), (nat_lit 19743800562199564322),
  (nat_lit 4723523908046895058944), (nat_lit 296305330356602671105), (nat_lit
  591453254300953944064), (nat_lit 19604169250958278914), (nat_lit 4741970670885601939712),
  (nat_lit 314752093195309551873), (nat_lit 38050932089665159682), (nat_lit
  4724676848316215136272), (nat_lit 297458270625922748433), (nat_lit 20757109520278356242),
  (nat_lit 4722443044063596847104), (nat_lit 295224466373304459265), (nat_lit
  590372390317655732224), (nat_lit 18523305267660067074), (nat_lit 4740889806902303727872),
  (nat_lit 313671229212011340033), (nat_lit 36970068106366947842), (nat_lit 1229482698273263634),
  (nat_lit 4723595984332916924432), (nat_lit 296377406642624536593), (nat_lit
  19676245536980144402), (nat_lit 2382422967593340962), (nat_lit 4722515120349618712592), (nat_lit
  295296542659326324753), (nat_lit 18595381553681932562), (nat_lit 1301558984295129122), (nat_lit
  4723528429307697504512), (nat_lit 296309851617405116673), (nat_lit 19608690511760724482),
  (nat_lit 4722447565324399292672), (nat_lit 295228987634106904833), (nat_lit
  18527826528462512642), (nat_lit 1234003959075709202)]
/-- The packed raises of all exponents. -/
def Es50 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4741966149624799494144)), ((nat_lit 0), (nat_lit
  314747571934507106305)), ((nat_lit 0), (nat_lit 609895495878858379264)), ((nat_lit 0), (nat_lit
  4760412912463506374912)), ((nat_lit 0), (nat_lit 333194334773213987073)), ((nat_lit 0), (nat_lit
  4743119089894119571472)), ((nat_lit 0), (nat_lit 315900512203827183633)), ((nat_lit 0), (nat_lit
  4740885285641501282304)), ((nat_lit 0), (nat_lit 313666707951208894465)), ((nat_lit 0), (nat_lit
  608814631895560167424)), ((nat_lit 0), (nat_lit 4759332048480208163072)), ((nat_lit 0), (nat_lit
  332113470789915775233)), ((nat_lit 0), (nat_lit 19671724276177698834)), ((nat_lit 0), (nat_lit
  4742038225910821359632)), ((nat_lit 0), (nat_lit 314819648220528971793)), ((nat_lit 0), (nat_lit
  38118487114884579602)), ((nat_lit 0), (nat_lit 20824664545497776162)), ((nat_lit 0), (nat_lit
  4740957361927523147792)), ((nat_lit 0), (nat_lit 313738784237230759953)), ((nat_lit 0), (nat_lit
  19743800562199564322)), ((nat_lit 0), (nat_lit 4723523908046895058944)), ((nat_lit 0), (nat_lit
  296305330356602671105)), ((nat_lit 0), (nat_lit 591453254300953944064)), ((nat_lit 0), (nat_lit
  19604169250958278914)), ((nat_lit 0), (nat_lit 4741970670885601939712)), ((nat_lit 0), (nat_lit
  314752093195309551873)), ((nat_lit 0), (nat_lit 38050932089665159682)), ((nat_lit 0), (nat_lit
  4724676848316215136272)), ((nat_lit 0), (nat_lit 297458270625922748433)), ((nat_lit 0), (nat_lit
  20757109520278356242)), ((nat_lit 0), (nat_lit 4722443044063596847104)), ((nat_lit 0), (nat_lit
  295224466373304459265)), ((nat_lit 0), (nat_lit 590372390317655732224)), ((nat_lit 0), (nat_lit
  18523305267660067074)), ((nat_lit 0), (nat_lit 4740889806902303727872)), ((nat_lit 0), (nat_lit
  313671229212011340033)), ((nat_lit 0), (nat_lit 36970068106366947842)), ((nat_lit 0), (nat_lit
  1229482698273263634)), ((nat_lit 0), (nat_lit 4723595984332916924432)), ((nat_lit 0), (nat_lit
  296377406642624536593)), ((nat_lit 0), (nat_lit 19676245536980144402)), ((nat_lit 0), (nat_lit
  2382422967593340962)), ((nat_lit 0), (nat_lit 4722515120349618712592)), ((nat_lit 0), (nat_lit
  295296542659326324753)), ((nat_lit 0), (nat_lit 18595381553681932562)), ((nat_lit 0), (nat_lit
  1301558984295129122)), ((nat_lit 0), (nat_lit 4723528429307697504512)), ((nat_lit 0), (nat_lit
  296309851617405116673)), ((nat_lit 0), (nat_lit 19608690511760724482)), ((nat_lit 0), (nat_lit
  4722447565324399292672)), ((nat_lit 0), (nat_lit 295228987634106904833)), ((nat_lit 0), (nat_lit
  18527826528462512642)), ((nat_lit 0), (nat_lit 1234003959075709202)), ((nat_lit 16777216),
  (nat_lit 4740813228120477864192)), ((nat_lit 16777216), (nat_lit 313594650430185476353)),
  ((nat_lit 16777216), (nat_lit 608742574374536749312)), ((nat_lit 16777216), (nat_lit
  4759259990959184744960)), ((nat_lit 16777216), (nat_lit 332041413268892357121)), ((nat_lit
  16777216), (nat_lit 4723519405551091060752)), ((nat_lit 16777216), (nat_lit
  296300827860798672913)), ((nat_lit 16777216), (nat_lit 591448751805149945872)), ((nat_lit
  16777216), (nat_lit 19599666755154280722)), ((nat_lit 16777216), (nat_lit
  4741966168389797941520)), ((nat_lit 16777216), (nat_lit 314747590699505553681)), ((nat_lit
  16777216), (nat_lit 38046429593861161490)), ((nat_lit 16777216), (nat_lit
  4724672345820411138080)), ((nat_lit 16777216), (nat_lit 297453768130118750241)), ((nat_lit
  16777216), (nat_lit 20752607024474358050)), ((nat_lit 16777216), (nat_lit
  4722438541567792848912)), ((nat_lit 16777216), (nat_lit 295219963877500461073)), ((nat_lit
  16777216), (nat_lit 590367887821851734032)), ((nat_lit 16777216), (nat_lit
  18518802771856068882)), ((nat_lit 16777216), (nat_lit 4740885304406499729680)), ((nat_lit
  16777216), (nat_lit 313666726716207341841)), ((nat_lit 16777216), (nat_lit
  36965565610562949650)), ((nat_lit 16777216), (nat_lit 1224980202469265442)), ((nat_lit
  16777216), (nat_lit 4723591481837112926240)), ((nat_lit 16777216), (nat_lit
  296372904146820538401)), ((nat_lit 16777216), (nat_lit 19671743041176146210)), ((nat_lit
  16777216), (nat_lit 2377920471789342770)), ((nat_lit 16777216), (nat_lit
  4722510617853814714400)), ((nat_lit 16777216), (nat_lit 295292040163522326561)), ((nat_lit
  16777216), (nat_lit 18590879057877934370)), ((nat_lit 16777216), (nat_lit 1297056488491130930)),
  ((nat_lit 16777216), (nat_lit 4722370986542573428992)), ((nat_lit 16777216), (nat_lit
  295152408852281041153)), ((nat_lit 16777216), (nat_lit 590300332796632314112)), ((nat_lit
  16777216), (nat_lit 18451247746636648962)), ((nat_lit 16777216), (nat_lit
  4740817749381280309760)), ((nat_lit 16777216), (nat_lit 313599171690987921921)), ((nat_lit
  16777216), (nat_lit 36898010585343529730)), ((nat_lit 16777216), (nat_lit 1157425177249845522)),
  ((nat_lit 16777216), (nat_lit 4723523926811893506320)), ((nat_lit 16777216), (nat_lit
  296305349121601118481)), ((nat_lit 16777216), (nat_lit 19604188015956726290)), ((nat_lit
  16777216), (nat_lit 2310365446569922850)), ((nat_lit 16777216), (nat_lit 76561193951633682)),
  ((nat_lit 16777216), (nat_lit 4722443062828595294480)), ((nat_lit 16777216), (nat_lit
  295224485138302906641)), ((nat_lit 16777216), (nat_lit 18523324032658514450)), ((nat_lit
  16777216), (nat_lit 1229501463271711010)), ((nat_lit 16777216), (nat_lit 148637479973499170)),
  ((nat_lit 16777216), (nat_lit 4722375507803375874560)), ((nat_lit 16777216), (nat_lit
  295156930113083486721)), ((nat_lit 16777216), (nat_lit 18455769007439094530)), ((nat_lit
  16777216), (nat_lit 1161946438052291090)), ((nat_lit 16777216), (nat_lit 81082454754079250)),
  ((nat_lit 33554432), (nat_lit 4722366484046769430800)), ((nat_lit 33554432), (nat_lit
  295147906356477042961)), ((nat_lit 33554432), (nat_lit 590295830300828315920)), ((nat_lit
  33554432), (nat_lit 18446745250832650770)), ((nat_lit 33554432), (nat_lit
  4740813246885476311568)), ((nat_lit 33554432), (nat_lit 313594669195183923729)), ((nat_lit
  33554432), (nat_lit 36893508089539531538)), ((nat_lit 33554432), (nat_lit 1152922681445847330)),
  ((nat_lit 33554432), (nat_lit 4723519424316089508128)), ((nat_lit 33554432), (nat_lit
  296300846625797120289)), ((nat_lit 33554432), (nat_lit 19599685520152728098)), ((nat_lit
  33554432), (nat_lit 2305862950765924658)), ((nat_lit 33554432), (nat_lit 72058698147635490)),
  ((nat_lit 33554432), (nat_lit 4722438560332791296288)), ((nat_lit 33554432), (nat_lit
  295219982642498908449)), ((nat_lit 33554432), (nat_lit 18518821536854516258)), ((nat_lit
  33554432), (nat_lit 1224998967467712818)), ((nat_lit 33554432), (nat_lit 144134984169500978)),
  ((nat_lit 33554432), (nat_lit 4503672928215570)), ((nat_lit 33554432), (nat_lit
  4722371005307571876368)), ((nat_lit 33554432), (nat_lit 295152427617279488529)), ((nat_lit
  33554432), (nat_lit 18451266511635096338)), ((nat_lit 33554432), (nat_lit 1157443942248292898)),
  ((nat_lit 33554432), (nat_lit 76579958950081058)), ((nat_lit 33554432), (nat_lit
  9024933730661138)), ((nat_lit 50331648), (nat_lit 1177124217378)), ((nat_lit 50331648), (nat_lit
  4722366502811767878176)), ((nat_lit 50331648), (nat_lit 295147925121475490337)), ((nat_lit
  50331648), (nat_lit 18446764015831098146)), ((nat_lit 50331648), (nat_lit 1152941446444294706)),
  ((nat_lit 50331648), (nat_lit 72077463146082866)), ((nat_lit 50331648), (nat_lit
  4522437926662946))]
/-- The packed raises of the exponents of numerators. -/
def Et50 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4740813228120477864192)), ((nat_lit
  16777216), (nat_lit
  313594650430185476353)), ((nat_lit 16777216), (nat_lit 608742574374536749312)), ((nat_lit
  16777216), (nat_lit 4759259990959184744960)), ((nat_lit 16777216), (nat_lit
  332041413268892357121)), ((nat_lit 16777216), (nat_lit 4723519405551091060752)), ((nat_lit
  16777216), (nat_lit 296300827860798672913)), ((nat_lit 16777216), (nat_lit
  591448751805149945872)), ((nat_lit 16777216), (nat_lit 19599666755154280722)), ((nat_lit
  16777216), (nat_lit 4741966168389797941520)), ((nat_lit 16777216), (nat_lit
  314747590699505553681)), ((nat_lit 16777216), (nat_lit 38046429593861161490)), ((nat_lit
  16777216), (nat_lit 4724672345820411138080)), ((nat_lit 16777216), (nat_lit
  297453768130118750241)), ((nat_lit 16777216), (nat_lit 20752607024474358050)), ((nat_lit
  16777216), (nat_lit 4722438541567792848912)), ((nat_lit 16777216), (nat_lit
  295219963877500461073)), ((nat_lit 16777216), (nat_lit 590367887821851734032)), ((nat_lit
  16777216), (nat_lit 18518802771856068882)), ((nat_lit 16777216), (nat_lit
  4740885304406499729680)), ((nat_lit 16777216), (nat_lit 313666726716207341841)), ((nat_lit
  16777216), (nat_lit 36965565610562949650)), ((nat_lit 16777216), (nat_lit 1224980202469265442)),
  ((nat_lit 16777216), (nat_lit 4723591481837112926240)), ((nat_lit 16777216), (nat_lit
  296372904146820538401)), ((nat_lit 16777216), (nat_lit 19671743041176146210)), ((nat_lit
  16777216), (nat_lit 2377920471789342770)), ((nat_lit 16777216), (nat_lit
  4722510617853814714400)), ((nat_lit 16777216), (nat_lit 295292040163522326561)), ((nat_lit
  16777216), (nat_lit 18590879057877934370)), ((nat_lit 16777216), (nat_lit 1297056488491130930)),
  ((nat_lit 16777216), (nat_lit 4722370986542573428992)), ((nat_lit 16777216), (nat_lit
  295152408852281041153)), ((nat_lit 16777216), (nat_lit 590300332796632314112)), ((nat_lit
  16777216), (nat_lit 18451247746636648962)), ((nat_lit 16777216), (nat_lit
  4740817749381280309760)), ((nat_lit 16777216), (nat_lit 313599171690987921921)), ((nat_lit
  16777216), (nat_lit 36898010585343529730)), ((nat_lit 16777216), (nat_lit 1157425177249845522)),
  ((nat_lit 16777216), (nat_lit 4723523926811893506320)), ((nat_lit 16777216), (nat_lit
  296305349121601118481)), ((nat_lit 16777216), (nat_lit 19604188015956726290)), ((nat_lit
  16777216), (nat_lit 2310365446569922850)), ((nat_lit 16777216), (nat_lit 76561193951633682)),
  ((nat_lit 16777216), (nat_lit 4722443062828595294480)), ((nat_lit 16777216), (nat_lit
  295224485138302906641)), ((nat_lit 16777216), (nat_lit 18523324032658514450)), ((nat_lit
  16777216), (nat_lit 1229501463271711010)), ((nat_lit 16777216), (nat_lit 148637479973499170)),
  ((nat_lit 16777216), (nat_lit 4722375507803375874560)), ((nat_lit 16777216), (nat_lit
  295156930113083486721)), ((nat_lit 16777216), (nat_lit 18455769007439094530)), ((nat_lit
  16777216), (nat_lit 1161946438052291090)), ((nat_lit 16777216), (nat_lit 81082454754079250)),
  ((nat_lit 33554432), (nat_lit 4722366484046769430800)), ((nat_lit 33554432), (nat_lit
  295147906356477042961)), ((nat_lit 33554432), (nat_lit 590295830300828315920)), ((nat_lit
  33554432), (nat_lit 18446745250832650770)), ((nat_lit 33554432), (nat_lit
  4740813246885476311568)), ((nat_lit 33554432), (nat_lit 313594669195183923729)), ((nat_lit
  33554432), (nat_lit 36893508089539531538)), ((nat_lit 33554432), (nat_lit 1152922681445847330)),
  ((nat_lit 33554432), (nat_lit 4723519424316089508128)), ((nat_lit 33554432), (nat_lit
  296300846625797120289)), ((nat_lit 33554432), (nat_lit 19599685520152728098)), ((nat_lit
  33554432), (nat_lit 2305862950765924658)), ((nat_lit 33554432), (nat_lit 72058698147635490)),
  ((nat_lit 33554432), (nat_lit 4722438560332791296288)), ((nat_lit 33554432), (nat_lit
  295219982642498908449)), ((nat_lit 33554432), (nat_lit 18518821536854516258)), ((nat_lit
  33554432), (nat_lit 1224998967467712818)), ((nat_lit 33554432), (nat_lit 144134984169500978)),
  ((nat_lit 33554432), (nat_lit 4503672928215570)), ((nat_lit 33554432), (nat_lit
  4722371005307571876368)), ((nat_lit 33554432), (nat_lit 295152427617279488529)), ((nat_lit
  33554432), (nat_lit 18451266511635096338)), ((nat_lit 33554432), (nat_lit 1157443942248292898)),
  ((nat_lit 33554432), (nat_lit 76579958950081058)), ((nat_lit 33554432), (nat_lit
  9024933730661138)), ((nat_lit 50331648), (nat_lit 1177124217378)), ((nat_lit 50331648), (nat_lit
  4722366502811767878176)), ((nat_lit 50331648), (nat_lit 295147925121475490337)), ((nat_lit
  50331648), (nat_lit 18446764015831098146)), ((nat_lit 50331648), (nat_lit 1152941446444294706)),
  ((nat_lit 50331648), (nat_lit 72077463146082866)), ((nat_lit 50331648), (nat_lit
  4522437926662946))]
/-- The rows as pairs of natural numbers. -/
def V50 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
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
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C50 : Cols := ⟨[(nat_lit 1532495540865888857030418374469777392702130309272961022), (nat_lit
  1496577676626843260311920588169682895518862013366271), (nat_lit
  1461501637329574989551004300925365283842530738176), (nat_lit
  1427247691378031228377752996788344100380214272), (nat_lit
  1393795246979510026665226370435706098025472), (nat_lit
  1359801537763421512907379883283678494720), (nat_lit 5313015222717470547706236356665539586),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4722366501634643660798),
  (nat_lit 295147923944351272959), (nat_lit 18446762838706880768), (nat_lit 1152940269320077328),
  (nat_lit 72076286021865488), (nat_lit 4521260802445568), (nat_lit 0), (nat_lit 18764998447376)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  55117871124750), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
