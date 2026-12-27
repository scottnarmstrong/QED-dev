/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 34 to 35 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 34: 6 lines -/

/-- The exponents of the class 34. -/
noncomputable def A34 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65793), (nat_lit 66049),
  (nat_lit 69648), (nat_lit 69888), (nat_lit
  70144), (nat_lit 73744), (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184),
  (nat_lit 135424), (nat_lit 1048593), (nat_lit 1048833), (nat_lit 1049089), (nat_lit 1052688),
  (nat_lit 1052928), (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113),
  (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 34 with the total power of the variables off the face, packed. -/
def tE34 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65553) (nat_lit 0) .leaf)
  (nat_lit 65793) (nat_lit 0) (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf)) (nat_lit 69648)
  (nat_lit 0) (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0)
  (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf))) (nat_lit 73984) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 131089) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf
  (nat_lit 135184) (nat_lit 0) .leaf)) (nat_lit 135424) (nat_lit 0) (.node (.node .leaf (nat_lit
  1048593) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf))) (nat_lit 1049089) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052928)
  (nat_lit 0) (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf)) (nat_lit 1056784) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf))
  (nat_lit 1114128) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf)
  (nat_lit 1114368) (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf)) (nat_lit
  1114624) (nat_lit 0) (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118224)
  (nat_lit 0) .leaf)))) (nat_lit 1118464) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node .leaf (nat_lit
  1179664) (nat_lit 0) .leaf)) (nat_lit 1179904) (nat_lit 0) (.node (.node .leaf (nat_lit 1183744)
  (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node .leaf (nat_lit 2097409) (nat_lit 0)
  .leaf))) (nat_lit 2101264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101504) (nat_lit 0)
  .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf)) (nat_lit
  2162944) (nat_lit 0) (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777233)
  (nat_lit 0) .leaf))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16777729) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781568)
  (nat_lit 0) .leaf)) (nat_lit 16781824) (nat_lit 0) (.node (.node .leaf (nat_lit 16785424)
  (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) .leaf)) (nat_lit 16842753) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16842769) (nat_lit 0) (.node
  .leaf (nat_lit 16843008) (nat_lit 0) .leaf)) (nat_lit 16843009) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit 16846848) (nat_lit 0) .leaf))))) (nat_lit
  16846864) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16847104)
  (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) (.node .leaf (nat_lit 16908289) (nat_lit 0)
  .leaf)) (nat_lit 16908304) (nat_lit 0) (.node (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf)
  (nat_lit 16912384) (nat_lit 0) (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf))) (nat_lit
  17825808) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit
  17826049) (nat_lit 0) (.node .leaf (nat_lit 17826304) (nat_lit 0) .leaf)) (nat_lit 17829888)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144)
  (nat_lit 0) .leaf))) (nat_lit 17833984) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) (.node .leaf (nat_lit 17891344)
  (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit 0) (.node (.node .leaf (nat_lit 17895424)
  (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) .leaf)) (nat_lit 18874369) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) (.node
  .leaf (nat_lit 18878464) (nat_lit 0) .leaf)) (nat_lit 18939904) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554433) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) .leaf)))) (nat_lit
  33554688) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33554689) (nat_lit 0)
  .leaf) (nat_lit 33554944) (nat_lit 0) (.node .leaf (nat_lit 33558528) (nat_lit 0) .leaf))
  (nat_lit 33558544) (nat_lit 0) (.node (.node .leaf (nat_lit 33558784) (nat_lit 0) .leaf)
  (nat_lit 33562624) (nat_lit 0) .leaf)) (nat_lit 33619968) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0) (.node .leaf (nat_lit
  33620224) (nat_lit 0) .leaf)) (nat_lit 33624064) (nat_lit 0) (.node (.node .leaf (nat_lit
  33685504) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) .leaf))) (nat_lit 34603009) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit 34603264)
  (nat_lit 0) (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)) (nat_lit 34668544) (nat_lit 0)
  (.node (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf) (nat_lit 50331648) (nat_lit 0) .leaf))
  (nat_lit 50331649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331664) (nat_lit 0) .leaf)
  (nat_lit 50331904) (nat_lit 0) (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf)) (nat_lit
  50397184) (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit
  67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E34 : List (List ℕ) := (keysK tE34).map (digsK 7)
/-- The rows of the class 34, with the losses. -/
def U34 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, -2, -1, 0, 0, 0, 2], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 1, 1, 0, 0, 1,
  -1, 1], [0, 1, 1, 0, 1, 0, -1, 1], [0, 1, 1, 0, 1, 1, -2, 1], [1, 0, 0, 1, 0, 1, -1, 1], [1, 0,
  0, 1, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2,
  1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0,
  0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0,
  0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 34. -/
def S34 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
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
  1], []), ([0, -2, -1, 0, 0, 0, 2], [])]
theorem ok34 : FacetFamily.Ok 6 (A34.map fun a => (a, 1)) U34 ![15, 15, 25, 25, 38, 38] 42 4 S34 :=
  by decide +kernel
/-- The facet family of the class 34. -/
noncomputable def F34 : FacetFamily 6 := FacetFamily.ofCheck (A34.map fun a => (a, 1)) U34 _ _ 4
  S34 ok34
/-- The packed raises of the exponents. -/
def As34 : List ℕ := [(nat_lit 80281383147949749501952), (nat_lit 75854164570259457114128),
  (nat_lit
  76149312775674204917760), (nat_lit 4741966166109135634433), (nat_lit 314747588418843246609),
  (nat_lit 609895793833591050241), (nat_lit 4760413210422819225600), (nat_lit
  333194632732526837776), (nat_lit 80282536368526083621120), (nat_lit 75855317790835791233296),
  (nat_lit 4743119386685469753601), (nat_lit 315900808995177365777), (nat_lit
  80280302267546254446592), (nat_lit 75853083689855962058768), (nat_lit 76148231895270709862400),
  (nat_lit 4740885285705640579073), (nat_lit 313666708015348191249), (nat_lit
  608814913430095994881), (nat_lit 4759332330019324170240), (nat_lit 332113752329031782416),
  (nat_lit 75559088705017548374304), (nat_lit 4723591461968291107074), (nat_lit
  80281455488122588565760), (nat_lit 296372884277998719250), (nat_lit 75854236910432296177936),
  (nat_lit 591521089692746522882), (nat_lit 19671723176934506785), (nat_lit
  4742038506281974698241), (nat_lit 314819928591682310417), (nat_lit 38118767490618097952),
  (nat_lit 75560241925593882493472), (nat_lit 4724744682544625226242), (nat_lit
  297526104854332838418), (nat_lit 20824943753268625953), (nat_lit 80280374607719093510400),
  (nat_lit 75853156030028801122576), (nat_lit 4740957625878479642881), (nat_lit
  313739048188187255057), (nat_lit 75559161045190387438112), (nat_lit 4723663802141130170882),
  (nat_lit 296445224450837783058), (nat_lit 19744063349773570593)]
/-- The packed raises of all exponents. -/
def Es34 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 80281383147949749501952)), ((nat_lit 0),
  (nat_lit
  75854164570259457114128)), ((nat_lit 0), (nat_lit 76149312775674204917760)), ((nat_lit 0),
  (nat_lit 4741966166109135634433)), ((nat_lit 0), (nat_lit 314747588418843246609)), ((nat_lit 0),
  (nat_lit 609895793833591050241)), ((nat_lit 0), (nat_lit 4760413210422819225600)), ((nat_lit 0),
  (nat_lit 333194632732526837776)), ((nat_lit 0), (nat_lit 80282536368526083621120)), ((nat_lit
  0), (nat_lit 75855317790835791233296)), ((nat_lit 0), (nat_lit 4743119386685469753601)),
  ((nat_lit 0), (nat_lit 315900808995177365777)), ((nat_lit 0), (nat_lit
  80280302267546254446592)), ((nat_lit 0), (nat_lit 75853083689855962058768)), ((nat_lit 0),
  (nat_lit 76148231895270709862400)), ((nat_lit 0), (nat_lit 4740885285705640579073)), ((nat_lit
  0), (nat_lit 313666708015348191249)), ((nat_lit 0), (nat_lit 608814913430095994881)), ((nat_lit
  0), (nat_lit 4759332330019324170240)), ((nat_lit 0), (nat_lit 332113752329031782416)), ((nat_lit
  0), (nat_lit 75559088705017548374304)), ((nat_lit 0), (nat_lit 4723591461968291107074)),
  ((nat_lit 0), (nat_lit 80281455488122588565760)), ((nat_lit 0), (nat_lit
  296372884277998719250)), ((nat_lit 0), (nat_lit 75854236910432296177936)), ((nat_lit 0),
  (nat_lit 591521089692746522882)), ((nat_lit 0), (nat_lit 19671723176934506785)), ((nat_lit 0),
  (nat_lit 4742038506281974698241)), ((nat_lit 0), (nat_lit 314819928591682310417)), ((nat_lit 0),
  (nat_lit 38118767490618097952)), ((nat_lit 0), (nat_lit 75560241925593882493472)), ((nat_lit 0),
  (nat_lit 4724744682544625226242)), ((nat_lit 0), (nat_lit 297526104854332838418)), ((nat_lit 0),
  (nat_lit 20824943753268625953)), ((nat_lit 0), (nat_lit 80280374607719093510400)), ((nat_lit 0),
  (nat_lit 75853156030028801122576)), ((nat_lit 0), (nat_lit 4740957625878479642881)), ((nat_lit
  0), (nat_lit 313739048188187255057)), ((nat_lit 0), (nat_lit 75559161045190387438112)),
  ((nat_lit 0), (nat_lit 4723663802141130170882)), ((nat_lit 0), (nat_lit 296445224450837783058)),
  ((nat_lit 0), (nat_lit 19744063349773570593)), ((nat_lit 16777216), (nat_lit
  80280230227613390540800)), ((nat_lit 16777216), (nat_lit 75853011649923098152976)), ((nat_lit
  16777216), (nat_lit 76148159855337845956608)), ((nat_lit 16777216), (nat_lit
  4740813245772776673281)), ((nat_lit 16777216), (nat_lit 313594668082484285457)), ((nat_lit
  16777216), (nat_lit 608742873497232089089)), ((nat_lit 16777216), (nat_lit
  4759260290086460264448)), ((nat_lit 16777216), (nat_lit 332041712396167876624)), ((nat_lit
  16777216), (nat_lit 75559016665084684468512)), ((nat_lit 16777216), (nat_lit
  4723519422035427201282)), ((nat_lit 16777216), (nat_lit 80281383448189724659968)), ((nat_lit
  16777216), (nat_lit 296300844345134813458)), ((nat_lit 16777216), (nat_lit
  75854164870499432272144)), ((nat_lit 16777216), (nat_lit 591449049759882617090)), ((nat_lit
  16777216), (nat_lit 19599683244070600993)), ((nat_lit 16777216), (nat_lit
  4741966466349110792449)), ((nat_lit 16777216), (nat_lit 314747888658818404625)), ((nat_lit
  16777216), (nat_lit 38046727557754192160)), ((nat_lit 16777216), (nat_lit
  75560169885661018587680)), ((nat_lit 16777216), (nat_lit 4724672642611761320450)), ((nat_lit
  16777216), (nat_lit 297454064921468932626)), ((nat_lit 16777216), (nat_lit
  20752903820404720161)), ((nat_lit 16777216), (nat_lit 75557935784681189413152)), ((nat_lit
  16777216), (nat_lit 4722438541631932145922)), ((nat_lit 16777216), (nat_lit
  295219963941639758098)), ((nat_lit 16777216), (nat_lit 75853083990095937216784)), ((nat_lit
  16777216), (nat_lit 590368169356387561730)), ((nat_lit 16777216), (nat_lit
  18518802840575545633)), ((nat_lit 16777216), (nat_lit 4740885585945615737089)), ((nat_lit
  16777216), (nat_lit 313667008255323349265)), ((nat_lit 16777216), (nat_lit
  36965847154259136800)), ((nat_lit 16777216), (nat_lit 1224979103226073634)), ((nat_lit
  16777216), (nat_lit 75559089005257523532320)), ((nat_lit 16777216), (nat_lit
  4723591762208266265090)), ((nat_lit 16777216), (nat_lit 296373184517973877266)), ((nat_lit
  16777216), (nat_lit 19672023416909664801)), ((nat_lit 16777216), (nat_lit 2378199679560192802)),
  ((nat_lit 16777216), (nat_lit 75558008124854028476960)), ((nat_lit 16777216), (nat_lit
  4722510881804771209730)), ((nat_lit 16777216), (nat_lit 295292304114478821906)), ((nat_lit
  16777216), (nat_lit 18591143013414609441)), ((nat_lit 16777216), (nat_lit 1297319276065137442)),
  ((nat_lit 33554432), (nat_lit 75557863744748325507360)), ((nat_lit 33554432), (nat_lit
  4722366501699068240130)), ((nat_lit 33554432), (nat_lit 295147924008775852306)), ((nat_lit
  33554432), (nat_lit 75853011950163073310992)), ((nat_lit 33554432), (nat_lit
  590296129423523655938)), ((nat_lit 33554432), (nat_lit 18446762907711639841)), ((nat_lit
  33554432), (nat_lit 4740813546012751831297)), ((nat_lit 33554432), (nat_lit
  313594968322459443473)), ((nat_lit 33554432), (nat_lit 36893807221395231008)), ((nat_lit
  33554432), (nat_lit 1152939170362167842)), ((nat_lit 33554432), (nat_lit
  75559016965324659626528)), ((nat_lit 33554432), (nat_lit 4723519722275402359298)), ((nat_lit
  33554432), (nat_lit 296301144585109971474)), ((nat_lit 33554432), (nat_lit
  19599983484045759009)), ((nat_lit 33554432), (nat_lit 2306159746696287010)), ((nat_lit
  33554432), (nat_lit 72058766867112482)), ((nat_lit 33554432), (nat_lit
  75557936084921164571168)), ((nat_lit 33554432), (nat_lit 4722438841871907303938)), ((nat_lit
  33554432), (nat_lit 295220264181614916114)), ((nat_lit 33554432), (nat_lit
  18519103080550703649)), ((nat_lit 33554432), (nat_lit 1225279343201231650)), ((nat_lit
  33554432), (nat_lit 144398939706176290)), ((nat_lit 50331648), (nat_lit 18834003206690)),
  ((nat_lit 50331648), (nat_lit 75557864044988300665376)), ((nat_lit 50331648), (nat_lit
  4722366801939043398146)), ((nat_lit 50331648), (nat_lit 295148224248751010322)), ((nat_lit
  50331648), (nat_lit 18447063147686797857)), ((nat_lit 50331648), (nat_lit 1153239410337325858)),
  ((nat_lit 50331648), (nat_lit 72359006842270498)), ((nat_lit 67108864), (nat_lit
  319073978364706))]
/-- The packed raises of the exponents of numerators. -/
def Et34 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 80280230227613390540800)), ((nat_lit
  16777216), (nat_lit
  75853011649923098152976)), ((nat_lit 16777216), (nat_lit 76148159855337845956608)), ((nat_lit
  16777216), (nat_lit 4740813245772776673281)), ((nat_lit 16777216), (nat_lit
  313594668082484285457)), ((nat_lit 16777216), (nat_lit 608742873497232089089)), ((nat_lit
  16777216), (nat_lit 4759260290086460264448)), ((nat_lit 16777216), (nat_lit
  332041712396167876624)), ((nat_lit 16777216), (nat_lit 75559016665084684468512)), ((nat_lit
  16777216), (nat_lit 4723519422035427201282)), ((nat_lit 16777216), (nat_lit
  80281383448189724659968)), ((nat_lit 16777216), (nat_lit 296300844345134813458)), ((nat_lit
  16777216), (nat_lit 75854164870499432272144)), ((nat_lit 16777216), (nat_lit
  591449049759882617090)), ((nat_lit 16777216), (nat_lit 19599683244070600993)), ((nat_lit
  16777216), (nat_lit 4741966466349110792449)), ((nat_lit 16777216), (nat_lit
  314747888658818404625)), ((nat_lit 16777216), (nat_lit 38046727557754192160)), ((nat_lit
  16777216), (nat_lit 75560169885661018587680)), ((nat_lit 16777216), (nat_lit
  4724672642611761320450)), ((nat_lit 16777216), (nat_lit 297454064921468932626)), ((nat_lit
  16777216), (nat_lit 20752903820404720161)), ((nat_lit 16777216), (nat_lit
  75557935784681189413152)), ((nat_lit 16777216), (nat_lit 4722438541631932145922)), ((nat_lit
  16777216), (nat_lit 295219963941639758098)), ((nat_lit 16777216), (nat_lit
  75853083990095937216784)), ((nat_lit 16777216), (nat_lit 590368169356387561730)), ((nat_lit
  16777216), (nat_lit 18518802840575545633)), ((nat_lit 16777216), (nat_lit
  4740885585945615737089)), ((nat_lit 16777216), (nat_lit 313667008255323349265)), ((nat_lit
  16777216), (nat_lit 36965847154259136800)), ((nat_lit 16777216), (nat_lit 1224979103226073634)),
  ((nat_lit 16777216), (nat_lit 75559089005257523532320)), ((nat_lit 16777216), (nat_lit
  4723591762208266265090)), ((nat_lit 16777216), (nat_lit 296373184517973877266)), ((nat_lit
  16777216), (nat_lit 19672023416909664801)), ((nat_lit 16777216), (nat_lit 2378199679560192802)),
  ((nat_lit 16777216), (nat_lit 75558008124854028476960)), ((nat_lit 16777216), (nat_lit
  4722510881804771209730)), ((nat_lit 16777216), (nat_lit 295292304114478821906)), ((nat_lit
  16777216), (nat_lit 18591143013414609441)), ((nat_lit 16777216), (nat_lit 1297319276065137442)),
  ((nat_lit 33554432), (nat_lit 75557863744748325507360)), ((nat_lit 33554432), (nat_lit
  4722366501699068240130)), ((nat_lit 33554432), (nat_lit 295147924008775852306)), ((nat_lit
  33554432), (nat_lit 75853011950163073310992)), ((nat_lit 33554432), (nat_lit
  590296129423523655938)), ((nat_lit 33554432), (nat_lit 18446762907711639841)), ((nat_lit
  33554432), (nat_lit 4740813546012751831297)), ((nat_lit 33554432), (nat_lit
  313594968322459443473)), ((nat_lit 33554432), (nat_lit 36893807221395231008)), ((nat_lit
  33554432), (nat_lit 1152939170362167842)), ((nat_lit 33554432), (nat_lit
  75559016965324659626528)), ((nat_lit 33554432), (nat_lit 4723519722275402359298)), ((nat_lit
  33554432), (nat_lit 296301144585109971474)), ((nat_lit 33554432), (nat_lit
  19599983484045759009)), ((nat_lit 33554432), (nat_lit 2306159746696287010)), ((nat_lit
  33554432), (nat_lit 72058766867112482)), ((nat_lit 33554432), (nat_lit
  75557936084921164571168)), ((nat_lit 33554432), (nat_lit 4722438841871907303938)), ((nat_lit
  33554432), (nat_lit 295220264181614916114)), ((nat_lit 33554432), (nat_lit
  18519103080550703649)), ((nat_lit 33554432), (nat_lit 1225279343201231650)), ((nat_lit
  33554432), (nat_lit 144398939706176290)), ((nat_lit 50331648), (nat_lit 18834003206690)),
  ((nat_lit 50331648), (nat_lit 75557864044988300665376)), ((nat_lit 50331648), (nat_lit
  4722366801939043398146)), ((nat_lit 50331648), (nat_lit 295148224248751010322)), ((nat_lit
  50331648), (nat_lit 18447063147686797857)), ((nat_lit 50331648), (nat_lit 1153239410337325858)),
  ((nat_lit 50331648), (nat_lit 72359006842270498)), ((nat_lit 67108864), (nat_lit
  319073978364706))]
/-- The rows as pairs of natural numbers. -/
def V34 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0),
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
def C34 : Cols := ⟨[(nat_lit 1569275433846670189599148415457052050126980309696093618174), (nat_lit
  1532495540865887498559406682284545177447157851567945728), (nat_lit
  1496577676625484789300228402937467640546404308352000), (nat_lit
  1461501635971103977858820278817674468236017532927), (nat_lit
  1427246332907018267305191802174367439678078976), (nat_lit
  1392436774669743629217157000481387268014080), (nat_lit
  5440527588062689840852337824830212540418), (nat_lit 1330527338889299954891005307651096576)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 75557864026154297458686), (nat_lit 4722366783105040191456), (nat_lit
  295148205414747803632), (nat_lit 18447044313683591167), (nat_lit 1153220576334119168), (nat_lit
  72340172839063808), (nat_lit 0), (nat_lit 300239975158016)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881885922267358), (nat_lit 0)]⟩
/-! ### The class 35: 6 lines -/

/-- The exponents of the class 35. -/
noncomputable def A35 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  8449), (nat_lit 8464), (nat_lit
  65793), (nat_lit 65808), (nat_lit 65824), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 73984), (nat_lit 131329), (nat_lit 131344), (nat_lit 135424), (nat_lit 1052673),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1056769),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114144),
  (nat_lit 1114368), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224),
  (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904),
  (nat_lit 1183744), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689),
  (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 35 with the total power of the variables off the face, packed. -/
def tE35 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 8449)
  (nat_lit 0) (.node (.node .leaf (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0)
  (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65824) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) (.node .leaf
  (nat_lit 69904) (nat_lit 0) .leaf)) (nat_lit 73984) (nat_lit 0) (.node (.node .leaf (nat_lit
  131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node .leaf (nat_lit 135424) (nat_lit
  0) .leaf)))) (nat_lit 1052673) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0)
  .leaf)) (nat_lit 1052944) (nat_lit 0) (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf)
  (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf))) (nat_lit
  1114113) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit
  1114144) (nat_lit 0) (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf)) (nat_lit 1114384)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit
  0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf))))) (nat_lit 1118464) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649)
  (nat_lit 0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)) (nat_lit 1179904) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) (.node
  .leaf (nat_lit 2101264) (nat_lit 0) .leaf))) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2162944) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) (.node .leaf (nat_lit 16777504)
  (nat_lit 0) .leaf)))) (nat_lit 16781313) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16781328) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node .leaf (nat_lit 16781568)
  (nat_lit 0) .leaf)) (nat_lit 16781569) (nat_lit 0) (.node (.node .leaf (nat_lit 16781584)
  (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node .leaf (nat_lit 16785424) (nat_lit 0)
  .leaf))) (nat_lit 16785664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842753) (nat_lit
  0) .leaf) (nat_lit 16842768) (nat_lit 0) (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf))
  (nat_lit 16843008) (nat_lit 0) (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)
  (nat_lit 16843024) (nat_lit 0) .leaf))))) (nat_lit 16846848) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0)
  (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf)) (nat_lit 16850944) (nat_lit 0) (.node (.node
  .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) (.node .leaf (nat_lit
  16908544) (nat_lit 0) .leaf))) (nat_lit 16912384) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) (.node .leaf (nat_lit
  17825824) (nat_lit 0) .leaf)) (nat_lit 17826048) (nat_lit 0) (.node (.node .leaf (nat_lit
  17826064) (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) (.node .leaf (nat_lit 17829889)
  (nat_lit 0) .leaf)))) (nat_lit 17829904) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17830144) (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) (.node .leaf (nat_lit 17891328)
  (nat_lit 0) .leaf)) (nat_lit 17891329) (nat_lit 0) (.node (.node .leaf (nat_lit 17891344)
  (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf (nat_lit 17895424) (nat_lit 0)
  .leaf))) (nat_lit 17956864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18874369) (nat_lit
  0) .leaf) (nat_lit 18874384) (nat_lit 0) (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf))
  (nat_lit 18878464) (nat_lit 0) (.node (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf)
  (nat_lit 33554433) (nat_lit 0) .leaf)))) (nat_lit 33554448) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) (.node
  .leaf (nat_lit 33554689) (nat_lit 0) .leaf)) (nat_lit 33554704) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node .leaf (nat_lit
  33558544) (nat_lit 0) .leaf))) (nat_lit 33558784) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33562624) (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) (.node .leaf (nat_lit
  33619969) (nat_lit 0) .leaf)) (nat_lit 33619984) (nat_lit 0) (.node (.node .leaf (nat_lit
  33620224) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit 0) (.node .leaf (nat_lit 33685504)
  (nat_lit 0) .leaf)))) (nat_lit 34603008) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) (.node .leaf (nat_lit 34603264)
  (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node .leaf (nat_lit 34668544)
  (nat_lit 0) .leaf) (nat_lit 35651584) (nat_lit 0) (.node .leaf (nat_lit 50331648) (nat_lit 0)
  .leaf))) (nat_lit 50331649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331664) (nat_lit
  0) .leaf) (nat_lit 50331904) (nat_lit 0) (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf))
  (nat_lit 50397184) (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf)
  (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E35 : List (List ℕ) := (keysK tE35).map (digsK 7)
/-- The rows of the class 35, with the losses. -/
def U35 : List (List ℤ) := [[-2, -1, -2, 0, 0, -1, 4], [-2, -1, 0, 0, 0, 0, 2], [0, 0, -1, 0, 0,
  0, 1], [0, 0, 0, 1, 1, 0,
  -1, 1], [0, 0, 1, 0, 0, 1, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1,
  1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0,
  0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 35. -/
def S35 : List (List ℤ × List (List ℤ)) := [([-2, -1, -2, 0, 0, -1, 4], [[0, 0, 2, 0, 0, 0, 1],
  [0, 0, 2, 0, 2, 0, 1], [0, 0, 2, 2, 0, 0,
  1], [2, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 2, 0, 1], [2, 0, 0, 2, 0, 0, 1]]), ([1, 1, 1, 0, 1, 1,
  -2, 1], [[0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 2, 0, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0,
  1], [0, 2, 0, 0, 0, 0, 1], [0, 2, 0, 2, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 2,
  2, 1], [0, 2, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0,
  1, 2, 1], [0, 0, 1, 1, 0, 2, 1], [0, 2, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 0,
  2, 1]]), ([1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 1,
  0, 1, 1], [0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 2, 0,
  1, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 2, 0, 1, 1]]), ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1,
  2, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1,
  2, 1], [0, 1, 0, 0, 2, 1, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 1, 1]]), ([1, 1, 1, 1, 1,
  1, -3, 1], [[0, 0, 1, 1, 1, 0, 1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 1, 0, 0, 1], [0, 0, 3, 0, 1,
  2, 2], [0, 0, 3, 1, 0, 2, 2], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 2, 0, 0, 0, 1,
  1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 1, 0, 0, 1], [0, 2, 1, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1],
  [1, 0, 0, 1, 1, 0, 1], [1, 1, 0, 0, 0, 1, 1], [1, 2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 1, 0, 1], [2,
  0, 0, 1, 0, 0, 1], [3, 0, 0, 0, 1, 2, 2], [3, 0, 0, 1, 0, 2, 2]]), ([0, 0, -1, 0, 0, 0, 1], [[0,
  0, 1, 1, 2, 0, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [0, 1,
  1, 1, 0, 0, 1], [0, 1, 1, 2, 0, 0, 1], [0, 2, 1, 0, 1, 0, 1], [0, 2, 1, 1, 0, 0, 1], [1, 0, 1,
  0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 0, 1, 1, 0, 0, 1], [1, 0, 1, 2, 0, 0, 1], [1, 0, 2, 0,
  1, 2, 2], [1, 0, 2, 1, 0, 2, 2]]), ([0, 0, 1, 0, 0, 1, -1, 1], [[0, 3, 0, 0, 0, 1, 1], [3, 0, 0,
  0, 3, 2, 2], [3, 0, 0, 3, 0, 2, 2]]), ([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 1, 1, 1], [0, 2,
  0, 1, 0, 1, 1], [1, 2, 1, 0, 0, 2, 2], [2, 0, 1, 0, 1, 2, 2], [2, 0, 1, 1, 0, 2, 2]]), ([0, 0,
  0, 1, 1, 0, -1, 1], [])]
theorem ok35 : FacetFamily.Ok 6 (A35.map fun a => (a, 1)) U35 ![12, 22, 24, 35, 35, 36] 44 4 S35 :=
  by decide +kernel
/-- The facet family of the class 35. -/
noncomputable def F35 : FacetFamily 6 := FacetFamily.ofCheck (A35.map fun a => (a, 1)) U35 _ _ 4
  S35 ok35
/-- The packed raises of the exponents. -/
def As35 : List ℕ := [(nat_lit 18523305340927213568), (nat_lit 1229482771824508945), (nat_lit
  2382405449243688960),
  (nat_lit 18527810113349095424), (nat_lit 1233987544246390801), (nat_lit 18519083211730976768),
  (nat_lit 1225260642628272145), (nat_lit 2378183320047452160), (nat_lit 76842737630973986),
  (nat_lit 18523587984152858624), (nat_lit 1229765415050154001), (nat_lit 81347510052855842),
  (nat_lit 18519365854956621824), (nat_lit 1225543285853917201), (nat_lit 77125380856619042),
  (nat_lit 313599152857253150977), (nat_lit 296305330288150446354), (nat_lit
  297458252965569626369), (nat_lit 295224466377581592609), (nat_lit 296377389055000772624),
  (nat_lit 313603657629675032833), (nat_lit 296309835060572328210), (nat_lit
  295228971150003474465), (nat_lit 313594930728056914177), (nat_lit 296301108158954209554),
  (nat_lit 297454030836373389569), (nat_lit 295220244248385355809), (nat_lit
  296373166925804535824), (nat_lit 295152690253956911395), (nat_lit 313599435500478796033),
  (nat_lit 296305612931376091410), (nat_lit 295224749020807237665), (nat_lit
  295157195026378793251), (nat_lit 313595213371282559233), (nat_lit 296301390802179854610),
  (nat_lit 295220526891611000865), (nat_lit 295152972897182556451), (nat_lit
  608747059140429414656), (nat_lit 591453236571326710033), (nat_lit 590372372660757856288),
  (nat_lit 608742837011233177856), (nat_lit 591449014442130473233), (nat_lit
  590368150531561619488), (nat_lit 590300596537133175074)]
/-- The packed raises of all exponents. -/
def Es35 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18523305340927213568)), ((nat_lit 0), (nat_lit
  1229482771824508945)),
  ((nat_lit 0), (nat_lit 2382405449243688960)), ((nat_lit 0), (nat_lit 18527810113349095424)),
  ((nat_lit 0), (nat_lit 1233987544246390801)), ((nat_lit 0), (nat_lit 18519083211730976768)),
  ((nat_lit 0), (nat_lit 1225260642628272145)), ((nat_lit 0), (nat_lit 2378183320047452160)),
  ((nat_lit 0), (nat_lit 76842737630973986)), ((nat_lit 0), (nat_lit 18523587984152858624)),
  ((nat_lit 0), (nat_lit 1229765415050154001)), ((nat_lit 0), (nat_lit 81347510052855842)),
  ((nat_lit 0), (nat_lit 18519365854956621824)), ((nat_lit 0), (nat_lit 1225543285853917201)),
  ((nat_lit 0), (nat_lit 77125380856619042)), ((nat_lit 0), (nat_lit 313599152857253150977)),
  ((nat_lit 0), (nat_lit 296305330288150446354)), ((nat_lit 0), (nat_lit 297458252965569626369)),
  ((nat_lit 0), (nat_lit 295224466377581592609)), ((nat_lit 0), (nat_lit 296377389055000772624)),
  ((nat_lit 0), (nat_lit 313603657629675032833)), ((nat_lit 0), (nat_lit 296309835060572328210)),
  ((nat_lit 0), (nat_lit 295228971150003474465)), ((nat_lit 0), (nat_lit 313594930728056914177)),
  ((nat_lit 0), (nat_lit 296301108158954209554)), ((nat_lit 0), (nat_lit 297454030836373389569)),
  ((nat_lit 0), (nat_lit 295220244248385355809)), ((nat_lit 0), (nat_lit 296373166925804535824)),
  ((nat_lit 0), (nat_lit 295152690253956911395)), ((nat_lit 0), (nat_lit 313599435500478796033)),
  ((nat_lit 0), (nat_lit 296305612931376091410)), ((nat_lit 0), (nat_lit 295224749020807237665)),
  ((nat_lit 0), (nat_lit 295157195026378793251)), ((nat_lit 0), (nat_lit 313595213371282559233)),
  ((nat_lit 0), (nat_lit 296301390802179854610)), ((nat_lit 0), (nat_lit 295220526891611000865)),
  ((nat_lit 0), (nat_lit 295152972897182556451)), ((nat_lit 0), (nat_lit 608747059140429414656)),
  ((nat_lit 0), (nat_lit 591453236571326710033)), ((nat_lit 0), (nat_lit 590372372660757856288)),
  ((nat_lit 0), (nat_lit 608742837011233177856)), ((nat_lit 0), (nat_lit 591449014442130473233)),
  ((nat_lit 0), (nat_lit 590368150531561619488)), ((nat_lit 0), (nat_lit 590300596537133175074)),
  ((nat_lit 16777216), (nat_lit 18518801741317734400)), ((nat_lit 16777216), (nat_lit
  1224979172215029777)), ((nat_lit 16777216), (nat_lit 2377901849634209792)), ((nat_lit 16777216),
  (nat_lit 18451247746889289986)), ((nat_lit 16777216), (nat_lit 1157425177786585363)), ((nat_lit
  16777216), (nat_lit 2310347855205765378)), ((nat_lit 16777216), (nat_lit 76561267217731618)),
  ((nat_lit 16777216), (nat_lit 18523306513739616256)), ((nat_lit 16777216), (nat_lit
  1229483944636911633)), ((nat_lit 16777216), (nat_lit 18455752519311171842)), ((nat_lit
  16777216), (nat_lit 1161929950208467219)), ((nat_lit 16777216), (nat_lit 81066039639613474)),
  ((nat_lit 16777216), (nat_lit 18447025617693053186)), ((nat_lit 16777216), (nat_lit
  1153203048590348563)), ((nat_lit 16777216), (nat_lit 2306125726009528578)), ((nat_lit 16777216),
  (nat_lit 72339138021494818)), ((nat_lit 16777216), (nat_lit 18519084384543379456)), ((nat_lit
  16777216), (nat_lit 1225261815440674833)), ((nat_lit 16777216), (nat_lit 4785143593050404)),
  ((nat_lit 16777216), (nat_lit 18451530390114935042)), ((nat_lit 16777216), (nat_lit
  1157707821012230419)), ((nat_lit 16777216), (nat_lit 76843910443376674)), ((nat_lit 16777216),
  (nat_lit 9289916014932260)), ((nat_lit 16777216), (nat_lit 18447308260918698242)), ((nat_lit
  16777216), (nat_lit 1153485691815993619)), ((nat_lit 16777216), (nat_lit 72621781247139874)),
  ((nat_lit 16777216), (nat_lit 5067786818695460)), ((nat_lit 16777216), (nat_lit
  313594649257643671809)), ((nat_lit 16777216), (nat_lit 296300826688540967186)), ((nat_lit
  16777216), (nat_lit 297453749365960147201)), ((nat_lit 16777216), (nat_lit
  295219962777972113441)), ((nat_lit 16777216), (nat_lit 296372885455391293456)), ((nat_lit
  16777216), (nat_lit 295152408783543669027)), ((nat_lit 16777216), (nat_lit
  313599154030065553665)), ((nat_lit 16777216), (nat_lit 296305331460962849042)), ((nat_lit
  16777216), (nat_lit 295224467550393995297)), ((nat_lit 16777216), (nat_lit
  295156913555965550883)), ((nat_lit 16777216), (nat_lit 295148186654347432227)), ((nat_lit
  16777216), (nat_lit 313594931900869316865)), ((nat_lit 16777216), (nat_lit
  296301109331766612242)), ((nat_lit 16777216), (nat_lit 295220245421197758497)), ((nat_lit
  16777216), (nat_lit 295152691426769314083)), ((nat_lit 16777216), (nat_lit
  295148469297573077283)), ((nat_lit 16777216), (nat_lit 608742555540819935488)), ((nat_lit
  16777216), (nat_lit 591448732971717230865)), ((nat_lit 16777216), (nat_lit
  590367869061148377120)), ((nat_lit 16777216), (nat_lit 590300315066719932706)), ((nat_lit
  16777216), (nat_lit 590296092937523695906)), ((nat_lit 33554432), (nat_lit
  18446744147279810818)), ((nat_lit 33554432), (nat_lit 1152921578177106195)), ((nat_lit
  33554432), (nat_lit 2305844255596286210)), ((nat_lit 33554432), (nat_lit 72057667608252450)),
  ((nat_lit 33554432), (nat_lit 18518802914130137088)), ((nat_lit 33554432), (nat_lit
  1224980345027432465)), ((nat_lit 33554432), (nat_lit 4503673179808036)), ((nat_lit 33554432),
  (nat_lit 18451248919701692674)), ((nat_lit 33554432), (nat_lit 1157426350598988051)), ((nat_lit
  33554432), (nat_lit 76562440030134306)), ((nat_lit 33554432), (nat_lit 9008445601689892)),
  ((nat_lit 33554432), (nat_lit 281543983571236)), ((nat_lit 33554432), (nat_lit
  18447026790505455874)), ((nat_lit 33554432), (nat_lit 1153204221402751251)), ((nat_lit
  33554432), (nat_lit 72340310833897506)), ((nat_lit 33554432), (nat_lit 4786316405453092)),
  ((nat_lit 33554432), (nat_lit 564187209216292)), ((nat_lit 33554432), (nat_lit
  295147905183934189859)), ((nat_lit 33554432), (nat_lit 313594650430456074497)), ((nat_lit
  33554432), (nat_lit 296300827861353369874)), ((nat_lit 33554432), (nat_lit
  295219963950784516129)), ((nat_lit 33554432), (nat_lit 295152409956356071715)), ((nat_lit
  33554432), (nat_lit 295148187827159834915)), ((nat_lit 33554432), (nat_lit
  590295811467110453538)), ((nat_lit 50331648), (nat_lit 73570328868)), ((nat_lit 50331648),
  (nat_lit 18446745320092213506)), ((nat_lit 50331648), (nat_lit 1152922750989508883)), ((nat_lit
  50331648), (nat_lit 72058840420655138)), ((nat_lit 50331648), (nat_lit 4504845992210724)),
  ((nat_lit 50331648), (nat_lit 282716795973924)), ((nat_lit 50331648), (nat_lit
  295147906356746592547)), ((nat_lit 67108864), (nat_lit 1246382731556))]
/-- The packed raises of the exponents of numerators. -/
def Et35 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 18518801741317734400)), ((nat_lit
  16777216), (nat_lit
  1224979172215029777)), ((nat_lit 16777216), (nat_lit 2377901849634209792)), ((nat_lit 16777216),
  (nat_lit 18451247746889289986)), ((nat_lit 16777216), (nat_lit 1157425177786585363)), ((nat_lit
  16777216), (nat_lit 2310347855205765378)), ((nat_lit 16777216), (nat_lit 76561267217731618)),
  ((nat_lit 16777216), (nat_lit 18523306513739616256)), ((nat_lit 16777216), (nat_lit
  1229483944636911633)), ((nat_lit 16777216), (nat_lit 18455752519311171842)), ((nat_lit
  16777216), (nat_lit 1161929950208467219)), ((nat_lit 16777216), (nat_lit 81066039639613474)),
  ((nat_lit 16777216), (nat_lit 18447025617693053186)), ((nat_lit 16777216), (nat_lit
  1153203048590348563)), ((nat_lit 16777216), (nat_lit 2306125726009528578)), ((nat_lit 16777216),
  (nat_lit 72339138021494818)), ((nat_lit 16777216), (nat_lit 18519084384543379456)), ((nat_lit
  16777216), (nat_lit 1225261815440674833)), ((nat_lit 16777216), (nat_lit 4785143593050404)),
  ((nat_lit 16777216), (nat_lit 18451530390114935042)), ((nat_lit 16777216), (nat_lit
  1157707821012230419)), ((nat_lit 16777216), (nat_lit 76843910443376674)), ((nat_lit 16777216),
  (nat_lit 9289916014932260)), ((nat_lit 16777216), (nat_lit 18447308260918698242)), ((nat_lit
  16777216), (nat_lit 1153485691815993619)), ((nat_lit 16777216), (nat_lit 72621781247139874)),
  ((nat_lit 16777216), (nat_lit 5067786818695460)), ((nat_lit 16777216), (nat_lit
  313594649257643671809)), ((nat_lit 16777216), (nat_lit 296300826688540967186)), ((nat_lit
  16777216), (nat_lit 297453749365960147201)), ((nat_lit 16777216), (nat_lit
  295219962777972113441)), ((nat_lit 16777216), (nat_lit 296372885455391293456)), ((nat_lit
  16777216), (nat_lit 295152408783543669027)), ((nat_lit 16777216), (nat_lit
  313599154030065553665)), ((nat_lit 16777216), (nat_lit 296305331460962849042)), ((nat_lit
  16777216), (nat_lit 295224467550393995297)), ((nat_lit 16777216), (nat_lit
  295156913555965550883)), ((nat_lit 16777216), (nat_lit 295148186654347432227)), ((nat_lit
  16777216), (nat_lit 313594931900869316865)), ((nat_lit 16777216), (nat_lit
  296301109331766612242)), ((nat_lit 16777216), (nat_lit 295220245421197758497)), ((nat_lit
  16777216), (nat_lit 295152691426769314083)), ((nat_lit 16777216), (nat_lit
  295148469297573077283)), ((nat_lit 16777216), (nat_lit 608742555540819935488)), ((nat_lit
  16777216), (nat_lit 591448732971717230865)), ((nat_lit 16777216), (nat_lit
  590367869061148377120)), ((nat_lit 16777216), (nat_lit 590300315066719932706)), ((nat_lit
  16777216), (nat_lit 590296092937523695906)), ((nat_lit 33554432), (nat_lit
  18446744147279810818)), ((nat_lit 33554432), (nat_lit 1152921578177106195)), ((nat_lit
  33554432), (nat_lit 2305844255596286210)), ((nat_lit 33554432), (nat_lit 72057667608252450)),
  ((nat_lit 33554432), (nat_lit 18518802914130137088)), ((nat_lit 33554432), (nat_lit
  1224980345027432465)), ((nat_lit 33554432), (nat_lit 4503673179808036)), ((nat_lit 33554432),
  (nat_lit 18451248919701692674)), ((nat_lit 33554432), (nat_lit 1157426350598988051)), ((nat_lit
  33554432), (nat_lit 76562440030134306)), ((nat_lit 33554432), (nat_lit 9008445601689892)),
  ((nat_lit 33554432), (nat_lit 281543983571236)), ((nat_lit 33554432), (nat_lit
  18447026790505455874)), ((nat_lit 33554432), (nat_lit 1153204221402751251)), ((nat_lit
  33554432), (nat_lit 72340310833897506)), ((nat_lit 33554432), (nat_lit 4786316405453092)),
  ((nat_lit 33554432), (nat_lit 564187209216292)), ((nat_lit 33554432), (nat_lit
  295147905183934189859)), ((nat_lit 33554432), (nat_lit 313594650430456074497)), ((nat_lit
  33554432), (nat_lit 296300827861353369874)), ((nat_lit 33554432), (nat_lit
  295219963950784516129)), ((nat_lit 33554432), (nat_lit 295152409956356071715)), ((nat_lit
  33554432), (nat_lit 295148187827159834915)), ((nat_lit 33554432), (nat_lit
  590295811467110453538)), ((nat_lit 50331648), (nat_lit 73570328868)), ((nat_lit 50331648),
  (nat_lit 18446745320092213506)), ((nat_lit 50331648), (nat_lit 1152922750989508883)), ((nat_lit
  50331648), (nat_lit 72058840420655138)), ((nat_lit 50331648), (nat_lit 4504845992210724)),
  ((nat_lit 50331648), (nat_lit 282716795973924)), ((nat_lit 50331648), (nat_lit
  295147906356746592547)), ((nat_lit 67108864), (nat_lit 1246382731556))]
/-- The rows as pairs of natural numbers. -/
def V35 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C35 : Cols := ⟨[(nat_lit 1461501637330901621398359949384455951554552264702), (nat_lit
  1427247692704663075733402637622427035002469375), (nat_lit
  1393796573611358621462650564973520724426750), (nat_lit
  1361128170878428970520517314222252621824), (nat_lit 1327931190458822434665503613387800576),
  (nat_lit 1496577676626844586943766705876922106933780838088703), (nat_lit
  5188491428435029831745470955784196), (nat_lit 1268889750375080065623287398400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246521884638), (nat_lit 1152922677419180015), (nat_lit 72058766850326270),
  (nat_lit 4504772421881856), (nat_lit 282643225645056), (nat_lit 295147906283176263679), (nat_lit
  0), (nat_lit 1172812402688)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3444866879196), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
