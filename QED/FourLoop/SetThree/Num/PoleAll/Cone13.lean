/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 37 to 38 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 37: 6 lines -/

/-- The exponents of the class 37. -/
noncomputable def A37 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65793), (nat_lit 66049),
  (nat_lit 69648), (nat_lit 69888), (nat_lit
  70144), (nat_lit 73744), (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184),
  (nat_lit 135424), (nat_lit 1048593), (nat_lit 1048833), (nat_lit 1049089), (nat_lit 1052688),
  (nat_lit 1052928), (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113),
  (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 37 with the total power of the variables off the face, packed. -/
def tE37 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65553) (nat_lit 0) .leaf)
  (nat_lit 65793) (nat_lit 0) (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf)) (nat_lit 69648)
  (nat_lit 0) (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0)
  (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf))) (nat_lit 73984) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 131089) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf
  (nat_lit 135184) (nat_lit 0) .leaf)) (nat_lit 135424) (nat_lit 0) (.node (.node .leaf (nat_lit
  1048593) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf))) (nat_lit 1049089) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052928)
  (nat_lit 0) (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf)) (nat_lit 1056784) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) (.node
  .leaf (nat_lit 1114128) (nat_lit 0) .leaf))) (nat_lit 1114129) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node .leaf (nat_lit
  1114624) (nat_lit 0) .leaf)) (nat_lit 1118208) (nat_lit 0) (.node (.node .leaf (nat_lit 1118224)
  (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf)))) (nat_lit 1122304) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664)
  (nat_lit 0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit 1183744) (nat_lit 0)
  (.node (.node .leaf (nat_lit 2097169) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node
  .leaf (nat_lit 2101264) (nat_lit 0) .leaf))) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2162944) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node .leaf (nat_lit
  16777233) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) .leaf))) (nat_lit 16777729) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit 16781568)
  (nat_lit 0) (.node .leaf (nat_lit 16781824) (nat_lit 0) .leaf)) (nat_lit 16785424) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) .leaf))
  (nat_lit 16842768) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf)
  (nat_lit 16843008) (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)) (nat_lit
  16843264) (nat_lit 0) (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit
  16846864) (nat_lit 0) .leaf))))) (nat_lit 16847104) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) (.node
  .leaf (nat_lit 16908304) (nat_lit 0) .leaf)) (nat_lit 16908544) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16912384) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node .leaf (nat_lit
  17825808) (nat_lit 0) .leaf))) (nat_lit 17825809) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node .leaf (nat_lit
  17826304) (nat_lit 0) .leaf)) (nat_lit 17829888) (nat_lit 0) (.node (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) .leaf))) (nat_lit 17833984) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329)
  (nat_lit 0) (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) .leaf))
  (nat_lit 18874369) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf)
  (nat_lit 18874624) (nat_lit 0) (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf)) (nat_lit
  18939904) (nat_lit 0) (.node (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf) (nat_lit
  33554448) (nat_lit 0) .leaf)))) (nat_lit 33554449) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node .leaf
  (nat_lit 33554944) (nat_lit 0) .leaf)) (nat_lit 33558528) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0) (.node .leaf (nat_lit
  33562624) (nat_lit 0) .leaf))) (nat_lit 33619968) (nat_lit 0) (.node (.node (.node .leaf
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
noncomputable def E37 : List (List ℕ) := (keysK tE37).map (digsK 7)
/-- The rows of the class 37, with the losses. -/
def U37 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, -2, -1, 0, 0, 0, 2], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 1, 1, 0, 0, 1,
  -1, 1], [0, 1, 1, 0, 1, 0, -1, 1], [0, 1, 1, 0, 1, 1, -2, 1], [1, 0, 0, 1, 0, 1, -1, 1], [1, 0,
  0, 1, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2,
  1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0,
  0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0,
  0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 37. -/
def S37 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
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
theorem ok37 : FacetFamily.Ok 6 (A37.map fun a => (a, 1)) U37 ![15, 15, 25, 25, 38, 38] 42 4 S37 :=
  by decide +kernel
/-- The facet family of the class 37. -/
noncomputable def F37 : FacetFamily 6 := FacetFamily.ofCheck (A37.map fun a => (a, 1)) U37 _ _ 4
  S37 ok37
/-- The packed raises of the exponents. -/
def As37 : List ℕ := [(nat_lit 80281383147949749501952), (nat_lit 75854164570259457114128),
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
def Es37 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 80281383147949749501952)), ((nat_lit 0),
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
  80280302567786229604608)), ((nat_lit 16777216), (nat_lit 295219963941639758098)), ((nat_lit
  16777216), (nat_lit 75853083990095937216784)), ((nat_lit 16777216), (nat_lit
  590368169356387561730)), ((nat_lit 16777216), (nat_lit 18518802840575545633)), ((nat_lit
  16777216), (nat_lit 4740885585945615737089)), ((nat_lit 16777216), (nat_lit
  313667008255323349265)), ((nat_lit 16777216), (nat_lit 36965847154259136800)), ((nat_lit
  16777216), (nat_lit 1224979103226073634)), ((nat_lit 16777216), (nat_lit
  75559089005257523532320)), ((nat_lit 16777216), (nat_lit 4723591762208266265090)), ((nat_lit
  16777216), (nat_lit 296373184517973877266)), ((nat_lit 16777216), (nat_lit
  19672023416909664801)), ((nat_lit 16777216), (nat_lit 2378199679560192802)), ((nat_lit
  16777216), (nat_lit 75558008124854028476960)), ((nat_lit 16777216), (nat_lit
  4722510881804771209730)), ((nat_lit 16777216), (nat_lit 295292304114478821906)), ((nat_lit
  16777216), (nat_lit 18591143013414609441)), ((nat_lit 16777216), (nat_lit 1297319276065137442)),
  ((nat_lit 33554432), (nat_lit 75557863744748325507360)), ((nat_lit 33554432), (nat_lit
  4722366501699068240130)), ((nat_lit 33554432), (nat_lit 80280230527853365698816)), ((nat_lit
  33554432), (nat_lit 295147924008775852306)), ((nat_lit 33554432), (nat_lit
  75853011950163073310992)), ((nat_lit 33554432), (nat_lit 590296129423523655938)), ((nat_lit
  33554432), (nat_lit 18446762907711639841)), ((nat_lit 33554432), (nat_lit
  4740813546012751831297)), ((nat_lit 33554432), (nat_lit 313594968322459443473)), ((nat_lit
  33554432), (nat_lit 36893807221395231008)), ((nat_lit 33554432), (nat_lit 1152939170362167842)),
  ((nat_lit 33554432), (nat_lit 75559016965324659626528)), ((nat_lit 33554432), (nat_lit
  4723519722275402359298)), ((nat_lit 33554432), (nat_lit 296301144585109971474)), ((nat_lit
  33554432), (nat_lit 19599983484045759009)), ((nat_lit 33554432), (nat_lit 2306159746696287010)),
  ((nat_lit 33554432), (nat_lit 72058766867112482)), ((nat_lit 33554432), (nat_lit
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
def Et37 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 80280230227613390540800)), ((nat_lit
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
  16777216), (nat_lit 80280302567786229604608)), ((nat_lit 16777216), (nat_lit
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
  4722366501699068240130)), ((nat_lit 33554432), (nat_lit 80280230527853365698816)), ((nat_lit
  33554432), (nat_lit 295147924008775852306)), ((nat_lit 33554432), (nat_lit
  75853011950163073310992)), ((nat_lit 33554432), (nat_lit 590296129423523655938)), ((nat_lit
  33554432), (nat_lit 18446762907711639841)), ((nat_lit 33554432), (nat_lit
  4740813546012751831297)), ((nat_lit 33554432), (nat_lit 313594968322459443473)), ((nat_lit
  33554432), (nat_lit 36893807221395231008)), ((nat_lit 33554432), (nat_lit 1152939170362167842)),
  ((nat_lit 33554432), (nat_lit 75559016965324659626528)), ((nat_lit 33554432), (nat_lit
  4723519722275402359298)), ((nat_lit 33554432), (nat_lit 296301144585109971474)), ((nat_lit
  33554432), (nat_lit 19599983484045759009)), ((nat_lit 33554432), (nat_lit 2306159746696287010)),
  ((nat_lit 33554432), (nat_lit 72058766867112482)), ((nat_lit 33554432), (nat_lit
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
def V37 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C37 : Cols := ⟨[(nat_lit 1569275433846670189599148415457052050126980309696093618174), (nat_lit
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
/-! ### The class 38: 6 lines -/

/-- The exponents of the class 38. -/
noncomputable def A38 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 73729),
  (nat_lit 73744), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184),
  (nat_lit 1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849), (nat_lit 1048864),
  (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384),
  (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1122304), (nat_lit 1179904),
  (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264),
  (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 38 with the total power of the variables off the face, packed. -/
def tE38 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf)) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  (.node .leaf (nat_lit 69634) (nat_lit 0) .leaf))) (nat_lit 69648) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf
  (nat_lit 73729) (nat_lit 0) .leaf)) (nat_lit 73744) (nat_lit 0) (.node (.node .leaf (nat_lit
  131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node .leaf (nat_lit 135169) (nat_lit
  0) .leaf)))) (nat_lit 135184) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048833)
  (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) (.node .leaf (nat_lit 1048848) (nat_lit 0)
  .leaf)) (nat_lit 1048849) (nat_lit 0) (.node (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf)
  (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf))) (nat_lit
  1052688) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit
  1052704) (nat_lit 0) (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf)) (nat_lit 1056784)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit
  0) (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf))))) (nat_lit 1118208) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224)
  (nat_lit 0) (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf)) (nat_lit 1179904) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node
  .leaf (nat_lit 2097424) (nat_lit 0) .leaf))) (nat_lit 2101249) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf)) (nat_lit 16777473) (nat_lit 0) (.node (.node .leaf (nat_lit
  16777474) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) (.node .leaf (nat_lit 16777489)
  (nat_lit 0) .leaf)))) (nat_lit 16777504) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16781313) (nat_lit 0) .leaf) (nat_lit 16781314) (nat_lit 0) (.node .leaf (nat_lit 16781328)
  (nat_lit 0) .leaf)) (nat_lit 16781329) (nat_lit 0) (.node (.node .leaf (nat_lit 16781344)
  (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node .leaf (nat_lit 16785424) (nat_lit 0)
  .leaf))) (nat_lit 16842753) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842754) (nat_lit
  0) .leaf) (nat_lit 16842768) (nat_lit 0) (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf))
  (nat_lit 16842784) (nat_lit 0) (.node (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf)
  (nat_lit 16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf)))))) (nat_lit
  16846848) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16846849)
  (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) (.node .leaf (nat_lit 16850944) (nat_lit 0)
  .leaf)) (nat_lit 16908289) (nat_lit 0) (.node (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf)
  (nat_lit 16908544) (nat_lit 0) (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf))) (nat_lit
  17825793) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17825794) (nat_lit 0) .leaf) (nat_lit
  17825808) (nat_lit 0) (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf)) (nat_lit 17825824)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049)
  (nat_lit 0) (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf)))) (nat_lit 17829888) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf) (nat_lit 17829904)
  (nat_lit 0) (.node .leaf (nat_lit 17833984) (nat_lit 0) .leaf)) (nat_lit 17891328) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node
  .leaf (nat_lit 17891584) (nat_lit 0) .leaf))) (nat_lit 17895424) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) (.node .leaf
  (nat_lit 18874384) (nat_lit 0) .leaf)) (nat_lit 18874624) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) (.node .leaf (nat_lit
  33554433) (nat_lit 0) .leaf))))) (nat_lit 33554434) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 33554448) (nat_lit 0) .leaf) (nat_lit 33554449) (nat_lit 0) (.node .leaf
  (nat_lit 33554464) (nat_lit 0) .leaf)) (nat_lit 33554688) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33554704) (nat_lit 0) (.node .leaf (nat_lit
  33558528) (nat_lit 0) .leaf))) (nat_lit 33558529) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit 33562624) (nat_lit 0) (.node .leaf (nat_lit
  33619968) (nat_lit 0) .leaf)) (nat_lit 33619969) (nat_lit 0) (.node (.node .leaf (nat_lit
  33619984) (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node .leaf (nat_lit 33624064)
  (nat_lit 0) .leaf)))) (nat_lit 33685504) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  34603008) (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) (.node .leaf (nat_lit 34603024)
  (nat_lit 0) .leaf)) (nat_lit 34603264) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104)
  (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0)
  .leaf))) (nat_lit 50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit
  0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf))
  (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf)
  (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E38 : List (List ℕ) := (keysK tE38).map (digsK 7)
/-- The rows of the class 38, with the losses. -/
def U38 : List (List ℤ) := [[0, 0, -2, -1, 0, 0, 2], [0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 0, 0,
  -1, 1], [1, 1, 0, 0, 0,
  1, -1, 1], [1, 1, 0, 0, 1, 0, -1, 1], [1, 1, 0, 0, 1, 1, -2, 1], [-1, -1, -1, -1, -1, -1, 4],
  [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1,
  0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]
/-- The completeness of the rows of the class 38. -/
def S38 : List (List ℤ × List (List ℤ)) := [([0, 0, -2, -1, 0, 0, 2], [[0, 0, 0, 2, 0, 0, 1], [0,
  0, 0, 2, 0, 2, 1], [0, 0, 0, 2, 2, 0, 1],
  [0, 0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 3, 0, 1], [0, 2, 0, 2, 0, 0, 1], [0,
  3, 1, 0, 0, 0, 1], [2, 0, 0, 2, 0, 0, 1], [3, 0, 1, 0, 0, 0, 1]]), ([1, 1, 0, 0, 1, 1, -2, 1],
  [[0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 2, 0, 1], [0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 0, 2, 0, 1], [0,
  2, 0, 0, 0, 0, 1], [0, 2, 1, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 1], [2, 0, 1, 0, 0, 0, 1]]), ([0,
  0, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 2, 1], [0, 0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 2, 0, 1], [0,
  0, 0, 1, 3, 0, 1], [0, 2, 0, 1, 0, 0, 1], [0, 3, 0, 1, 0, 0, 1], [2, 0, 0, 1, 0, 0, 1], [3, 0,
  0, 1, 0, 0, 1]]), ([1, 1, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 2, 1, 1], [0,
  0, 0, 2, 1, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 2, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1,
  0, 1, 2, 0, 1], [0, 1, 0, 2, 1, 0, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [1, 0, 0,
  1, 1, 0, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 0, 2, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0,
  2, 0, 1]]), ([1, 1, 0, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 1, 0, 1, 2, 1], [0, 1, 0,
  1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 2, 0, 1, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0,
  0, 2, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 2, 0, 1, 1], [1, 0, 1, 0, 0,
  1, 1], [1, 0, 1, 0, 0, 2, 1]]), ([0, 0, 0, 0, 1, 1, -1, 1], [[0, 2, 0, 1, 0, 1, 1], [0, 2, 0, 1,
  1, 0, 1], [0, 2, 1, 0, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 0, 1, 1,
  0, 1], [2, 0, 1, 0, 0, 1, 1], [2, 0, 1, 0, 1, 0, 1]])]
theorem ok38 : FacetFamily.Ok 6 (A38.map fun a => (a, 1)) U38 ![24, 24, 19, 29, 33, 33] 43 4 S38 :=
  by decide +kernel
/-- The facet family of the class 38. -/
noncomputable def F38 : FacetFamily 6 := FacetFamily.ofCheck (A38.map fun a => (a, 1)) U38 _ _ 4
  S38 ok38
/-- The packed raises of the exponents. -/
def As38 : List ℕ := [(nat_lit 17665200553984), (nat_lit 35257387716608), (nat_lit 1172526137344),
  (nat_lit
  18764713299968), (nat_lit 2272038883328), (nat_lit 299071457787905), (nat_lit 316663644950529),
  (nat_lit 282578783371265), (nat_lit 300170970533889), (nat_lit 283678296117249), (nat_lit
  580546434498816), (nat_lit 564053760082176), (nat_lit 17669496635408), (nat_lit 1176822218768),
  (nat_lit 299075753869329), (nat_lit 282583079452689), (nat_lit 17661173960704), (nat_lit
  35253361123328), (nat_lit 1168499544064), (nat_lit 18760686706688), (nat_lit 2268012290048),
  (nat_lit 299067431194625), (nat_lit 316659618357249), (nat_lit 282574756777985), (nat_lit
  300166943940609), (nat_lit 283674269523969), (nat_lit 580542407905536), (nat_lit
  564049733488896), (nat_lit 73282879504), (nat_lit 17665470042128), (nat_lit 1172795625488),
  (nat_lit 281479540113425), (nat_lit 299071727276049), (nat_lit 282579052859409), (nat_lit
  562954516824336), (nat_lit 77578960928), (nat_lit 281483836194849), (nat_lit 17661443448848),
  (nat_lit 1168769032208), (nat_lit 299067700682769), (nat_lit 282575026266129), (nat_lit
  73552367648), (nat_lit 281479809601569)]
/-- The packed raises of all exponents. -/
def Es38 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 17665200553984)), ((nat_lit 0), (nat_lit
  35257387716608)), ((nat_lit 0),
  (nat_lit 1172526137344)), ((nat_lit 0), (nat_lit 18764713299968)), ((nat_lit 0), (nat_lit
  2272038883328)), ((nat_lit 0), (nat_lit 299071457787905)), ((nat_lit 0), (nat_lit
  316663644950529)), ((nat_lit 0), (nat_lit 282578783371265)), ((nat_lit 0), (nat_lit
  300170970533889)), ((nat_lit 0), (nat_lit 283678296117249)), ((nat_lit 0), (nat_lit
  580546434498816)), ((nat_lit 0), (nat_lit 564053760082176)), ((nat_lit 0), (nat_lit
  17669496635408)), ((nat_lit 0), (nat_lit 1176822218768)), ((nat_lit 0), (nat_lit
  299075753869329)), ((nat_lit 0), (nat_lit 282583079452689)), ((nat_lit 0), (nat_lit
  17661173960704)), ((nat_lit 0), (nat_lit 35253361123328)), ((nat_lit 0), (nat_lit
  1168499544064)), ((nat_lit 0), (nat_lit 18760686706688)), ((nat_lit 0), (nat_lit
  2268012290048)), ((nat_lit 0), (nat_lit 299067431194625)), ((nat_lit 0), (nat_lit
  316659618357249)), ((nat_lit 0), (nat_lit 282574756777985)), ((nat_lit 0), (nat_lit
  300166943940609)), ((nat_lit 0), (nat_lit 283674269523969)), ((nat_lit 0), (nat_lit
  580542407905536)), ((nat_lit 0), (nat_lit 564049733488896)), ((nat_lit 0), (nat_lit
  73282879504)), ((nat_lit 0), (nat_lit 17665470042128)), ((nat_lit 0), (nat_lit 1172795625488)),
  ((nat_lit 0), (nat_lit 281479540113425)), ((nat_lit 0), (nat_lit 299071727276049)), ((nat_lit
  0), (nat_lit 282579052859409)), ((nat_lit 0), (nat_lit 562954516824336)), ((nat_lit 0), (nat_lit
  77578960928)), ((nat_lit 0), (nat_lit 281483836194849)), ((nat_lit 0), (nat_lit
  17661443448848)), ((nat_lit 0), (nat_lit 1168769032208)), ((nat_lit 0), (nat_lit
  299067700682769)), ((nat_lit 0), (nat_lit 282575026266129)), ((nat_lit 0), (nat_lit
  73552367648)), ((nat_lit 0), (nat_lit 281479809601569)), ((nat_lit 16777216), (nat_lit
  17660905591040)), ((nat_lit 16777216), (nat_lit 35253092753664)), ((nat_lit 16777216), (nat_lit
  1168231174400)), ((nat_lit 16777216), (nat_lit 18760418337024)), ((nat_lit 16777216), (nat_lit
  2267743920384)), ((nat_lit 16777216), (nat_lit 299067162824961)), ((nat_lit 16777216), (nat_lit
  316659349987585)), ((nat_lit 16777216), (nat_lit 282574488408321)), ((nat_lit 16777216),
  (nat_lit 300166675570945)), ((nat_lit 16777216), (nat_lit 283674001154305)), ((nat_lit
  16777216), (nat_lit 580542139535872)), ((nat_lit 16777216), (nat_lit 564049465119232)),
  ((nat_lit 16777216), (nat_lit 17596482195474)), ((nat_lit 16777216), (nat_lit 35188669358098)),
  ((nat_lit 16777216), (nat_lit 1103807778834)), ((nat_lit 16777216), (nat_lit 18695994941458)),
  ((nat_lit 16777216), (nat_lit 2203320524818)), ((nat_lit 16777216), (nat_lit 73014509840)),
  ((nat_lit 16777216), (nat_lit 17665201672464)), ((nat_lit 16777216), (nat_lit 1172527255824)),
  ((nat_lit 16777216), (nat_lit 281479271743761)), ((nat_lit 16777216), (nat_lit
  299071458906385)), ((nat_lit 16777216), (nat_lit 282578784489745)), ((nat_lit 16777216),
  (nat_lit 562954248454672)), ((nat_lit 16777216), (nat_lit 17600778276898)), ((nat_lit 16777216),
  (nat_lit 1108103860258)), ((nat_lit 16777216), (nat_lit 77310591264)), ((nat_lit 16777216),
  (nat_lit 281483567825185)), ((nat_lit 16777216), (nat_lit 17592455602194)), ((nat_lit 16777216),
  (nat_lit 35184642764818)), ((nat_lit 16777216), (nat_lit 1099781185554)), ((nat_lit 16777216),
  (nat_lit 18691968348178)), ((nat_lit 16777216), (nat_lit 2199293931538)), ((nat_lit 16777216),
  (nat_lit 68987916560)), ((nat_lit 16777216), (nat_lit 17661175079184)), ((nat_lit 16777216),
  (nat_lit 1168500662544)), ((nat_lit 16777216), (nat_lit 281475245150481)), ((nat_lit 16777216),
  (nat_lit 299067432313105)), ((nat_lit 16777216), (nat_lit 282574757896465)), ((nat_lit
  16777216), (nat_lit 562950221861392)), ((nat_lit 16777216), (nat_lit 4564520994)), ((nat_lit
  16777216), (nat_lit 17596751683618)), ((nat_lit 16777216), (nat_lit 1104077266978)), ((nat_lit
  16777216), (nat_lit 73283997984)), ((nat_lit 16777216), (nat_lit 281479541231905)), ((nat_lit
  16777216), (nat_lit 8860602418)), ((nat_lit 16777216), (nat_lit 17592725090338)), ((nat_lit
  16777216), (nat_lit 1100050673698)), ((nat_lit 16777216), (nat_lit 69257404704)), ((nat_lit
  16777216), (nat_lit 281475514638625)), ((nat_lit 16777216), (nat_lit 4834009138)), ((nat_lit
  33554432), (nat_lit 17592187232530)), ((nat_lit 33554432), (nat_lit 35184374395154)), ((nat_lit
  33554432), (nat_lit 1099512815890)), ((nat_lit 33554432), (nat_lit 18691699978514)), ((nat_lit
  33554432), (nat_lit 2199025561874)), ((nat_lit 33554432), (nat_lit 68719546896)), ((nat_lit
  33554432), (nat_lit 17660906709520)), ((nat_lit 33554432), (nat_lit 1168232292880)), ((nat_lit
  33554432), (nat_lit 281474976780817)), ((nat_lit 33554432), (nat_lit 299067163943441)),
  ((nat_lit 33554432), (nat_lit 282574489526801)), ((nat_lit 33554432), (nat_lit
  562949953491728)), ((nat_lit 33554432), (nat_lit 4296151330)), ((nat_lit 33554432), (nat_lit
  17596483313954)), ((nat_lit 33554432), (nat_lit 1103808897314)), ((nat_lit 33554432), (nat_lit
  73015628320)), ((nat_lit 33554432), (nat_lit 281479272862241)), ((nat_lit 33554432), (nat_lit
  8592232754)), ((nat_lit 33554432), (nat_lit 269558050)), ((nat_lit 33554432), (nat_lit
  17592456720674)), ((nat_lit 33554432), (nat_lit 1099782304034)), ((nat_lit 33554432), (nat_lit
  68989035040)), ((nat_lit 33554432), (nat_lit 281475246268961)), ((nat_lit 33554432), (nat_lit
  4565639474)), ((nat_lit 33554432), (nat_lit 539046194)), ((nat_lit 50331648), (nat_lit
  1188386)), ((nat_lit 50331648), (nat_lit 17592188351010)), ((nat_lit 50331648), (nat_lit
  1099513934370)), ((nat_lit 50331648), (nat_lit 68720665376)), ((nat_lit 50331648), (nat_lit
  281474977899297)), ((nat_lit 50331648), (nat_lit 4297269810)), ((nat_lit 50331648), (nat_lit
  270676530)), ((nat_lit 67108864), (nat_lit 2306866))]
/-- The packed raises of the exponents of numerators. -/
def Et38 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 17660905591040)), ((nat_lit 16777216),
  (nat_lit 35253092753664)),
  ((nat_lit 16777216), (nat_lit 1168231174400)), ((nat_lit 16777216), (nat_lit 18760418337024)),
  ((nat_lit 16777216), (nat_lit 2267743920384)), ((nat_lit 16777216), (nat_lit 299067162824961)),
  ((nat_lit 16777216), (nat_lit 316659349987585)), ((nat_lit 16777216), (nat_lit
  282574488408321)), ((nat_lit 16777216), (nat_lit 300166675570945)), ((nat_lit 16777216),
  (nat_lit 283674001154305)), ((nat_lit 16777216), (nat_lit 580542139535872)), ((nat_lit
  16777216), (nat_lit 564049465119232)), ((nat_lit 16777216), (nat_lit 17596482195474)), ((nat_lit
  16777216), (nat_lit 35188669358098)), ((nat_lit 16777216), (nat_lit 1103807778834)), ((nat_lit
  16777216), (nat_lit 18695994941458)), ((nat_lit 16777216), (nat_lit 2203320524818)), ((nat_lit
  16777216), (nat_lit 73014509840)), ((nat_lit 16777216), (nat_lit 17665201672464)), ((nat_lit
  16777216), (nat_lit 1172527255824)), ((nat_lit 16777216), (nat_lit 281479271743761)), ((nat_lit
  16777216), (nat_lit 299071458906385)), ((nat_lit 16777216), (nat_lit 282578784489745)),
  ((nat_lit 16777216), (nat_lit 562954248454672)), ((nat_lit 16777216), (nat_lit 17600778276898)),
  ((nat_lit 16777216), (nat_lit 1108103860258)), ((nat_lit 16777216), (nat_lit 77310591264)),
  ((nat_lit 16777216), (nat_lit 281483567825185)), ((nat_lit 16777216), (nat_lit 17592455602194)),
  ((nat_lit 16777216), (nat_lit 35184642764818)), ((nat_lit 16777216), (nat_lit 1099781185554)),
  ((nat_lit 16777216), (nat_lit 18691968348178)), ((nat_lit 16777216), (nat_lit 2199293931538)),
  ((nat_lit 16777216), (nat_lit 68987916560)), ((nat_lit 16777216), (nat_lit 17661175079184)),
  ((nat_lit 16777216), (nat_lit 1168500662544)), ((nat_lit 16777216), (nat_lit 281475245150481)),
  ((nat_lit 16777216), (nat_lit 299067432313105)), ((nat_lit 16777216), (nat_lit
  282574757896465)), ((nat_lit 16777216), (nat_lit 562950221861392)), ((nat_lit 16777216),
  (nat_lit 4564520994)), ((nat_lit 16777216), (nat_lit 17596751683618)), ((nat_lit 16777216),
  (nat_lit 1104077266978)), ((nat_lit 16777216), (nat_lit 73283997984)), ((nat_lit 16777216),
  (nat_lit 281479541231905)), ((nat_lit 16777216), (nat_lit 8860602418)), ((nat_lit 16777216),
  (nat_lit 17592725090338)), ((nat_lit 16777216), (nat_lit 1100050673698)), ((nat_lit 16777216),
  (nat_lit 69257404704)), ((nat_lit 16777216), (nat_lit 281475514638625)), ((nat_lit 16777216),
  (nat_lit 4834009138)), ((nat_lit 33554432), (nat_lit 17592187232530)), ((nat_lit 33554432),
  (nat_lit 35184374395154)), ((nat_lit 33554432), (nat_lit 1099512815890)), ((nat_lit 33554432),
  (nat_lit 18691699978514)), ((nat_lit 33554432), (nat_lit 2199025561874)), ((nat_lit 33554432),
  (nat_lit 68719546896)), ((nat_lit 33554432), (nat_lit 17660906709520)), ((nat_lit 33554432),
  (nat_lit 1168232292880)), ((nat_lit 33554432), (nat_lit 281474976780817)), ((nat_lit 33554432),
  (nat_lit 299067163943441)), ((nat_lit 33554432), (nat_lit 282574489526801)), ((nat_lit
  33554432), (nat_lit 562949953491728)), ((nat_lit 33554432), (nat_lit 4296151330)), ((nat_lit
  33554432), (nat_lit 17596483313954)), ((nat_lit 33554432), (nat_lit 1103808897314)), ((nat_lit
  33554432), (nat_lit 73015628320)), ((nat_lit 33554432), (nat_lit 281479272862241)), ((nat_lit
  33554432), (nat_lit 8592232754)), ((nat_lit 33554432), (nat_lit 269558050)), ((nat_lit
  33554432), (nat_lit 17592456720674)), ((nat_lit 33554432), (nat_lit 1099782304034)), ((nat_lit
  33554432), (nat_lit 68989035040)), ((nat_lit 33554432), (nat_lit 281475246268961)), ((nat_lit
  33554432), (nat_lit 4565639474)), ((nat_lit 33554432), (nat_lit 539046194)), ((nat_lit
  50331648), (nat_lit 1188386)), ((nat_lit 50331648), (nat_lit 17592188351010)), ((nat_lit
  50331648), (nat_lit 1099513934370)), ((nat_lit 50331648), (nat_lit 68720665376)), ((nat_lit
  50331648), (nat_lit 281474977899297)), ((nat_lit 50331648), (nat_lit 4297269810)), ((nat_lit
  50331648), (nat_lit 270676530)), ((nat_lit 67108864), (nat_lit 2306866))]
/-- The rows as pairs of natural numbers. -/
def V38 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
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
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C38 : Cols := ⟨[(nat_lit 1298074214633705755338119967670272), (nat_lit
  1267650600227077606992588570624),
  (nat_lit 1237940038132458770293325822), (nat_lit 1329227995784915871750885555674546175),
  (nat_lit 1208924667820123986330624), (nat_lit 1179439825113785041920), (nat_lit
  4609433118027283458), (nat_lit 1127000493261824)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 17592187162624),
  (nat_lit 1099512745984), (nat_lit 68719476990), (nat_lit 281474976710911), (nat_lit 4296081424),
  (nat_lit 269488144), (nat_lit 0), (nat_lit 1118480)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2167054), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
