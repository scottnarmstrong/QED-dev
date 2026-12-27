/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 40 to 41 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 40: 6 lines -/

/-- The exponents of the class 40. -/
noncomputable def A40 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 69633), (nat_lit 69648), (nat_lit
  69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984),
  (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424),
  (nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864), (nat_lit 1052673), (nat_lit 1052688),
  (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1056769), (nat_lit 1056784),
  (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114144), (nat_lit 1114369),
  (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464),
  (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1183744), (nat_lit 2097409),
  (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689),
  (nat_lit 2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 40 with the total power of the variables off the face, packed. -/
def tE40 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf)) (nat_lit 69633)
  (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0)
  (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf))) (nat_lit 69904) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0) (.node .leaf
  (nat_lit 73984) (nat_lit 0) .leaf)) (nat_lit 131329) (nat_lit 0) (.node (.node .leaf (nat_lit
  131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) (.node .leaf (nat_lit 135184) (nat_lit
  0) .leaf)))) (nat_lit 135424) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048833)
  (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) (.node .leaf (nat_lit 1048864) (nat_lit 0)
  .leaf)) (nat_lit 1052673) (nat_lit 0) (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf)
  (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf))) (nat_lit
  1052944) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit
  1056784) (nat_lit 0) (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf)) (nat_lit 1114113)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit
  0) .leaf)))) (nat_lit 1114369) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  1114384) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) (.node .leaf (nat_lit 1118209)
  (nat_lit 0) .leaf)) (nat_lit 1118224) (nat_lit 0) (.node (.node .leaf (nat_lit 1118464) (nat_lit
  0) .leaf) (nat_lit 1122304) (nat_lit 0) (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf)))
  (nat_lit 1179664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf)
  (nat_lit 2097409) (nat_lit 0) (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf)) (nat_lit
  2101249) (nat_lit 0) (.node (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504)
  (nat_lit 0) (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf)))) (nat_lit 2162704) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777473)
  (nat_lit 0) (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf)) (nat_lit 16777504) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node
  .leaf (nat_lit 16781344) (nat_lit 0) .leaf))) (nat_lit 16781568) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node .leaf
  (nat_lit 16785424) (nat_lit 0) .leaf)) (nat_lit 16785664) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842768) (nat_lit 0) .leaf))))) (nat_lit
  16842784) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16843008)
  (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0)
  .leaf)) (nat_lit 16846848) (nat_lit 0) (.node (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf)
  (nat_lit 16846864) (nat_lit 0) (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf))) (nat_lit
  16850944) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit
  16908304) (nat_lit 0) (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf)) (nat_lit 16912384)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825808)
  (nat_lit 0) (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf)))) (nat_lit 17826048) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17829888)
  (nat_lit 0) (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf)) (nat_lit 17829904) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) (.node
  .leaf (nat_lit 17891328) (nat_lit 0) .leaf))) (nat_lit 17891329) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf
  (nat_lit 17895424) (nat_lit 0) .leaf)) (nat_lit 17956864) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384) (nat_lit 0) .leaf)))) (nat_lit
  18874624) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 18878464) (nat_lit 0)
  .leaf) (nat_lit 18939904) (nat_lit 0) (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf))
  (nat_lit 33554448) (nat_lit 0) (.node (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf)
  (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit 33558528) (nat_lit 0) .leaf))) (nat_lit
  33558529) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit
  33562624) (nat_lit 0) (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf)) (nat_lit 33619969)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33620224)
  (nat_lit 0) .leaf))) (nat_lit 33624064) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  33685504) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf (nat_lit 34603009)
  (nat_lit 0) .leaf)) (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104)
  (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0)
  .leaf))) (nat_lit 50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit
  0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf))
  (nat_lit 50397184) (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf)
  (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E40 : List (List ℕ) := (keysK tE40).map (digsK 7)
/-- The rows of the class 40, with the losses. -/
def U40 : List (List ℤ) := [[-2, -1, -2, -1, 0, 0, 4], [-2, -1, 0, 0, 0, 0, 2], [0, 0, -1, 0, 0,
  0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 0, 1, -1, 1], [0, 0, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1,
  0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 0, 1, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2,
  1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1,
  -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0,
  1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 40. -/
def S40 : List (List ℤ × List (List ℤ)) := [([-2, -1, -2, -1, 0, 0, 4], [[0, 0, 2, 0, 0, 0, 1],
  [0, 0, 2, 0, 0, 2, 1], [0, 0, 2, 0, 2, 0,
  1], [2, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 0, 1,
  -2, 1], [[0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 2, 2, 0,
  1], [0, 2, 0, 0, 0, 0, 1], [0, 2, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 2, 0,
  2, 1], [0, 2, 0, 0, 0, 2, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 2,
  0, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 2, 0, 2, 0, 0, 1], [1, 0, 0, 2, 0, 1, 1], [1, 0, 0, 2, 1,
  0, 1]]), ([1, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 1,
  1, 0, 1], [0, 0, 1, 1, 2, 0, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 2, 1,
  0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 2, 0, 1]]), ([1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1,
  1, 2, 1], [0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0,
  2, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1]]), ([0, 0, 1, 1, 1,
  1, -2, 1], [[0, 1, 0, 0, 1, 1, 1], [0, 2, 0, 2, 2, 2, 3], [0, 2, 1, 0, 0, 1, 1], [0, 2, 1, 0, 1,
  0, 1], [1, 0, 0, 0, 1, 1, 1], [2, 0, 0, 2, 2, 2, 3], [4, 0, 0, 4, 0, 2, 3], [4, 0, 0, 4, 2, 0,
  3]]), ([0, 0, 1, 1, 0, 1, -1, 1], [[0, 1, 0, 0, 2, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2,
  0, 1], [0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 1, 0, 1], [1, 0, 0, 0, 2, 1, 1], [1, 0, 1, 0, 1, 0,
  1], [1, 0, 1, 0, 2, 0, 1], [1, 1, 0, 1, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [3, 0, 0, 2, 2, 0, 2],
  [3, 0, 0, 2, 3, 0, 2]]), ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 1, 0, 0, 1, 2, 1], [0, 1, 1, 0, 0, 1,
  1], [0, 1, 1, 0, 0, 2, 1], [0, 2, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 1, 1],
  [1, 0, 1, 0, 0, 2, 1], [1, 1, 0, 1, 0, 1, 1], [3, 0, 0, 2, 0, 2, 2], [3, 0, 0, 2, 0, 3, 2]]),
  ([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 1],
  [0, 0, 2, 1, 1, 1, 2], [0, 1, 1, 1, 0, 0, 1], [0, 1, 2, 0, 1, 1, 2], [0, 1, 2, 1, 0, 1, 2], [0,
  1, 2, 1, 1, 0, 2], [0, 1, 3, 1, 1, 1, 3], [1, 0, 2, 0, 1, 1, 2], [1, 0, 2, 1, 0, 1, 2], [1, 0,
  2, 1, 1, 0, 2], [1, 0, 3, 1, 1, 1, 3], [2, 0, 3, 2, 0, 1, 3], [2, 0, 3, 2, 1, 0, 3]]), ([1, 1,
  0, 1, 0, 0, -1, 1], [[0, 1, 1, 1, 1, 1, 2], [1, 0, 1, 1, 1, 1, 2]]), ([0, 0, 0, 0, 1, 1, -1, 1],
  []), ([1, 1, 1, 1, 1, 1, -3, 1], []), ([-2, -1, 0, 0, 0, 0, 2], [])]
theorem ok40 : FacetFamily.Ok 6 (A40.map fun a => (a, 1)) U40 ![15, 27, 21, 36, 40, 40] 48 4 S40 :=
  by decide +kernel
/-- The facet family of the class 40. -/
noncomputable def F40 : FacetFamily 6 := FacetFamily.ofCheck (A40.map fun a => (a, 1)) U40 _ _ 4
  S40 ok40
/-- The packed raises of the exponents. -/
def As40 : List ℕ := [(nat_lit 1213666633124288752779264), (nat_lit 80298677235573901492241),
  (nat_lit
  155856545765327809544192), (nat_lit 1209239414545426202755329), (nat_lit
  75871458656711351468306), (nat_lit 151429327186465259520257), (nat_lit 5035961413666422718497),
  (nat_lit 80593829943420330770448), (nat_lit 1209534567253272632033536), (nat_lit
  76166611364557780746513), (nat_lit 5331114121512851996704), (nat_lit 1213685084654605315346432),
  (nat_lit 80317128765890464059409), (nat_lit 1209257866075742765322497), (nat_lit
  75889910187027914035474), (nat_lit 5054412943982985285665), (nat_lit 1213649339037772433915904),
  (nat_lit 80281383149057582628881), (nat_lit 155839251678811490680832), (nat_lit
  1209222120458909883891969), (nat_lit 75854164570195032604946), (nat_lit
  151412033099948940656897), (nat_lit 5018667327150103855137), (nat_lit 80576535856904011907088),
  (nat_lit 1209517273166756313170176), (nat_lit 76149317278041461883153), (nat_lit
  5313820034996533133344), (nat_lit 1208945419281380017180930), (nat_lit 75577463392665165893907),
  (nat_lit 151135331922419073945858), (nat_lit 1213667790568088996483072), (nat_lit
  80299834679374145196049), (nat_lit 314747570757687120163), (nat_lit 1209240571989226446459137),
  (nat_lit 75872616100511595172114), (nat_lit 5037118857466666422305), (nat_lit
  609900278604116398370), (nat_lit 1208963870811696579748098), (nat_lit 75595914922981728461075),
  (nat_lit 333199101074249687331), (nat_lit 1213650496481572677619712), (nat_lit
  80282540592857826332689), (nat_lit 1209223277902710127595777), (nat_lit
  75855322013995276308754), (nat_lit 5019824770950347558945), (nat_lit 1208946576725180260884738),
  (nat_lit 75578620836465409597715), (nat_lit 315905014557930823971)]
/-- The packed raises of all exponents. -/
def Es40 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1213666633124288752779264)), ((nat_lit 0),
  (nat_lit
  80298677235573901492241)), ((nat_lit 0), (nat_lit 155856545765327809544192)), ((nat_lit 0),
  (nat_lit 1209239414545426202755329)), ((nat_lit 0), (nat_lit 75871458656711351468306)),
  ((nat_lit 0), (nat_lit 151429327186465259520257)), ((nat_lit 0), (nat_lit
  5035961413666422718497)), ((nat_lit 0), (nat_lit 80593829943420330770448)), ((nat_lit 0),
  (nat_lit 1209534567253272632033536)), ((nat_lit 0), (nat_lit 76166611364557780746513)),
  ((nat_lit 0), (nat_lit 5331114121512851996704)), ((nat_lit 0), (nat_lit
  1213685084654605315346432)), ((nat_lit 0), (nat_lit 80317128765890464059409)), ((nat_lit 0),
  (nat_lit 1209257866075742765322497)), ((nat_lit 0), (nat_lit 75889910187027914035474)),
  ((nat_lit 0), (nat_lit 5054412943982985285665)), ((nat_lit 0), (nat_lit
  1213649339037772433915904)), ((nat_lit 0), (nat_lit 80281383149057582628881)), ((nat_lit 0),
  (nat_lit 155839251678811490680832)), ((nat_lit 0), (nat_lit 1209222120458909883891969)),
  ((nat_lit 0), (nat_lit 75854164570195032604946)), ((nat_lit 0), (nat_lit
  151412033099948940656897)), ((nat_lit 0), (nat_lit 5018667327150103855137)), ((nat_lit 0),
  (nat_lit 80576535856904011907088)), ((nat_lit 0), (nat_lit 1209517273166756313170176)),
  ((nat_lit 0), (nat_lit 76149317278041461883153)), ((nat_lit 0), (nat_lit
  5313820034996533133344)), ((nat_lit 0), (nat_lit 1208945419281380017180930)), ((nat_lit 0),
  (nat_lit 75577463392665165893907)), ((nat_lit 0), (nat_lit 151135331922419073945858)), ((nat_lit
  0), (nat_lit 1213667790568088996483072)), ((nat_lit 0), (nat_lit 80299834679374145196049)),
  ((nat_lit 0), (nat_lit 314747570757687120163)), ((nat_lit 0), (nat_lit
  1209240571989226446459137)), ((nat_lit 0), (nat_lit 75872616100511595172114)), ((nat_lit 0),
  (nat_lit 5037118857466666422305)), ((nat_lit 0), (nat_lit 609900278604116398370)), ((nat_lit 0),
  (nat_lit 1208963870811696579748098)), ((nat_lit 0), (nat_lit 75595914922981728461075)),
  ((nat_lit 0), (nat_lit 333199101074249687331)), ((nat_lit 0), (nat_lit
  1213650496481572677619712)), ((nat_lit 0), (nat_lit 80282540592857826332689)), ((nat_lit 0),
  (nat_lit 1209223277902710127595777)), ((nat_lit 0), (nat_lit 75855322013995276308754)),
  ((nat_lit 0), (nat_lit 5019824770950347558945)), ((nat_lit 0), (nat_lit
  1208946576725180260884738)), ((nat_lit 0), (nat_lit 75578620836465409597715)), ((nat_lit 0),
  (nat_lit 315905014557930823971)), ((nat_lit 16777216), (nat_lit 1213648186397811792740352)),
  ((nat_lit 16777216), (nat_lit 80280230509096941453329)), ((nat_lit 16777216), (nat_lit
  155838099038850849505280)), ((nat_lit 16777216), (nat_lit 1209220967818949242716417)), ((nat_lit
  16777216), (nat_lit 75853011930234391429394)), ((nat_lit 16777216), (nat_lit
  151410880459988299481345)), ((nat_lit 16777216), (nat_lit 5017514687189462679585)), ((nat_lit
  16777216), (nat_lit 80575383216943370731536)), ((nat_lit 16777216), (nat_lit
  1209516120526795671994624)), ((nat_lit 16777216), (nat_lit 76148164638080820707601)), ((nat_lit
  16777216), (nat_lit 5312667395035891957792)), ((nat_lit 16777216), (nat_lit
  1208944266641419376005378)), ((nat_lit 16777216), (nat_lit 75576310752704524718355)), ((nat_lit
  16777216), (nat_lit 151134179282458432770306)), ((nat_lit 16777216), (nat_lit
  4740813509659595968546)), ((nat_lit 16777216), (nat_lit 1213666637928128355307520)), ((nat_lit
  16777216), (nat_lit 80298682039413504020497)), ((nat_lit 16777216), (nat_lit
  313594930797045944611)), ((nat_lit 16777216), (nat_lit 1209239419349265805283585)), ((nat_lit
  16777216), (nat_lit 75871463460550953996562)), ((nat_lit 16777216), (nat_lit
  5035966217506025246753)), ((nat_lit 16777216), (nat_lit 608747638643475222818)), ((nat_lit
  16777216), (nat_lit 1208962718171735938572546)), ((nat_lit 16777216), (nat_lit
  75594762283021087285523)), ((nat_lit 16777216), (nat_lit 4759265039976158535714)), ((nat_lit
  16777216), (nat_lit 332046461113608511779)), ((nat_lit 16777216), (nat_lit
  1208926972554903057142018)), ((nat_lit 16777216), (nat_lit 75559016666188205854995)), ((nat_lit
  16777216), (nat_lit 151116885195942113906946)), ((nat_lit 16777216), (nat_lit
  4723519423143277105186)), ((nat_lit 16777216), (nat_lit 80281387952897185157137)), ((nat_lit
  16777216), (nat_lit 296300844280727081251)), ((nat_lit 16777216), (nat_lit
  1209222125262749486420225)), ((nat_lit 16777216), (nat_lit 75854169374034635133202)), ((nat_lit
  16777216), (nat_lit 5018672130989706383393)), ((nat_lit 16777216), (nat_lit
  591453552127156359458)), ((nat_lit 16777216), (nat_lit 19599666750860370212)), ((nat_lit
  16777216), (nat_lit 1208945424085219619709186)), ((nat_lit 16777216), (nat_lit
  75577468196504768422163)), ((nat_lit 16777216), (nat_lit 4741970953459839672354)), ((nat_lit
  16777216), (nat_lit 314752374597289648419)), ((nat_lit 16777216), (nat_lit
  38051197067422937380)), ((nat_lit 16777216), (nat_lit 1208928129998703300845826)), ((nat_lit
  16777216), (nat_lit 75560174109988449558803)), ((nat_lit 16777216), (nat_lit
  4724676866943520808994)), ((nat_lit 16777216), (nat_lit 297458288080970785059)), ((nat_lit
  16777216), (nat_lit 20757110551104074020)), ((nat_lit 33554432), (nat_lit
  1208925819914942415966466)), ((nat_lit 33554432), (nat_lit 75557864026227564679443)), ((nat_lit
  33554432), (nat_lit 151115732555981472731394)), ((nat_lit 33554432), (nat_lit
  4722366783182635929634)), ((nat_lit 33554432), (nat_lit 295148204320085905699)), ((nat_lit
  33554432), (nat_lit 1209220972622788845244673)), ((nat_lit 33554432), (nat_lit
  75853016734073993957650)), ((nat_lit 33554432), (nat_lit 590300912166515183906)), ((nat_lit
  33554432), (nat_lit 18447026790219194660)), ((nat_lit 33554432), (nat_lit
  1208944271445258978533634)), ((nat_lit 33554432), (nat_lit 75576315556544127246611)), ((nat_lit
  33554432), (nat_lit 4740818313499198496802)), ((nat_lit 33554432), (nat_lit
  313599734636648472867)), ((nat_lit 33554432), (nat_lit 36898557106781761828)), ((nat_lit
  33554432), (nat_lit 1152940273900331300)), ((nat_lit 33554432), (nat_lit
  1208926977358742659670274)), ((nat_lit 33554432), (nat_lit 75559021470027808383251)), ((nat_lit
  33554432), (nat_lit 296305648120329609507)), ((nat_lit 33554432), (nat_lit
  19604470590462898468)), ((nat_lit 33554432), (nat_lit 2310384074144035108)), ((nat_lit
  50331648), (nat_lit 300313259155748)), ((nat_lit 50331648), (nat_lit
  1208925824718782018494722)), ((nat_lit 50331648), (nat_lit 75557868830067167207699)), ((nat_lit
  50331648), (nat_lit 295153008159688433955)), ((nat_lit 50331648), (nat_lit
  18451830629821722916)), ((nat_lit 50331648), (nat_lit 1157744113502859556)), ((nat_lit
  67108864), (nat_lit 5104152861684004))]
/-- The packed raises of the exponents of numerators. -/
def Et40 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 1213648186397811792740352)), ((nat_lit
  16777216), (nat_lit
  80280230509096941453329)), ((nat_lit 16777216), (nat_lit 155838099038850849505280)), ((nat_lit
  16777216), (nat_lit 1209220967818949242716417)), ((nat_lit 16777216), (nat_lit
  75853011930234391429394)), ((nat_lit 16777216), (nat_lit 151410880459988299481345)), ((nat_lit
  16777216), (nat_lit 5017514687189462679585)), ((nat_lit 16777216), (nat_lit
  80575383216943370731536)), ((nat_lit 16777216), (nat_lit 1209516120526795671994624)), ((nat_lit
  16777216), (nat_lit 76148164638080820707601)), ((nat_lit 16777216), (nat_lit
  5312667395035891957792)), ((nat_lit 16777216), (nat_lit 1208944266641419376005378)), ((nat_lit
  16777216), (nat_lit 75576310752704524718355)), ((nat_lit 16777216), (nat_lit
  151134179282458432770306)), ((nat_lit 16777216), (nat_lit 4740813509659595968546)), ((nat_lit
  16777216), (nat_lit 1213666637928128355307520)), ((nat_lit 16777216), (nat_lit
  80298682039413504020497)), ((nat_lit 16777216), (nat_lit 313594930797045944611)), ((nat_lit
  16777216), (nat_lit 1209239419349265805283585)), ((nat_lit 16777216), (nat_lit
  75871463460550953996562)), ((nat_lit 16777216), (nat_lit 5035966217506025246753)), ((nat_lit
  16777216), (nat_lit 608747638643475222818)), ((nat_lit 16777216), (nat_lit
  1208962718171735938572546)), ((nat_lit 16777216), (nat_lit 75594762283021087285523)), ((nat_lit
  16777216), (nat_lit 4759265039976158535714)), ((nat_lit 16777216), (nat_lit
  332046461113608511779)), ((nat_lit 16777216), (nat_lit 1208926972554903057142018)), ((nat_lit
  16777216), (nat_lit 75559016666188205854995)), ((nat_lit 16777216), (nat_lit
  151116885195942113906946)), ((nat_lit 16777216), (nat_lit 4723519423143277105186)), ((nat_lit
  16777216), (nat_lit 80281387952897185157137)), ((nat_lit 16777216), (nat_lit
  296300844280727081251)), ((nat_lit 16777216), (nat_lit 1209222125262749486420225)), ((nat_lit
  16777216), (nat_lit 75854169374034635133202)), ((nat_lit 16777216), (nat_lit
  5018672130989706383393)), ((nat_lit 16777216), (nat_lit 591453552127156359458)), ((nat_lit
  16777216), (nat_lit 19599666750860370212)), ((nat_lit 16777216), (nat_lit
  1208945424085219619709186)), ((nat_lit 16777216), (nat_lit 75577468196504768422163)), ((nat_lit
  16777216), (nat_lit 4741970953459839672354)), ((nat_lit 16777216), (nat_lit
  314752374597289648419)), ((nat_lit 16777216), (nat_lit 38051197067422937380)), ((nat_lit
  16777216), (nat_lit 1208928129998703300845826)), ((nat_lit 16777216), (nat_lit
  75560174109988449558803)), ((nat_lit 16777216), (nat_lit 4724676866943520808994)), ((nat_lit
  16777216), (nat_lit 297458288080970785059)), ((nat_lit 16777216), (nat_lit
  20757110551104074020)), ((nat_lit 33554432), (nat_lit 1208925819914942415966466)), ((nat_lit
  33554432), (nat_lit 75557864026227564679443)), ((nat_lit 33554432), (nat_lit
  151115732555981472731394)), ((nat_lit 33554432), (nat_lit 4722366783182635929634)), ((nat_lit
  33554432), (nat_lit 295148204320085905699)), ((nat_lit 33554432), (nat_lit
  1209220972622788845244673)), ((nat_lit 33554432), (nat_lit 75853016734073993957650)), ((nat_lit
  33554432), (nat_lit 590300912166515183906)), ((nat_lit 33554432), (nat_lit
  18447026790219194660)), ((nat_lit 33554432), (nat_lit 1208944271445258978533634)), ((nat_lit
  33554432), (nat_lit 75576315556544127246611)), ((nat_lit 33554432), (nat_lit
  4740818313499198496802)), ((nat_lit 33554432), (nat_lit 313599734636648472867)), ((nat_lit
  33554432), (nat_lit 36898557106781761828)), ((nat_lit 33554432), (nat_lit 1152940273900331300)),
  ((nat_lit 33554432), (nat_lit 1208926977358742659670274)), ((nat_lit 33554432), (nat_lit
  75559021470027808383251)), ((nat_lit 33554432), (nat_lit 296305648120329609507)), ((nat_lit
  33554432), (nat_lit 19604470590462898468)), ((nat_lit 33554432), (nat_lit 2310384074144035108)),
  ((nat_lit 50331648), (nat_lit 300313259155748)), ((nat_lit 50331648), (nat_lit
  1208925824718782018494722)), ((nat_lit 50331648), (nat_lit 75557868830067167207699)), ((nat_lit
  50331648), (nat_lit 295153008159688433955)), ((nat_lit 50331648), (nat_lit
  18451830629821722916)), ((nat_lit 50331648), (nat_lit 1157744113502859556)), ((nat_lit
  67108864), (nat_lit 5104152861684004))]
/-- The rows as pairs of natural numbers. -/
def V40 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C40 : Cols := ⟨[(nat_lit 1606938044258990274149527977428021299330027837128799865010174),
  (nat_lit
  1569275433846668798524832442660613411850432207123038338047), (nat_lit
  1532495540864496424243433885847115829024512915826278398), (nat_lit
  1496577675234410473326163075760106475125785201999871), (nat_lit
  1461500244896786706988165796728962045097881370624), (nat_lit
  1425855257261818742732236702664955696013901824), (nat_lit
  5571100250174927984372604988604915836258308), (nat_lit
  1362459995022643153808389435034722893824)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1208925824418468759338974),
  (nat_lit 75557868529753908051951), (nat_lit 4722371286708979302142), (nat_lit
  295152707846429278207), (nat_lit 18451530316562567168), (nat_lit 1157443800243703808), (nat_lit
  0), (nat_lit 4803839602528256)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 14111205548429020), (nat_lit 0)]⟩
/-! ### The class 41: 6 lines -/

/-- The exponents of the class 41. -/
noncomputable def A41 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit
  1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit
  1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1056769), (nat_lit 1056784), (nat_lit
  1057024), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit
  1114144), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1122304), (nat_lit
  2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit
  2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 41 with the total power of the variables off the face, packed. -/
def tE41 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf)) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  (.node .leaf (nat_lit 69634) (nat_lit 0) .leaf))) (nat_lit 69648) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf
  (nat_lit 69888) (nat_lit 0) .leaf)) (nat_lit 69889) (nat_lit 0) (.node (.node .leaf (nat_lit
  69904) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node .leaf (nat_lit 73744) (nat_lit 0)
  .leaf)))) (nat_lit 73984) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048833)
  (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) (.node .leaf (nat_lit 1048848) (nat_lit 0)
  .leaf)) (nat_lit 1048849) (nat_lit 0) (.node (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf)
  (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf))) (nat_lit
  1052688) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit
  1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf)) (nat_lit 1052929)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1056769) (nat_lit
  0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf))))) (nat_lit 1057024) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114)
  (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf)) (nat_lit 1114129) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) (.node
  .leaf (nat_lit 1118209) (nat_lit 0) .leaf))) (nat_lit 1118224) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node .leaf (nat_lit
  2097424) (nat_lit 0) .leaf)) (nat_lit 2101249) (nat_lit 0) (.node (.node .leaf (nat_lit 2101264)
  (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) (.node .leaf (nat_lit 2162689) (nat_lit 0)
  .leaf)))) (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2166784)
  (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) (.node .leaf (nat_lit 16777474) (nat_lit 0)
  .leaf)) (nat_lit 16777488) (nat_lit 0) (.node (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf)
  (nat_lit 16777504) (nat_lit 0) (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf))) (nat_lit
  16781314) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit
  16781329) (nat_lit 0) (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf)) (nat_lit 16781568)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16781569) (nat_lit 0) .leaf) (nat_lit 16781584)
  (nat_lit 0) (.node .leaf (nat_lit 16785409) (nat_lit 0) .leaf)))))) (nat_lit 16785424) (nat_lit
  0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf)
  (nat_lit 16842753) (nat_lit 0) (.node .leaf (nat_lit 16842754) (nat_lit 0) .leaf)) (nat_lit
  16842768) (nat_lit 0) (.node (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit
  16842784) (nat_lit 0) (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf))) (nat_lit 16843009)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849)
  (nat_lit 0) (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf)) (nat_lit 16850944) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825794) (nat_lit 0) (.node
  .leaf (nat_lit 17825808) (nat_lit 0) .leaf)))) (nat_lit 17825809) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit 0) (.node
  .leaf (nat_lit 17826049) (nat_lit 0) .leaf)) (nat_lit 17826064) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf))) (nat_lit 17830144) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node .leaf (nat_lit
  17891329) (nat_lit 0) .leaf)) (nat_lit 17891344) (nat_lit 0) (.node (.node .leaf (nat_lit
  17895424) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) (.node .leaf (nat_lit 18874384)
  (nat_lit 0) .leaf))))) (nat_lit 18874624) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) (.node .leaf (nat_lit
  33554433) (nat_lit 0) .leaf)) (nat_lit 33554434) (nat_lit 0) (.node (.node .leaf (nat_lit
  33554448) (nat_lit 0) .leaf) (nat_lit 33554449) (nat_lit 0) (.node .leaf (nat_lit 33554464)
  (nat_lit 0) .leaf))) (nat_lit 33554688) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  33554689) (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) (.node .leaf (nat_lit 33558529)
  (nat_lit 0) .leaf)) (nat_lit 33558544) (nat_lit 0) (.node (.node .leaf (nat_lit 33562624)
  (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) (.node .leaf (nat_lit 33619969) (nat_lit 0)
  .leaf)))) (nat_lit 33619984) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 33624064)
  (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf (nat_lit 34603009) (nat_lit 0)
  .leaf)) (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)
  (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit
  50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit
  50331664) (nat_lit 0) (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf)) (nat_lit 50397184)
  (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit 67108864)
  (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E41 : List (List ℕ) := (keysK tE41).map (digsK 7)
/-- The rows of the class 41, with the losses. -/
def U41 : List (List ℤ) := [[0, 0, -2, 0, -2, -1, 4], [0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0,
  1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1,
  1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0,
  0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 41. -/
def S41 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 1], [0,
  0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 3, 0, 1],
  [0, 0, 1, 3, 0, 0, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 1, 0, 0, 0, 1]]), ([0, 0, 1, 1, 1, 0, -1,
  1], [[0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 3, 1],
  [0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 1, 0, 0, 1], [3, 0, 0, 0, 1, 0, 1], [3, 0, 0, 1, 0, 0, 1]]),
  ([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 3, 1, 0, 1], [0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 2, 1],
  [0, 0, 1, 2, 1, 0, 1], [0, 2, 1, 0, 1, 0, 1], [2, 0, 1, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 2, 0, 1, 1],
  [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 0, 1, 1]]),
  ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1], [0, 2, 0, 0, 1, 1,
  1], [0, 2, 0, 1, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 0, 1, 1, 0, 1]]), ([1, 1, 1, 0, 1, 0,
  -1, 1], [[0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 1, 0, 1,
  1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 2, 0, 1, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1,
  1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 2, 1, 0,
  1]]), ([0, 0, -2, 0, -2, -1, 4], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 1, 0, 0,
  2, 1], [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 2, 8, 3], [0, 1, 1, 0, 0, 2,
  1], [0, 1, 2, 1, 0, 8, 3], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 2, 8, 3], [1, 0, 1, 0, 0, 2, 1],
  [1, 0, 2, 1, 0, 8, 3]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 0, 1,
  1], [0, 0, 1, 1, 1, 0, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 1, 1, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2,
  1], [[0, 0, 1, 1, 2, 2, 2], [0, 0, 2, 1, 1, 2, 2], [0, 1, 1, 0, 2, 2, 2], [0, 1, 2, 0, 1, 2, 2],
  [1, 0, 1, 0, 2, 2, 2], [1, 0, 2, 0, 1, 2, 2]]), ([1, 1, 0, 1, 0, 0, -1, 1], [])]
theorem ok41 : FacetFamily.Ok 6 (A41.map fun a => (a, 1)) U41 ![28, 28, 21, 37, 28, 41] 49 4 S41 :=
  by decide +kernel
/-- The facet family of the class 41. -/
noncomputable def F41 : FacetFamily 6 := FacetFamily.ofCheck (A41.map fun a => (a, 1)) U41 _ _ 4
  S41 ok41
/-- The packed raises of the exponents. -/
def As41 : List ℕ := [(nat_lit 18519083216275570688), (nat_lit 36965828462796406784), (nat_lit
  1225260647172866048),
  (nat_lit 19672005893693702144), (nat_lit 2378183324590997504), (nat_lit 18451529217318387730),
  (nat_lit 36898274463839223826), (nat_lit 1157706648215683090), (nat_lit 19604451894736519186),
  (nat_lit 2310629325633814546), (nat_lit 76842737631100928), (nat_lit 18523587984151937024),
  (nat_lit 1229765415049232384), (nat_lit 18456033985194754066), (nat_lit 1162211416092049426),
  (nat_lit 81347505507467264), (nat_lit 313666706851663708417), (nat_lit 332113452098184544513),
  (nat_lit 296372884282561003777), (nat_lit 314819629529081839873), (nat_lit
  297525806959979135233), (nat_lit 313599152852706525459), (nat_lit 332045898099227361555),
  (nat_lit 296305330283603820819), (nat_lit 314752075530124656915), (nat_lit
  297458252961021952275), (nat_lit 295224466373019238657), (nat_lit 313671211619540074753),
  (nat_lit 296377389050437370113), (nat_lit 313603657620582891795), (nat_lit
  296309835051480187155), (nat_lit 295228971140895604993), (nat_lit 313594930732602494993),
  (nat_lit 332041675979123331089), (nat_lit 296301108163499790353), (nat_lit
  314747853410020626449), (nat_lit 297454030840917921809), (nat_lit 295152690253958025233),
  (nat_lit 313599435500478861329), (nat_lit 296305612931376156689), (nat_lit
  295157195021834391569), (nat_lit 608814613134824182016), (nat_lit 591520790565721477376),
  (nat_lit 608747059135866999058), (nat_lit 591453236566764294418), (nat_lit
  590372372656179712256), (nat_lit 608742837015762968592), (nat_lit 591449014446660263952),
  (nat_lit 590300596537118498832)]
/-- The packed raises of all exponents. -/
def Es41 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18519083216275570688)), ((nat_lit 0), (nat_lit
  36965828462796406784)),
  ((nat_lit 0), (nat_lit 1225260647172866048)), ((nat_lit 0), (nat_lit 19672005893693702144)),
  ((nat_lit 0), (nat_lit 2378183324590997504)), ((nat_lit 0), (nat_lit 18451529217318387730)),
  ((nat_lit 0), (nat_lit 36898274463839223826)), ((nat_lit 0), (nat_lit 1157706648215683090)),
  ((nat_lit 0), (nat_lit 19604451894736519186)), ((nat_lit 0), (nat_lit 2310629325633814546)),
  ((nat_lit 0), (nat_lit 76842737631100928)), ((nat_lit 0), (nat_lit 18523587984151937024)),
  ((nat_lit 0), (nat_lit 1229765415049232384)), ((nat_lit 0), (nat_lit 18456033985194754066)),
  ((nat_lit 0), (nat_lit 1162211416092049426)), ((nat_lit 0), (nat_lit 81347505507467264)),
  ((nat_lit 0), (nat_lit 313666706851663708417)), ((nat_lit 0), (nat_lit 332113452098184544513)),
  ((nat_lit 0), (nat_lit 296372884282561003777)), ((nat_lit 0), (nat_lit 314819629529081839873)),
  ((nat_lit 0), (nat_lit 297525806959979135233)), ((nat_lit 0), (nat_lit 313599152852706525459)),
  ((nat_lit 0), (nat_lit 332045898099227361555)), ((nat_lit 0), (nat_lit 296305330283603820819)),
  ((nat_lit 0), (nat_lit 314752075530124656915)), ((nat_lit 0), (nat_lit 297458252961021952275)),
  ((nat_lit 0), (nat_lit 295224466373019238657)), ((nat_lit 0), (nat_lit 313671211619540074753)),
  ((nat_lit 0), (nat_lit 296377389050437370113)), ((nat_lit 0), (nat_lit 313603657620582891795)),
  ((nat_lit 0), (nat_lit 296309835051480187155)), ((nat_lit 0), (nat_lit 295228971140895604993)),
  ((nat_lit 0), (nat_lit 313594930732602494993)), ((nat_lit 0), (nat_lit 332041675979123331089)),
  ((nat_lit 0), (nat_lit 296301108163499790353)), ((nat_lit 0), (nat_lit 314747853410020626449)),
  ((nat_lit 0), (nat_lit 297454030840917921809)), ((nat_lit 0), (nat_lit 295152690253958025233)),
  ((nat_lit 0), (nat_lit 313599435500478861329)), ((nat_lit 0), (nat_lit 296305612931376156689)),
  ((nat_lit 0), (nat_lit 295157195021834391569)), ((nat_lit 0), (nat_lit 608814613134824182016)),
  ((nat_lit 0), (nat_lit 591520790565721477376)), ((nat_lit 0), (nat_lit 608747059135866999058)),
  ((nat_lit 0), (nat_lit 591453236566764294418)), ((nat_lit 0), (nat_lit 590372372656179712256)),
  ((nat_lit 0), (nat_lit 608742837015762968592)), ((nat_lit 0), (nat_lit 591449014446660263952)),
  ((nat_lit 0), (nat_lit 590300596537118498832)), ((nat_lit 16777216), (nat_lit
  18518801741315637506)), ((nat_lit 16777216), (nat_lit 36965546987836473602)), ((nat_lit
  16777216), (nat_lit 1224979172212932866)), ((nat_lit 16777216), (nat_lit 19671724418733768962)),
  ((nat_lit 16777216), (nat_lit 2377901849631064322)), ((nat_lit 16777216), (nat_lit
  18451247742358454548)), ((nat_lit 16777216), (nat_lit 36897992988879290644)), ((nat_lit
  16777216), (nat_lit 1157425173255749908)), ((nat_lit 16777216), (nat_lit 19604170419776586004)),
  ((nat_lit 16777216), (nat_lit 2310347850673881364)), ((nat_lit 16777216), (nat_lit
  76561262671167746)), ((nat_lit 16777216), (nat_lit 18523306509192003842)), ((nat_lit 16777216),
  (nat_lit 1229483940089299202)), ((nat_lit 16777216), (nat_lit 18455752510234820884)), ((nat_lit
  16777216), (nat_lit 1161929941132116244)), ((nat_lit 16777216), (nat_lit 81066030547534082)),
  ((nat_lit 16777216), (nat_lit 18447025622254424082)), ((nat_lit 16777216), (nat_lit
  36893770868775260178)), ((nat_lit 16777216), (nat_lit 1153203053151719442)), ((nat_lit
  16777216), (nat_lit 19599948299672555538)), ((nat_lit 16777216), (nat_lit 2306125730569850898)),
  ((nat_lit 16777216), (nat_lit 72339142567137280)), ((nat_lit 16777216), (nat_lit
  18519084389087973376)), ((nat_lit 16777216), (nat_lit 4785143609954322)), ((nat_lit 16777216),
  (nat_lit 18451530390130790418)), ((nat_lit 16777216), (nat_lit 1157707821028085778)), ((nat_lit
  16777216), (nat_lit 9289911486320658)), ((nat_lit 16777216), (nat_lit 313594649257642561811)),
  ((nat_lit 16777216), (nat_lit 332041394504163397907)), ((nat_lit 16777216), (nat_lit
  296300826688539857171)), ((nat_lit 16777216), (nat_lit 314747571935060693267)), ((nat_lit
  16777216), (nat_lit 297453749365957988627)), ((nat_lit 16777216), (nat_lit
  295219962777955275009)), ((nat_lit 16777216), (nat_lit 313666708024476111105)), ((nat_lit
  16777216), (nat_lit 296372885455373406465)), ((nat_lit 16777216), (nat_lit
  295152408778998092051)), ((nat_lit 16777216), (nat_lit 313599154025518928147)), ((nat_lit
  16777216), (nat_lit 296305331456416223507)), ((nat_lit 16777216), (nat_lit
  295224467545831641345)), ((nat_lit 16777216), (nat_lit 295156913546874458387)), ((nat_lit
  16777216), (nat_lit 295148186658894061585)), ((nat_lit 16777216), (nat_lit
  313594931905414897681)), ((nat_lit 16777216), (nat_lit 296301109336312193041)), ((nat_lit
  16777216), (nat_lit 295152691426770427921)), ((nat_lit 16777216), (nat_lit
  608742555540803035410)), ((nat_lit 16777216), (nat_lit 591448732971700330770)), ((nat_lit
  16777216), (nat_lit 590367869061115748608)), ((nat_lit 16777216), (nat_lit
  590300315062158565650)), ((nat_lit 16777216), (nat_lit 590296092942054535184)), ((nat_lit
  33554432), (nat_lit 18446744147294490900)), ((nat_lit 33554432), (nat_lit
  36893489393815326996)), ((nat_lit 33554432), (nat_lit 1152921578191786260)), ((nat_lit
  33554432), (nat_lit 19599666824712622356)), ((nat_lit 33554432), (nat_lit 2305844255609917716)),
  ((nat_lit 33554432), (nat_lit 72057667607204098)), ((nat_lit 33554432), (nat_lit
  18518802914128040194)), ((nat_lit 33554432), (nat_lit 4503668650021140)), ((nat_lit 33554432),
  (nat_lit 18451248915170857236)), ((nat_lit 33554432), (nat_lit 1157426346068152596)), ((nat_lit
  33554432), (nat_lit 9008436526387476)), ((nat_lit 33554432), (nat_lit 281548545990674)),
  ((nat_lit 33554432), (nat_lit 18447026795066826770)), ((nat_lit 33554432), (nat_lit
  1153204225964122130)), ((nat_lit 33554432), (nat_lit 4786316422357010)), ((nat_lit 33554432),
  (nat_lit 295147905183934128403)), ((nat_lit 33554432), (nat_lit 313594650430454964499)),
  ((nat_lit 33554432), (nat_lit 296300827861352259859)), ((nat_lit 33554432), (nat_lit
  295152409951810494739)), ((nat_lit 33554432), (nat_lit 295148187831706464273)), ((nat_lit
  33554432), (nat_lit 590295811467094602002)), ((nat_lit 50331648), (nat_lit 73586057492)),
  ((nat_lit 50331648), (nat_lit 18446745320106893588)), ((nat_lit 50331648), (nat_lit
  1152922751004188948)), ((nat_lit 50331648), (nat_lit 4504841462423828)), ((nat_lit 50331648),
  (nat_lit 282721358393362)), ((nat_lit 50331648), (nat_lit 295147906356746531091)), ((nat_lit
  67108864), (nat_lit 1246398460180))]
/-- The packed raises of the exponents of numerators. -/
def Et41 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 18518801741315637506)), ((nat_lit
  16777216), (nat_lit
  36965546987836473602)), ((nat_lit 16777216), (nat_lit 1224979172212932866)), ((nat_lit
  16777216), (nat_lit 19671724418733768962)), ((nat_lit 16777216), (nat_lit 2377901849631064322)),
  ((nat_lit 16777216), (nat_lit 18451247742358454548)), ((nat_lit 16777216), (nat_lit
  36897992988879290644)), ((nat_lit 16777216), (nat_lit 1157425173255749908)), ((nat_lit
  16777216), (nat_lit 19604170419776586004)), ((nat_lit 16777216), (nat_lit 2310347850673881364)),
  ((nat_lit 16777216), (nat_lit 76561262671167746)), ((nat_lit 16777216), (nat_lit
  18523306509192003842)), ((nat_lit 16777216), (nat_lit 1229483940089299202)), ((nat_lit
  16777216), (nat_lit 18455752510234820884)), ((nat_lit 16777216), (nat_lit 1161929941132116244)),
  ((nat_lit 16777216), (nat_lit 81066030547534082)), ((nat_lit 16777216), (nat_lit
  18447025622254424082)), ((nat_lit 16777216), (nat_lit 36893770868775260178)), ((nat_lit
  16777216), (nat_lit 1153203053151719442)), ((nat_lit 16777216), (nat_lit 19599948299672555538)),
  ((nat_lit 16777216), (nat_lit 2306125730569850898)), ((nat_lit 16777216), (nat_lit
  72339142567137280)), ((nat_lit 16777216), (nat_lit 18519084389087973376)), ((nat_lit 16777216),
  (nat_lit 4785143609954322)), ((nat_lit 16777216), (nat_lit 18451530390130790418)), ((nat_lit
  16777216), (nat_lit 1157707821028085778)), ((nat_lit 16777216), (nat_lit 9289911486320658)),
  ((nat_lit 16777216), (nat_lit 313594649257642561811)), ((nat_lit 16777216), (nat_lit
  332041394504163397907)), ((nat_lit 16777216), (nat_lit 296300826688539857171)), ((nat_lit
  16777216), (nat_lit 314747571935060693267)), ((nat_lit 16777216), (nat_lit
  297453749365957988627)), ((nat_lit 16777216), (nat_lit 295219962777955275009)), ((nat_lit
  16777216), (nat_lit 313666708024476111105)), ((nat_lit 16777216), (nat_lit
  296372885455373406465)), ((nat_lit 16777216), (nat_lit 295152408778998092051)), ((nat_lit
  16777216), (nat_lit 313599154025518928147)), ((nat_lit 16777216), (nat_lit
  296305331456416223507)), ((nat_lit 16777216), (nat_lit 295224467545831641345)), ((nat_lit
  16777216), (nat_lit 295156913546874458387)), ((nat_lit 16777216), (nat_lit
  295148186658894061585)), ((nat_lit 16777216), (nat_lit 313594931905414897681)), ((nat_lit
  16777216), (nat_lit 296301109336312193041)), ((nat_lit 16777216), (nat_lit
  295152691426770427921)), ((nat_lit 16777216), (nat_lit 608742555540803035410)), ((nat_lit
  16777216), (nat_lit 591448732971700330770)), ((nat_lit 16777216), (nat_lit
  590367869061115748608)), ((nat_lit 16777216), (nat_lit 590300315062158565650)), ((nat_lit
  16777216), (nat_lit 590296092942054535184)), ((nat_lit 33554432), (nat_lit
  18446744147294490900)), ((nat_lit 33554432), (nat_lit 36893489393815326996)), ((nat_lit
  33554432), (nat_lit 1152921578191786260)), ((nat_lit 33554432), (nat_lit 19599666824712622356)),
  ((nat_lit 33554432), (nat_lit 2305844255609917716)), ((nat_lit 33554432), (nat_lit
  72057667607204098)), ((nat_lit 33554432), (nat_lit 18518802914128040194)), ((nat_lit 33554432),
  (nat_lit 4503668650021140)), ((nat_lit 33554432), (nat_lit 18451248915170857236)), ((nat_lit
  33554432), (nat_lit 1157426346068152596)), ((nat_lit 33554432), (nat_lit 9008436526387476)),
  ((nat_lit 33554432), (nat_lit 281548545990674)), ((nat_lit 33554432), (nat_lit
  18447026795066826770)), ((nat_lit 33554432), (nat_lit 1153204225964122130)), ((nat_lit
  33554432), (nat_lit 4786316422357010)), ((nat_lit 33554432), (nat_lit 295147905183934128403)),
  ((nat_lit 33554432), (nat_lit 313594650430454964499)), ((nat_lit 33554432), (nat_lit
  296300827861352259859)), ((nat_lit 33554432), (nat_lit 295152409951810494739)), ((nat_lit
  33554432), (nat_lit 295148187831706464273)), ((nat_lit 33554432), (nat_lit
  590295811467094602002)), ((nat_lit 50331648), (nat_lit 73586057492)), ((nat_lit 50331648),
  (nat_lit 18446745320106893588)), ((nat_lit 50331648), (nat_lit 1152922751004188948)), ((nat_lit
  50331648), (nat_lit 4504841462423828)), ((nat_lit 50331648), (nat_lit 282721358393362)),
  ((nat_lit 50331648), (nat_lit 295147906356746531091)), ((nat_lit 67108864), (nat_lit
  1246398460180))]
/-- The rows as pairs of natural numbers. -/
def V41 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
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
def C41 : Cols := ⟨[(nat_lit 1461501637330901621398359949384454825654645424128), (nat_lit
  1427247692704663075733402637621301135095627776), (nat_lit
  1393796573611358621462649412052016118627326), (nat_lit
  1361128170878427760415260127378618187776), (nat_lit 1327931190460032539923818554877542398),
  (nat_lit 1496577676626844586943766705876920955137077700198399), (nat_lit
  5188491428435030983541075655787524), (nat_lit 1268889750375080065623287398400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246520836096), (nat_lit 1152922677418131456), (nat_lit 72058766833549294),
  (nat_lit 4504767876366336), (nat_lit 282647772335870), (nat_lit 295147906283160473599), (nat_lit
  0), (nat_lit 1172812402688)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3444851150572), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
