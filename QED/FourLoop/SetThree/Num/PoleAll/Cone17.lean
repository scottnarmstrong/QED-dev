/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 45 to 46 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 45: 6 lines -/

/-- The exponents of the class 45. -/
noncomputable def A45 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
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
/-- The exponents of the class 45 with the total power of the variables off the face, packed. -/
def tE45 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 69633)
  (nat_lit 0) .leaf)) (nat_lit 69648) (nat_lit 0) (.node (.node .leaf (nat_lit 69664) (nat_lit 0)
  .leaf) (nat_lit 69888) (nat_lit 0) (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf))) (nat_lit
  73729) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984)
  (nat_lit 0) (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf)) (nat_lit 131344) (nat_lit 0)
  (.node (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) (.node
  .leaf (nat_lit 135424) (nat_lit 0) .leaf)))) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node .leaf
  (nat_lit 1052673) (nat_lit 0) .leaf)) (nat_lit 1052688) (nat_lit 0) (.node (.node .leaf (nat_lit
  1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) (.node .leaf (nat_lit 1052944)
  (nat_lit 0) .leaf))) (nat_lit 1056769) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056784)
  (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node .leaf (nat_lit 1114113) (nat_lit 0)
  .leaf)) (nat_lit 1114128) (nat_lit 0) (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf)
  (nat_lit 1114369) (nat_lit 0) (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf))))) (nat_lit
  1118208) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1118209) (nat_lit 0)
  .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)) (nat_lit
  1122304) (nat_lit 0) (.node (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664)
  (nat_lit 0) (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf))) (nat_lit 2097409) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0)
  (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf)))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) (.node .leaf (nat_lit
  16781313) (nat_lit 0) .leaf)) (nat_lit 16781328) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781344) (nat_lit 0) .leaf) (nat_lit 16781568) (nat_lit 0) (.node .leaf (nat_lit 16781584)
  (nat_lit 0) .leaf))) (nat_lit 16785409) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node .leaf (nat_lit 16842753)
  (nat_lit 0) .leaf)) (nat_lit 16842768) (nat_lit 0) (.node (.node .leaf (nat_lit 16842784)
  (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0)
  .leaf)))))) (nat_lit 16843024) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit 0) (.node .leaf (nat_lit
  16846864) (nat_lit 0) .leaf)) (nat_lit 16847104) (nat_lit 0) (.node (.node .leaf (nat_lit
  16850944) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) (.node .leaf (nat_lit 16908304)
  (nat_lit 0) .leaf))) (nat_lit 16908544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16912384) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node .leaf (nat_lit 17825808)
  (nat_lit 0) .leaf)) (nat_lit 17825824) (nat_lit 0) (.node (.node .leaf (nat_lit 17826048)
  (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node .leaf (nat_lit 17826064) (nat_lit 0)
  .leaf)))) (nat_lit 17829888) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17829889)
  (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) (.node .leaf (nat_lit 17830144) (nat_lit 0)
  .leaf)) (nat_lit 17833984) (nat_lit 0) (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf)
  (nat_lit 17891329) (nat_lit 0) (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf))) (nat_lit
  17891584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit
  17956864) (nat_lit 0) (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf)) (nat_lit 18874384)
  (nat_lit 0) (.node (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464)
  (nat_lit 0) (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf))))) (nat_lit 33554433) (nat_lit
  0) (.node (.node (.node (.node (.node .leaf (nat_lit 33554448) (nat_lit 0) .leaf) (nat_lit
  33554464) (nat_lit 0) (.node .leaf (nat_lit 33554688) (nat_lit 0) .leaf)) (nat_lit 33554689)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554704) (nat_lit 0) .leaf) (nat_lit 33558528)
  (nat_lit 0) (.node .leaf (nat_lit 33558529) (nat_lit 0) .leaf))) (nat_lit 33558544) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 33558784) (nat_lit 0) .leaf) (nat_lit 33562624) (nat_lit 0)
  (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf)) (nat_lit 33619969) (nat_lit 0) (.node (.node
  .leaf (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node .leaf (nat_lit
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
noncomputable def E45 : List (List ℕ) := (keysK tE45).map (digsK 7)
/-- The rows of the class 45, with the losses. -/
def U45 : List (List ℤ) := [[-2, -1, -2, -1, 0, 0, 4], [-2, -1, 0, 0, 0, 0, 2], [0, 0, -1, 0, 0,
  0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 0, 1, -1, 1], [0, 0, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1,
  0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 0, 1, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2,
  1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1,
  -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0,
  1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 45. -/
def S45 : List (List ℤ × List (List ℤ)) := [([-2, -1, -2, -1, 0, 0, 4], [[0, 0, 2, 0, 0, 0, 1],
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
theorem ok45 : FacetFamily.Ok 6 (A45.map fun a => (a, 1)) U45 ![15, 27, 21, 36, 40, 40] 48 4 S45 :=
  by decide +kernel
/-- The facet family of the class 45. -/
noncomputable def F45 : FacetFamily 6 := FacetFamily.ofCheck (A45.map fun a => (a, 1)) U45 _ _ 4
  S45 ok45
/-- The packed raises of the exponents. -/
def As45 : List ℕ := [(nat_lit 1213666633124288752779264), (nat_lit 80298677235573901492241),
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
def Es45 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1213666633124288752779264)), ((nat_lit 0),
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
  4723519423143277105186)), ((nat_lit 16777216), (nat_lit 1213649343841612036444160)), ((nat_lit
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
  33554432), (nat_lit 1213648191201651395268608)), ((nat_lit 33554432), (nat_lit
  80280235312936543981585)), ((nat_lit 33554432), (nat_lit 295148204320085905699)), ((nat_lit
  33554432), (nat_lit 1209220972622788845244673)), ((nat_lit 33554432), (nat_lit
  75853016734073993957650)), ((nat_lit 33554432), (nat_lit 5017519491029065207841)), ((nat_lit
  33554432), (nat_lit 590300912166515183906)), ((nat_lit 33554432), (nat_lit
  18447026790219194660)), ((nat_lit 33554432), (nat_lit 1208944271445258978533634)), ((nat_lit
  33554432), (nat_lit 75576315556544127246611)), ((nat_lit 33554432), (nat_lit
  4740818313499198496802)), ((nat_lit 33554432), (nat_lit 313599734636648472867)), ((nat_lit
  33554432), (nat_lit 36898557106781761828)), ((nat_lit 33554432), (nat_lit 1152940273900331300)),
  ((nat_lit 33554432), (nat_lit 1208926977358742659670274)), ((nat_lit 33554432), (nat_lit
  75559021470027808383251)), ((nat_lit 33554432), (nat_lit 4723524226982879633442)), ((nat_lit
  33554432), (nat_lit 296305648120329609507)), ((nat_lit 33554432), (nat_lit
  19604470590462898468)), ((nat_lit 33554432), (nat_lit 2310384074144035108)), ((nat_lit
  50331648), (nat_lit 300313259155748)), ((nat_lit 50331648), (nat_lit
  1208925824718782018494722)), ((nat_lit 50331648), (nat_lit 75557868830067167207699)), ((nat_lit
  50331648), (nat_lit 4722371587022238457890)), ((nat_lit 50331648), (nat_lit
  295153008159688433955)), ((nat_lit 50331648), (nat_lit 18451830629821722916)), ((nat_lit
  50331648), (nat_lit 1157744113502859556)), ((nat_lit 67108864), (nat_lit 5104152861684004))]
/-- The packed raises of the exponents of numerators. -/
def Et45 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 1213648186397811792740352)), ((nat_lit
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
  16777216), (nat_lit 1213649343841612036444160)), ((nat_lit 16777216), (nat_lit
  80281387952897185157137)), ((nat_lit 16777216), (nat_lit 296300844280727081251)), ((nat_lit
  16777216), (nat_lit 1209222125262749486420225)), ((nat_lit 16777216), (nat_lit
  75854169374034635133202)), ((nat_lit 16777216), (nat_lit 5018672130989706383393)), ((nat_lit
  16777216), (nat_lit 591453552127156359458)), ((nat_lit 16777216), (nat_lit
  19599666750860370212)), ((nat_lit 16777216), (nat_lit 1208945424085219619709186)), ((nat_lit
  16777216), (nat_lit 75577468196504768422163)), ((nat_lit 16777216), (nat_lit
  4741970953459839672354)), ((nat_lit 16777216), (nat_lit 314752374597289648419)), ((nat_lit
  16777216), (nat_lit 38051197067422937380)), ((nat_lit 16777216), (nat_lit
  1208928129998703300845826)), ((nat_lit 16777216), (nat_lit 75560174109988449558803)), ((nat_lit
  16777216), (nat_lit 4724676866943520808994)), ((nat_lit 16777216), (nat_lit
  297458288080970785059)), ((nat_lit 16777216), (nat_lit 20757110551104074020)), ((nat_lit
  33554432), (nat_lit 1208925819914942415966466)), ((nat_lit 33554432), (nat_lit
  75557864026227564679443)), ((nat_lit 33554432), (nat_lit 151115732555981472731394)), ((nat_lit
  33554432), (nat_lit 4722366783182635929634)), ((nat_lit 33554432), (nat_lit
  1213648191201651395268608)), ((nat_lit 33554432), (nat_lit 80280235312936543981585)), ((nat_lit
  33554432), (nat_lit 295148204320085905699)), ((nat_lit 33554432), (nat_lit
  1209220972622788845244673)), ((nat_lit 33554432), (nat_lit 75853016734073993957650)), ((nat_lit
  33554432), (nat_lit 5017519491029065207841)), ((nat_lit 33554432), (nat_lit
  590300912166515183906)), ((nat_lit 33554432), (nat_lit 18447026790219194660)), ((nat_lit
  33554432), (nat_lit 1208944271445258978533634)), ((nat_lit 33554432), (nat_lit
  75576315556544127246611)), ((nat_lit 33554432), (nat_lit 4740818313499198496802)), ((nat_lit
  33554432), (nat_lit 313599734636648472867)), ((nat_lit 33554432), (nat_lit
  36898557106781761828)), ((nat_lit 33554432), (nat_lit 1152940273900331300)), ((nat_lit
  33554432), (nat_lit 1208926977358742659670274)), ((nat_lit 33554432), (nat_lit
  75559021470027808383251)), ((nat_lit 33554432), (nat_lit 4723524226982879633442)), ((nat_lit
  33554432), (nat_lit 296305648120329609507)), ((nat_lit 33554432), (nat_lit
  19604470590462898468)), ((nat_lit 33554432), (nat_lit 2310384074144035108)), ((nat_lit
  50331648), (nat_lit 300313259155748)), ((nat_lit 50331648), (nat_lit
  1208925824718782018494722)), ((nat_lit 50331648), (nat_lit 75557868830067167207699)), ((nat_lit
  50331648), (nat_lit 4722371587022238457890)), ((nat_lit 50331648), (nat_lit
  295153008159688433955)), ((nat_lit 50331648), (nat_lit 18451830629821722916)), ((nat_lit
  50331648), (nat_lit 1157744113502859556)), ((nat_lit 67108864), (nat_lit 5104152861684004))]
/-- The rows as pairs of natural numbers. -/
def V45 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C45 : Cols := ⟨[(nat_lit 1606938044258990274149527977428021299330027837128799865010174),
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
/-! ### The class 46: 6 lines -/

/-- The exponents of the class 46. -/
noncomputable def A46 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 1048833), (nat_lit
  1048848), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit 1052673), (nat_lit
  1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit
  1114128), (nat_lit 1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit
  1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 2097409), (nat_lit
  2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit
  2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 46 with the total power of the variables off the face, packed. -/
def tE46 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf))) (nat_lit
  69888) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf)) (nat_lit 73729) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node .leaf
  (nat_lit 1048833) (nat_lit 0) .leaf)))) (nat_lit 1048848) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node .leaf
  (nat_lit 1049104) (nat_lit 0) .leaf)) (nat_lit 1052673) (nat_lit 0) (.node (.node .leaf (nat_lit
  1052688) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928)
  (nat_lit 0) .leaf))) (nat_lit 1052929) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052944)
  (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) (.node .leaf (nat_lit 1056769) (nat_lit 0)
  .leaf)) (nat_lit 1056784) (nat_lit 0) (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf)
  (nat_lit 1114113) (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf))))) (nat_lit
  1114144) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1114369) (nat_lit 0)
  .leaf) (nat_lit 1114384) (nat_lit 0) (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf)) (nat_lit
  1118209) (nat_lit 0) (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464)
  (nat_lit 0) (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf))) (nat_lit 2097409) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0)
  (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf)))) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) (.node .leaf (nat_lit
  16777729) (nat_lit 0) .leaf)) (nat_lit 16777744) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781313) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781344)
  (nat_lit 0) .leaf))) (nat_lit 16781568) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16781569) (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit 16781824)
  (nat_lit 0) .leaf)) (nat_lit 16785409) (nat_lit 0) (.node (.node .leaf (nat_lit 16785424)
  (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node .leaf (nat_lit 16842753) (nat_lit 0)
  .leaf)))))) (nat_lit 16842768) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) .leaf) (nat_lit
  16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf)) (nat_lit 16843264)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849)
  (nat_lit 0) (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf))) (nat_lit 16847104) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0)
  (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf)) (nat_lit 17825824) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node .leaf (nat_lit
  17826064) (nat_lit 0) .leaf)))) (nat_lit 17826304) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit 0) (.node (.node .leaf (nat_lit
  17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node .leaf (nat_lit 17891329)
  (nat_lit 0) .leaf))) (nat_lit 17891344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node .leaf (nat_lit 18874369)
  (nat_lit 0) .leaf)) (nat_lit 18874384) (nat_lit 0) (.node (.node .leaf (nat_lit 18874624)
  (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node .leaf (nat_lit 18939904) (nat_lit 0)
  .leaf))))) (nat_lit 33554433) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  33554448) (nat_lit 0) .leaf) (nat_lit 33554464) (nat_lit 0) (.node .leaf (nat_lit 33554688)
  (nat_lit 0) .leaf)) (nat_lit 33554689) (nat_lit 0) (.node (.node .leaf (nat_lit 33554704)
  (nat_lit 0) .leaf) (nat_lit 33554944) (nat_lit 0) (.node .leaf (nat_lit 33558528) (nat_lit 0)
  .leaf))) (nat_lit 33558529) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558544) (nat_lit
  0) .leaf) (nat_lit 33558784) (nat_lit 0) (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf))
  (nat_lit 33619968) (nat_lit 0) (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf)
  (nat_lit 33619984) (nat_lit 0) (.node .leaf (nat_lit 33620224) (nat_lit 0) .leaf)))) (nat_lit
  33624064) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 34603008) (nat_lit 0) .leaf)
  (nat_lit 34603009) (nat_lit 0) (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf)) (nat_lit
  34603264) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf) (nat_lit
  34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit 50331648)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664)
  (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0)
  (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node
  .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E46 : List (List ℕ) := (keysK tE46).map (digsK 7)
/-- The rows of the class 46, with the losses. -/
def U46 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 1, 0,
  -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, 0, -1, 1], [1, 1,
  1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1,
  -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0,
  0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 46. -/
def S46 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
  0, 0, 0, 1, 3, 1], [0, 0, 0, 3, 1, 0, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 0, 1, 1]]), ([0, 0, 1, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 0, 3,
  1], [0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 0, 3, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1],
  [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 0, 1, 1]]), ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 1,
  1], [0, 0, 0, 1, 1, 0, 1], [0, 0, 1, 0, 1, 0, 1], [0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 1, 0, 1],
  [0, 2, 1, 0, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 0, 1, 1, 0, 1], [2, 0, 1, 0, 1, 0, 1]]),
  ([1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2,
  1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 2, 0, 1,
  1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 1,
  0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 2, 1, 0, 1]]), ([1, 1, 1, 1, 1,
  1, -3, 1], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 1, 0,
  1, 1], [0, 0, 1, 1, 1, 0, 1], [0, 0, 2, 0, 0, 1, 1], [0, 0, 2, 0, 1, 0, 1], [0, 1, 0, 0, 1, 1,
  1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 1, 0, 0, 1, 1],
  [1, 0, 1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 1, 0, 1, 1,
  1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 1, 0, 2, 1], [0, 0, 2, 0, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1],
  [0, 1, 1, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 2, 1]]), ([-2, -1, 0, 0, 0, 0, 2],
  [[1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]]), ([1, 1, 0, 1, 0, 0, -1, 1], [[0, 0, 2, 1, 0, 1,
  1], [0, 0, 2, 1, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1]])]
theorem ok46 : FacetFamily.Ok 6 (A46.map fun a => (a, 1)) U46 ![16, 26, 32, 36, 28, 41] 48 4 S46 :=
  by decide +kernel
/-- The facet family of the class 46. -/
noncomputable def F46 : FacetFamily 6 := FacetFamily.ofCheck (A46.map fun a => (a, 1)) U46 _ _ 4
  S46 ok46
/-- The packed raises of the exponents. -/
def As46 : List ℕ := [(nat_lit 1157442701017223168), (nat_lit 76578790448304129), (nat_lit
  148636457786937344),
  (nat_lit 1161946373944320000), (nat_lit 81082463375400961), (nat_lit 1153220576082399232),
  (nat_lit 72356665513480193), (nat_lit 144414332852113408), (nat_lit 4802671101943810), (nat_lit
  1157724249009496064), (nat_lit 76860338440577025), (nat_lit 9306344029040642), (nat_lit
  1153502124074672128), (nat_lit 72638213505753089), (nat_lit 5084219094216706), (nat_lit
  19604169178228981776), (nat_lit 18523305267660062737), (nat_lit 18595362934998695952), (nat_lit
  19608672851156078608), (nat_lit 18527808940587159569), (nat_lit 19599947053294157840), (nat_lit
  18519083142725238801), (nat_lit 18591140810063872016), (nat_lit 18451529148313702418), (nat_lit
  19604450726221254672), (nat_lit 18523586815652335633), (nat_lit 18456032821240799250), (nat_lit
  19600228601286430736), (nat_lit 18519364690717511697), (nat_lit 18451810696305975314), (nat_lit
  19599683170787655936), (nat_lit 18518819260218736897), (nat_lit 18590876927557370112), (nat_lit
  19604186843714752768), (nat_lit 18523322933145833729), (nat_lit 18447043140872376578), (nat_lit
  19599964718779928832), (nat_lit 18519100808211009793), (nat_lit 18451546813799473410), (nat_lit
  18447324688864649474), (nat_lit 38050913320926511376), (nat_lit 36970049410357592337), (nat_lit
  38046691195991687440), (nat_lit 36965827285422768401), (nat_lit 36898273291011232018), (nat_lit
  38046427313485185536), (nat_lit 36965563402916266497), (nat_lit 36893787283569906178)]
/-- The packed raises of all exponents. -/
def Es46 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1157442701017223168)), ((nat_lit 0), (nat_lit
  76578790448304129)),
  ((nat_lit 0), (nat_lit 148636457786937344)), ((nat_lit 0), (nat_lit 1161946373944320000)),
  ((nat_lit 0), (nat_lit 81082463375400961)), ((nat_lit 0), (nat_lit 1153220576082399232)),
  ((nat_lit 0), (nat_lit 72356665513480193)), ((nat_lit 0), (nat_lit 144414332852113408)),
  ((nat_lit 0), (nat_lit 4802671101943810)), ((nat_lit 0), (nat_lit 1157724249009496064)),
  ((nat_lit 0), (nat_lit 76860338440577025)), ((nat_lit 0), (nat_lit 9306344029040642)), ((nat_lit
  0), (nat_lit 1153502124074672128)), ((nat_lit 0), (nat_lit 72638213505753089)), ((nat_lit 0),
  (nat_lit 5084219094216706)), ((nat_lit 0), (nat_lit 19604169178228981776)), ((nat_lit 0),
  (nat_lit 18523305267660062737)), ((nat_lit 0), (nat_lit 18595362934998695952)), ((nat_lit 0),
  (nat_lit 19608672851156078608)), ((nat_lit 0), (nat_lit 18527808940587159569)), ((nat_lit 0),
  (nat_lit 19599947053294157840)), ((nat_lit 0), (nat_lit 18519083142725238801)), ((nat_lit 0),
  (nat_lit 18591140810063872016)), ((nat_lit 0), (nat_lit 18451529148313702418)), ((nat_lit 0),
  (nat_lit 19604450726221254672)), ((nat_lit 0), (nat_lit 18523586815652335633)), ((nat_lit 0),
  (nat_lit 18456032821240799250)), ((nat_lit 0), (nat_lit 19600228601286430736)), ((nat_lit 0),
  (nat_lit 18519364690717511697)), ((nat_lit 0), (nat_lit 18451810696305975314)), ((nat_lit 0),
  (nat_lit 19599683170787655936)), ((nat_lit 0), (nat_lit 18518819260218736897)), ((nat_lit 0),
  (nat_lit 18590876927557370112)), ((nat_lit 0), (nat_lit 19604186843714752768)), ((nat_lit 0),
  (nat_lit 18523322933145833729)), ((nat_lit 0), (nat_lit 18447043140872376578)), ((nat_lit 0),
  (nat_lit 19599964718779928832)), ((nat_lit 0), (nat_lit 18519100808211009793)), ((nat_lit 0),
  (nat_lit 18451546813799473410)), ((nat_lit 0), (nat_lit 18447324688864649474)), ((nat_lit 0),
  (nat_lit 38050913320926511376)), ((nat_lit 0), (nat_lit 36970049410357592337)), ((nat_lit 0),
  (nat_lit 38046691195991687440)), ((nat_lit 0), (nat_lit 36965827285422768401)), ((nat_lit 0),
  (nat_lit 36898273291011232018)), ((nat_lit 0), (nat_lit 38046427313485185536)), ((nat_lit 0),
  (nat_lit 36965563402916266497)), ((nat_lit 0), (nat_lit 36893787283569906178)), ((nat_lit
  16777216), (nat_lit 1157425108832227344)), ((nat_lit 16777216), (nat_lit 76561198263308305)),
  ((nat_lit 16777216), (nat_lit 148618865601941520)), ((nat_lit 16777216), (nat_lit
  1161928781759324176)), ((nat_lit 16777216), (nat_lit 81064871190405137)), ((nat_lit 16777216),
  (nat_lit 1153202983897403408)), ((nat_lit 16777216), (nat_lit 72339073328484369)), ((nat_lit
  16777216), (nat_lit 144396740667117584)), ((nat_lit 16777216), (nat_lit 4785078916947986)),
  ((nat_lit 16777216), (nat_lit 1157706656824500240)), ((nat_lit 16777216), (nat_lit
  76842746255581201)), ((nat_lit 16777216), (nat_lit 9288751844044818)), ((nat_lit 16777216),
  (nat_lit 1153484531889676304)), ((nat_lit 16777216), (nat_lit 72620621320757265)), ((nat_lit
  16777216), (nat_lit 5066626909220882)), ((nat_lit 16777216), (nat_lit 1152939101390901504)),
  ((nat_lit 16777216), (nat_lit 72075190821982465)), ((nat_lit 16777216), (nat_lit
  144132858160615680)), ((nat_lit 16777216), (nat_lit 4521196410446082)), ((nat_lit 16777216),
  (nat_lit 1157442774317998336)), ((nat_lit 16777216), (nat_lit 76578863749079297)), ((nat_lit
  16777216), (nat_lit 9024869337542914)), ((nat_lit 16777216), (nat_lit 299071475622146)),
  ((nat_lit 16777216), (nat_lit 1153220649383174400)), ((nat_lit 16777216), (nat_lit
  72356738814255361)), ((nat_lit 16777216), (nat_lit 4802744402718978)), ((nat_lit 16777216),
  (nat_lit 580619467895042)), ((nat_lit 16777216), (nat_lit 19599665578602660112)), ((nat_lit
  16777216), (nat_lit 18518801668033741073)), ((nat_lit 16777216), (nat_lit
  18590859335372374288)), ((nat_lit 16777216), (nat_lit 18451247673622204690)), ((nat_lit
  16777216), (nat_lit 19604169251529756944)), ((nat_lit 16777216), (nat_lit
  18523305340960837905)), ((nat_lit 16777216), (nat_lit 18455751346549301522)), ((nat_lit
  16777216), (nat_lit 18447025548687380754)), ((nat_lit 16777216), (nat_lit
  19599947126594933008)), ((nat_lit 16777216), (nat_lit 18519083216026013969)), ((nat_lit
  16777216), (nat_lit 18451529221614477586)), ((nat_lit 16777216), (nat_lit
  18447307096679653650)), ((nat_lit 16777216), (nat_lit 18446761666180878850)), ((nat_lit
  16777216), (nat_lit 19599683244088431104)), ((nat_lit 16777216), (nat_lit
  18518819333519512065)), ((nat_lit 16777216), (nat_lit 18451265339107975682)), ((nat_lit
  16777216), (nat_lit 18447043214173151746)), ((nat_lit 16777216), (nat_lit
  38046409721300189712)), ((nat_lit 16777216), (nat_lit 36965545810731270673)), ((nat_lit
  16777216), (nat_lit 36897991816319734290)), ((nat_lit 16777216), (nat_lit
  36893769691384910354)), ((nat_lit 16777216), (nat_lit 36893505808878408450)), ((nat_lit
  33554432), (nat_lit 1152921509205905680)), ((nat_lit 33554432), (nat_lit 72057598636986641)),
  ((nat_lit 33554432), (nat_lit 144115265975619856)), ((nat_lit 33554432), (nat_lit
  4503604225450258)), ((nat_lit 33554432), (nat_lit 1157425182133002512)), ((nat_lit 33554432),
  (nat_lit 76561271564083473)), ((nat_lit 33554432), (nat_lit 9007277152547090)), ((nat_lit
  33554432), (nat_lit 281479290626322)), ((nat_lit 33554432), (nat_lit 1153203057198178576)),
  ((nat_lit 33554432), (nat_lit 72339146629259537)), ((nat_lit 33554432), (nat_lit
  4785152217723154)), ((nat_lit 33554432), (nat_lit 563027282899218)), ((nat_lit 33554432),
  (nat_lit 17596784124418)), ((nat_lit 33554432), (nat_lit 1152939174691676672)), ((nat_lit
  33554432), (nat_lit 72075264122757633)), ((nat_lit 33554432), (nat_lit 4521269711221250)),
  ((nat_lit 33554432), (nat_lit 299144776397314)), ((nat_lit 33554432), (nat_lit
  18446744073995883026)), ((nat_lit 33554432), (nat_lit 19599665651903435280)), ((nat_lit
  33554432), (nat_lit 18518801741334516241)), ((nat_lit 33554432), (nat_lit
  18451247746922979858)), ((nat_lit 33554432), (nat_lit 18447025621988155922)), ((nat_lit
  33554432), (nat_lit 18446761739481654018)), ((nat_lit 33554432), (nat_lit
  36893488216693412626)), ((nat_lit 50331648), (nat_lit 4599128594)), ((nat_lit 50331648),
  (nat_lit 1152921582506680848)), ((nat_lit 50331648), (nat_lit 72057671937761809)), ((nat_lit
  50331648), (nat_lit 4503677526225426)), ((nat_lit 50331648), (nat_lit 281552591401490)),
  ((nat_lit 50331648), (nat_lit 17670084899586)), ((nat_lit 50331648), (nat_lit
  18446744147296658194)), ((nat_lit 67108864), (nat_lit 77899903762))]
/-- The packed raises of the exponents of numerators. -/
def Et46 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 1157425108832227344)), ((nat_lit
  16777216), (nat_lit
  76561198263308305)), ((nat_lit 16777216), (nat_lit 148618865601941520)), ((nat_lit 16777216),
  (nat_lit 1161928781759324176)), ((nat_lit 16777216), (nat_lit 81064871190405137)), ((nat_lit
  16777216), (nat_lit 1153202983897403408)), ((nat_lit 16777216), (nat_lit 72339073328484369)),
  ((nat_lit 16777216), (nat_lit 144396740667117584)), ((nat_lit 16777216), (nat_lit
  4785078916947986)), ((nat_lit 16777216), (nat_lit 1157706656824500240)), ((nat_lit 16777216),
  (nat_lit 76842746255581201)), ((nat_lit 16777216), (nat_lit 9288751844044818)), ((nat_lit
  16777216), (nat_lit 1153484531889676304)), ((nat_lit 16777216), (nat_lit 72620621320757265)),
  ((nat_lit 16777216), (nat_lit 5066626909220882)), ((nat_lit 16777216), (nat_lit
  1152939101390901504)), ((nat_lit 16777216), (nat_lit 72075190821982465)), ((nat_lit 16777216),
  (nat_lit 144132858160615680)), ((nat_lit 16777216), (nat_lit 4521196410446082)), ((nat_lit
  16777216), (nat_lit 1157442774317998336)), ((nat_lit 16777216), (nat_lit 76578863749079297)),
  ((nat_lit 16777216), (nat_lit 9024869337542914)), ((nat_lit 16777216), (nat_lit
  299071475622146)), ((nat_lit 16777216), (nat_lit 1153220649383174400)), ((nat_lit 16777216),
  (nat_lit 72356738814255361)), ((nat_lit 16777216), (nat_lit 4802744402718978)), ((nat_lit
  16777216), (nat_lit 580619467895042)), ((nat_lit 16777216), (nat_lit 19599665578602660112)),
  ((nat_lit 16777216), (nat_lit 18518801668033741073)), ((nat_lit 16777216), (nat_lit
  18590859335372374288)), ((nat_lit 16777216), (nat_lit 18451247673622204690)), ((nat_lit
  16777216), (nat_lit 19604169251529756944)), ((nat_lit 16777216), (nat_lit
  18523305340960837905)), ((nat_lit 16777216), (nat_lit 18455751346549301522)), ((nat_lit
  16777216), (nat_lit 18447025548687380754)), ((nat_lit 16777216), (nat_lit
  19599947126594933008)), ((nat_lit 16777216), (nat_lit 18519083216026013969)), ((nat_lit
  16777216), (nat_lit 18451529221614477586)), ((nat_lit 16777216), (nat_lit
  18447307096679653650)), ((nat_lit 16777216), (nat_lit 18446761666180878850)), ((nat_lit
  16777216), (nat_lit 19599683244088431104)), ((nat_lit 16777216), (nat_lit
  18518819333519512065)), ((nat_lit 16777216), (nat_lit 18451265339107975682)), ((nat_lit
  16777216), (nat_lit 18447043214173151746)), ((nat_lit 16777216), (nat_lit
  38046409721300189712)), ((nat_lit 16777216), (nat_lit 36965545810731270673)), ((nat_lit
  16777216), (nat_lit 36897991816319734290)), ((nat_lit 16777216), (nat_lit
  36893769691384910354)), ((nat_lit 16777216), (nat_lit 36893505808878408450)), ((nat_lit
  33554432), (nat_lit 1152921509205905680)), ((nat_lit 33554432), (nat_lit 72057598636986641)),
  ((nat_lit 33554432), (nat_lit 144115265975619856)), ((nat_lit 33554432), (nat_lit
  4503604225450258)), ((nat_lit 33554432), (nat_lit 1157425182133002512)), ((nat_lit 33554432),
  (nat_lit 76561271564083473)), ((nat_lit 33554432), (nat_lit 9007277152547090)), ((nat_lit
  33554432), (nat_lit 281479290626322)), ((nat_lit 33554432), (nat_lit 1153203057198178576)),
  ((nat_lit 33554432), (nat_lit 72339146629259537)), ((nat_lit 33554432), (nat_lit
  4785152217723154)), ((nat_lit 33554432), (nat_lit 563027282899218)), ((nat_lit 33554432),
  (nat_lit 17596784124418)), ((nat_lit 33554432), (nat_lit 1152939174691676672)), ((nat_lit
  33554432), (nat_lit 72075264122757633)), ((nat_lit 33554432), (nat_lit 4521269711221250)),
  ((nat_lit 33554432), (nat_lit 299144776397314)), ((nat_lit 33554432), (nat_lit
  18446744073995883026)), ((nat_lit 33554432), (nat_lit 19599665651903435280)), ((nat_lit
  33554432), (nat_lit 18518801741334516241)), ((nat_lit 33554432), (nat_lit
  18451247746922979858)), ((nat_lit 33554432), (nat_lit 18447025621988155922)), ((nat_lit
  33554432), (nat_lit 18446761739481654018)), ((nat_lit 33554432), (nat_lit
  36893488216693412626)), ((nat_lit 50331648), (nat_lit 4599128594)), ((nat_lit 50331648),
  (nat_lit 1152921582506680848)), ((nat_lit 50331648), (nat_lit 72057671937761809)), ((nat_lit
  50331648), (nat_lit 4503677526225426)), ((nat_lit 50331648), (nat_lit 281552591401490)),
  ((nat_lit 50331648), (nat_lit 17670084899586)), ((nat_lit 50331648), (nat_lit
  18446744147296658194)), ((nat_lit 67108864), (nat_lit 77899903762))]
/-- The rows as pairs of natural numbers. -/
def V46 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C46 : Cols := ⟨[(nat_lit 1427247692705958614646835888070756665678364670), (nat_lit
  1393796574906897534895901013302051889741823), (nat_lit
  1361129466417342403772118566457046990848), (nat_lit 1329226729373464609780527468143181824),
  (nat_lit 1296807803183625527269354057497600), (nat_lit
  1461501637330902916937272173707930620251052441600), (nat_lit 5066886160581084944864331695106),
  (nat_lit 1239150146850664126585241600)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1152921577907552254), (nat_lit
  72057667338633215), (nat_lit 4503672927096832), (nat_lit 281547992272896), (nat_lit
  17665485770992), (nat_lit 18446744142697529600), (nat_lit 0), (nat_lit 73300775168)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 215303196910),
  (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
