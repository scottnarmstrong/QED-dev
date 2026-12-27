/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 56 to 56 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 56: 6 lines -/

/-- The exponents of the class 56. -/
noncomputable def A56 : List (List ℕ) := [(nat_lit 273), (nat_lit 529), (nat_lit 4113), (nat_lit
  4353), (nat_lit 4368), (nat_lit 4369),
  (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449), (nat_lit 8464), (nat_lit 65793),
  (nat_lit 65808), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69648), (nat_lit
  69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 131329), (nat_lit 131344),
  (nat_lit 135169), (nat_lit 135184), (nat_lit 1048593), (nat_lit 1048833), (nat_lit 1048849),
  (nat_lit 1049089), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052928), (nat_lit 1052929),
  (nat_lit 1052944), (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113),
  (nat_lit 1114128), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304),
  (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097169),
  (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704),
  (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 56 with the total power of the variables off the face, packed. -/
def tE56 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 273) (nat_lit 0) .leaf)
  (nat_lit 529) (nat_lit 0) .leaf) (nat_lit 4113) (nat_lit 0) (.node .leaf (nat_lit 4353) (nat_lit
  0) .leaf)) (nat_lit 4368) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4369) (nat_lit 0)
  .leaf) (nat_lit 4609) (nat_lit 0) .leaf) (nat_lit 4624) (nat_lit 0) (.node .leaf (nat_lit 8209)
  (nat_lit 0) .leaf))) (nat_lit 8449) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 8464)
  (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf
  (nat_lit 66049) (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit
  69633) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0)
  .leaf)))) (nat_lit 69904) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 73729)
  (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) (.node .leaf
  (nat_lit 131344) (nat_lit 0) .leaf)) (nat_lit 135169) (nat_lit 0) (.node (.node .leaf (nat_lit
  135184) (nat_lit 0) .leaf) (nat_lit 1048593) (nat_lit 0) (.node .leaf (nat_lit 1048833) (nat_lit
  0) .leaf))) (nat_lit 1048849) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1049089)
  (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) (.node
  .leaf (nat_lit 1052928) (nat_lit 0) .leaf)) (nat_lit 1052929) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) (.node .leaf (nat_lit
  1056784) (nat_lit 0) .leaf))))) (nat_lit 1057024) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit
  1114368) (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf)) (nat_lit 1114384)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0)
  .leaf))) (nat_lit 1118464) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1122304)
  (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node
  .leaf (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit 1183744) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2097169) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node .leaf (nat_lit
  2101264) (nat_lit 0) .leaf)))) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit
  2162944) (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf)) (nat_lit 16777233)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit 16777488)
  (nat_lit 0) (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf))) (nat_lit 16777729) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 16777744) (nat_lit 0) .leaf) (nat_lit 16781313)
  (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781329) (nat_lit 0)
  .leaf)) (nat_lit 16781568) (nat_lit 0) (.node (.node .leaf (nat_lit 16781569) (nat_lit 0) .leaf)
  (nat_lit 16781584) (nat_lit 0) (.node .leaf (nat_lit 16781824) (nat_lit 0) .leaf)))))) (nat_lit
  16785409) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16785424)
  (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) (.node
  .leaf (nat_lit 16842768) (nat_lit 0) .leaf)) (nat_lit 16843008) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit
  16843264) (nat_lit 0) (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf))) (nat_lit 16846849)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit
  16847104) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) (.node .leaf (nat_lit 16908289)
  (nat_lit 0) .leaf)) (nat_lit 16908304) (nat_lit 0) (.node (.node .leaf (nat_lit 16908544)
  (nat_lit 0) .leaf) (nat_lit 16912384) (nat_lit 0) (.node .leaf (nat_lit 17825793) (nat_lit 0)
  .leaf)))) (nat_lit 17825808) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  17825809) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit
  0) (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf)) (nat_lit 17826304) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf
  (nat_lit 17829904) (nat_lit 0) .leaf))) (nat_lit 17830144) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) .leaf)
  (nat_lit 17891329) (nat_lit 0) (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf)) (nat_lit
  17891584) (nat_lit 0) (.node (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit
  17956864) (nat_lit 0) (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf))))) (nat_lit 18874384)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 18874624) (nat_lit 0)
  .leaf) (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) (.node .leaf
  (nat_lit 33554433) (nat_lit 0) .leaf)) (nat_lit 33554448) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit 33554689)
  (nat_lit 0) (.node .leaf (nat_lit 33554704) (nat_lit 0) .leaf))) (nat_lit 33554944) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529)
  (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0) (.node .leaf (nat_lit 33558784) (nat_lit 0)
  .leaf)) (nat_lit 33562624) (nat_lit 0) (.node (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf)
  (nat_lit 33619969) (nat_lit 0) (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf)))) (nat_lit
  33620224) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33624064) (nat_lit 0)
  .leaf) (nat_lit 33685504) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) (.node .leaf
  (nat_lit 34603009) (nat_lit 0) .leaf)) (nat_lit 34603024) (nat_lit 0) (.node (.node .leaf
  (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit 34607104) (nat_lit 0) (.node .leaf (nat_lit
  34668544) (nat_lit 0) .leaf))) (nat_lit 35651584) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664)
  (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0)
  (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node
  .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E56 : List (List ℕ) := (keysK tE56).map (digsK 7)
/-- The rows of the class 56, with the losses. -/
def U56 : List (List ℤ) := [[-2, -2, 0, 0, -1, 0, 4], [-1, 0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 0,
  1], [0, 0, 1, 1, 0, 1,
  -1, 1], [0, 1, 1, 0, 1, 0, -1, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1, 1, 0, 0, 0, 1, -1, 1], [1, 1,
  0, 1, 1, 1, -2, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2,
  1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0,
  0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0,
  0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 56. -/
def S56 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 0, 1], [1,
  0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 3, 0, 1],
  [1, 0, 0, 3, 0, 0, 1], [1, 0, 3, 0, 0, 0, 1], [1, 3, 0, 0, 0, 0, 1]]), ([1, 0, 0, 1, 1, 0, -1,
  1], [[0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 3, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 0, 3, 1, 0, 0, 1], [0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 1, 0, 0, 1]]),
  ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 3, 0, 1], [0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 2,
  1], [0, 0, 1, 0, 3, 0, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 0, 3, 0,
  1]]), ([0, -1, 0, 0, 0, 0, 1], [[0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 3, 0, 0,
  1], [0, 1, 2, 0, 1, 0, 1], [0, 1, 2, 1, 0, 0, 1], [1, 1, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 2, 1],
  [1, 1, 0, 0, 2, 0, 1], [1, 1, 0, 2, 0, 0, 1], [1, 1, 2, 0, 0, 0, 1]]), ([-2, -2, 0, 0, -1, 0,
  4], [[0, 1, 0, 0, 2, 0, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 1, 6, 0, 2],
  [0, 1, 1, 0, 2, 0, 1], [0, 1, 1, 0, 6, 0, 2], [1, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 2, 1, 1], [1,
  0, 0, 1, 2, 0, 1], [1, 0, 0, 1, 6, 0, 2], [1, 0, 1, 0, 2, 0, 1], [1, 0, 1, 0, 6, 0, 2]]), ([1,
  1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 2, 0, 0, 1], [0,
  0, 0, 2, 0, 2, 1], [0, 0, 1, 1, 0, 0, 1], [0, 0, 1, 1, 0, 2, 1], [1, 0, 0, 0, 1, 0, 1], [1, 0,
  0, 0, 1, 2, 1], [1, 0, 0, 1, 0, 0, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 1, 0, 0, 0, 1], [1, 0, 1,
  0, 0, 2, 1]]), ([0, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 3, 1, 0, 1], [0, 0, 1, 3, 0, 0, 1], [1, 0,
  0, 2, 1, 0, 1], [1, 0, 1, 2, 0, 0, 1]]), ([1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 1, 1, 1], [0,
  0, 1, 0, 2, 0, 1], [0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 2, 0, 0, 1], [0, 0, 2, 0, 1, 1, 1], [0, 0,
  2, 0, 2, 0, 1], [0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 2, 0, 0, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1,
  1, 0, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1], [1, 0, 2, 1, 0, 0, 1]]), ([1, 1, 1,
  1, 1, 1, -3, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 2, 0, 1], [0, 0, 0, 2, 1, 0, 1], [0, 1, 0,
  0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 2, 0, 0, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 1,
  0, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1], [1, 1, 0, 0, 0,
  1, 1], [1, 1, 0, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0, 1]]), ([0, 0, 1, 1, 0, 1, -1, 1], [[0, 1, 0, 1,
  1, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 2, 2, 0, 1], [0, 0, 1,
  0, 2, 1, 1], [0, 0, 1, 1, 1, 0, 1]]), ([1, 1, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0,
  1, 2, 0, 1, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 1, 0, 2, 0, 1, 1], [0, 1, 0, 2, 1, 0, 1], [0,
  1, 1, 2, 0, 0, 1]])]
theorem ok56 : FacetFamily.Ok 6 (A56.map fun a => (a, 1)) U56 ![28, 28, 42, 42, 41, 43] 60 4 S56 :=
  by decide +kernel
/-- The facet family of the class 56. -/
noncomputable def F56 : FacetFamily 6 := FacetFamily.ofCheck (A56.map fun a => (a, 1)) U56 _ _ 4
  S56 ok56
/-- The packed raises of the exponents. -/
def As56 : List ℕ := [(nat_lit 80575378132796769894400), (nat_lit 80870526338215811616768),
  (nat_lit
  80298676971687101071360), (nat_lit 75871458393996523475202), (nat_lit 5035961150951844286482),
  (nat_lit 80593825177106142793728), (nat_lit 76166606599415565197570), (nat_lit
  5331109356370886008850), (nat_lit 80317124015996473970688), (nat_lit 75889905438305896374530),
  (nat_lit 5054408195261217185810), (nat_lit 75854164570263484694785), (nat_lit
  5018667327218805506065), (nat_lit 76149312775682526417153), (nat_lit 5313815532637847228433),
  (nat_lit 75577463409153815871745), (nat_lit 4741966166109136683025), (nat_lit
  75872611614572857594113), (nat_lit 5037114371528178405393), (nat_lit 75595910453463188771073),
  (nat_lit 4760413210418509582353), (nat_lit 75855317790839818813696), (nat_lit
  5019820547795139624976), (nat_lit 75578616629730149990656), (nat_lit 4743119386685470801936),
  (nat_lit 80280302267550834622464), (nat_lit 75853083689860257026306), (nat_lit
  80575450472969876344832), (nat_lit 76148231895279298748674), (nat_lit 4740885285705909014546),
  (nat_lit 80298749311860207521792), (nat_lit 313666708015331418388), (nat_lit
  75871530734169629925634), (nat_lit 5036033491124950736914), (nat_lit 608814913434373140756),
  (nat_lit 4759332330015281913874), (nat_lit 332113752324704317716), (nat_lit
  75559088705017549422849), (nat_lit 4723591461972870234129), (nat_lit 296372884282292637971),
  (nat_lit 75854236910436591145217), (nat_lit 5018739667391911956497), (nat_lit
  591521089701334360339), (nat_lit 19671723172623814931), (nat_lit 75577535749326922322177),
  (nat_lit 4742038506282243133457), (nat_lit 314819928591665537299), (nat_lit
  38118767481996714259), (nat_lit 75560241925593883541760), (nat_lit 4724744682549204353040),
  (nat_lit 297526104858626756882), (nat_lit 20824943748957933842), (nat_lit
  80280374607723941072896), (nat_lit 75853156030033363476738), (nat_lit 4740957625879015464978),
  (nat_lit 313739048188437868820), (nat_lit 75559161045190655873281), (nat_lit
  4723663802145976684561), (nat_lit 296445224455399088403), (nat_lit 19744063345730265363)]
/-- The packed raises of all exponents. -/
def Es56 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 80575378132796769894400)), ((nat_lit 0),
  (nat_lit
  80870526338215811616768)), ((nat_lit 0), (nat_lit 80298676971687101071360)), ((nat_lit 0),
  (nat_lit 75871458393996523475202)), ((nat_lit 0), (nat_lit 5035961150951844286482)), ((nat_lit
  0), (nat_lit 80593825177106142793728)), ((nat_lit 0), (nat_lit 76166606599415565197570)),
  ((nat_lit 0), (nat_lit 5331109356370886008850)), ((nat_lit 0), (nat_lit
  80317124015996473970688)), ((nat_lit 0), (nat_lit 75889905438305896374530)), ((nat_lit 0),
  (nat_lit 5054408195261217185810)), ((nat_lit 0), (nat_lit 75854164570263484694785)), ((nat_lit
  0), (nat_lit 5018667327218805506065)), ((nat_lit 0), (nat_lit 76149312775682526417153)),
  ((nat_lit 0), (nat_lit 5313815532637847228433)), ((nat_lit 0), (nat_lit
  75577463409153815871745)), ((nat_lit 0), (nat_lit 4741966166109136683025)), ((nat_lit 0),
  (nat_lit 75872611614572857594113)), ((nat_lit 0), (nat_lit 5037114371528178405393)), ((nat_lit
  0), (nat_lit 75595910453463188771073)), ((nat_lit 0), (nat_lit 4760413210418509582353)),
  ((nat_lit 0), (nat_lit 75855317790839818813696)), ((nat_lit 0), (nat_lit
  5019820547795139624976)), ((nat_lit 0), (nat_lit 75578616629730149990656)), ((nat_lit 0),
  (nat_lit 4743119386685470801936)), ((nat_lit 0), (nat_lit 80280302267550834622464)), ((nat_lit
  0), (nat_lit 75853083689860257026306)), ((nat_lit 0), (nat_lit 80575450472969876344832)),
  ((nat_lit 0), (nat_lit 76148231895279298748674)), ((nat_lit 0), (nat_lit
  4740885285705909014546)), ((nat_lit 0), (nat_lit 80298749311860207521792)), ((nat_lit 0),
  (nat_lit 313666708015331418388)), ((nat_lit 0), (nat_lit 75871530734169629925634)), ((nat_lit
  0), (nat_lit 5036033491124950736914)), ((nat_lit 0), (nat_lit 608814913434373140756)), ((nat_lit
  0), (nat_lit 4759332330015281913874)), ((nat_lit 0), (nat_lit 332113752324704317716)), ((nat_lit
  0), (nat_lit 75559088705017549422849)), ((nat_lit 0), (nat_lit 4723591461972870234129)),
  ((nat_lit 0), (nat_lit 296372884282292637971)), ((nat_lit 0), (nat_lit
  75854236910436591145217)), ((nat_lit 0), (nat_lit 5018739667391911956497)), ((nat_lit 0),
  (nat_lit 591521089701334360339)), ((nat_lit 0), (nat_lit 19671723172623814931)), ((nat_lit 0),
  (nat_lit 75577535749326922322177)), ((nat_lit 0), (nat_lit 4742038506282243133457)), ((nat_lit
  0), (nat_lit 314819928591665537299)), ((nat_lit 0), (nat_lit 38118767481996714259)), ((nat_lit
  0), (nat_lit 75560241925593883541760)), ((nat_lit 0), (nat_lit 4724744682549204353040)),
  ((nat_lit 0), (nat_lit 297526104858626756882)), ((nat_lit 0), (nat_lit 20824943748957933842)),
  ((nat_lit 0), (nat_lit 80280374607723941072896)), ((nat_lit 0), (nat_lit
  75853156030033363476738)), ((nat_lit 0), (nat_lit 4740957625879015464978)), ((nat_lit 0),
  (nat_lit 313739048188437868820)), ((nat_lit 0), (nat_lit 75559161045190655873281)), ((nat_lit
  0), (nat_lit 4723663802145976684561)), ((nat_lit 0), (nat_lit 296445224455399088403)), ((nat_lit
  0), (nat_lit 19744063345730265363)), ((nat_lit 16777216), (nat_lit 80280230227617703329792)),
  ((nat_lit 16777216), (nat_lit 75853011649927125733634)), ((nat_lit 16777216), (nat_lit
  5017514406882446544914)), ((nat_lit 16777216), (nat_lit 80575378433036745052160)), ((nat_lit
  16777216), (nat_lit 76148159855346167456002)), ((nat_lit 16777216), (nat_lit
  5312662612301488267282)), ((nat_lit 16777216), (nat_lit 75576310488817456910594)), ((nat_lit
  16777216), (nat_lit 4740813245772777721874)), ((nat_lit 16777216), (nat_lit
  80298677271927076229120)), ((nat_lit 16777216), (nat_lit 313594668082200125716)), ((nat_lit
  16777216), (nat_lit 75871458694236498632962)), ((nat_lit 16777216), (nat_lit
  5035961451191819444242)), ((nat_lit 16777216), (nat_lit 608742873501241848084)), ((nat_lit
  16777216), (nat_lit 75594757533126829809922)), ((nat_lit 16777216), (nat_lit
  4759260290082150621202)), ((nat_lit 16777216), (nat_lit 332041712391573025044)), ((nat_lit
  16777216), (nat_lit 75559016665084418130177)), ((nat_lit 16777216), (nat_lit
  4723519422039738941457)), ((nat_lit 16777216), (nat_lit 296300844349161345299)), ((nat_lit
  16777216), (nat_lit 75854164870503459852545)), ((nat_lit 16777216), (nat_lit
  5018667627458780663825)), ((nat_lit 16777216), (nat_lit 591449049768203067667)), ((nat_lit
  16777216), (nat_lit 19599683239492522259)), ((nat_lit 16777216), (nat_lit
  75577463709393791029505)), ((nat_lit 16777216), (nat_lit 4741966466349111840785)), ((nat_lit
  16777216), (nat_lit 314747888658534244627)), ((nat_lit 16777216), (nat_lit
  38046727548865421587)), ((nat_lit 16777216), (nat_lit 75560169885660752249088)), ((nat_lit
  16777216), (nat_lit 4724672642616073060368)), ((nat_lit 16777216), (nat_lit
  297454064925495464210)), ((nat_lit 16777216), (nat_lit 20752903815826641170)), ((nat_lit
  16777216), (nat_lit 75557935784681190461698)), ((nat_lit 16777216), (nat_lit
  4722438541636511272978)), ((nat_lit 16777216), (nat_lit 80280302567790809780224)), ((nat_lit
  16777216), (nat_lit 295219963945933676820)), ((nat_lit 16777216), (nat_lit
  75853083990100232184066)), ((nat_lit 16777216), (nat_lit 5017586747055552995346)), ((nat_lit
  16777216), (nat_lit 590368169364975399188)), ((nat_lit 16777216), (nat_lit
  18518802836264853780)), ((nat_lit 16777216), (nat_lit 75576382828990563361026)), ((nat_lit
  16777216), (nat_lit 4740885585945884172306)), ((nat_lit 16777216), (nat_lit
  313667008255306576148)), ((nat_lit 16777216), (nat_lit 36965847145637753108)), ((nat_lit
  16777216), (nat_lit 1224979103226073363)), ((nat_lit 16777216), (nat_lit
  75559089005257524580609)), ((nat_lit 16777216), (nat_lit 4723591762212845391889)), ((nat_lit
  16777216), (nat_lit 296373184522267795731)), ((nat_lit 16777216), (nat_lit
  19672023412598972691)), ((nat_lit 16777216), (nat_lit 2378199679560192274)), ((nat_lit
  16777216), (nat_lit 75558008124854296912130)), ((nat_lit 16777216), (nat_lit
  4722510881809617723410)), ((nat_lit 16777216), (nat_lit 295292304119040127252)), ((nat_lit
  16777216), (nat_lit 18591143009371304212)), ((nat_lit 16777216), (nat_lit 1297319276332523795)),
  ((nat_lit 33554432), (nat_lit 75557863744748059169026)), ((nat_lit 33554432), (nat_lit
  4722366501703379980306)), ((nat_lit 33554432), (nat_lit 80280230527857678487552)), ((nat_lit
  33554432), (nat_lit 295147924012802384148)), ((nat_lit 33554432), (nat_lit
  75853011950167100891394)), ((nat_lit 33554432), (nat_lit 5017514707122421702674)), ((nat_lit
  33554432), (nat_lit 590296129431844106516)), ((nat_lit 33554432), (nat_lit
  18446762903133561108)), ((nat_lit 33554432), (nat_lit 75576310789057432068354)), ((nat_lit
  33554432), (nat_lit 4740813546012752879634)), ((nat_lit 33554432), (nat_lit
  313594968322175283476)), ((nat_lit 33554432), (nat_lit 36893807212506460436)), ((nat_lit
  33554432), (nat_lit 1152939170094780691)), ((nat_lit 33554432), (nat_lit
  75559016965324393287937)), ((nat_lit 33554432), (nat_lit 4723519722279714099217)), ((nat_lit
  33554432), (nat_lit 296301144589136503059)), ((nat_lit 33554432), (nat_lit
  19599983479467680019)), ((nat_lit 33554432), (nat_lit 2306159746428899602)), ((nat_lit
  33554432), (nat_lit 72058766867112212)), ((nat_lit 33554432), (nat_lit
  75557936084921165619458)), ((nat_lit 33554432), (nat_lit 4722438841876486430738)), ((nat_lit
  33554432), (nat_lit 295220264185908834580)), ((nat_lit 33554432), (nat_lit
  18519103076240011540)), ((nat_lit 33554432), (nat_lit 1225279343201231123)), ((nat_lit
  33554432), (nat_lit 144398939973562644)), ((nat_lit 50331648), (nat_lit 18833735819540)),
  ((nat_lit 50331648), (nat_lit 75557864044988034326786)), ((nat_lit 50331648), (nat_lit
  4722366801943355138066)), ((nat_lit 50331648), (nat_lit 295148224252777541908)), ((nat_lit
  50331648), (nat_lit 18447063143108718868)), ((nat_lit 50331648), (nat_lit 1153239410069938451)),
  ((nat_lit 50331648), (nat_lit 72359006842269972)), ((nat_lit 67108864), (nat_lit
  319073710977300))]
/-- The packed raises of the exponents of numerators. -/
def Et56 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 80280230227617703329792)), ((nat_lit
  16777216), (nat_lit
  75853011649927125733634)), ((nat_lit 16777216), (nat_lit 5017514406882446544914)), ((nat_lit
  16777216), (nat_lit 80575378433036745052160)), ((nat_lit 16777216), (nat_lit
  76148159855346167456002)), ((nat_lit 16777216), (nat_lit 5312662612301488267282)), ((nat_lit
  16777216), (nat_lit 75576310488817456910594)), ((nat_lit 16777216), (nat_lit
  4740813245772777721874)), ((nat_lit 16777216), (nat_lit 80298677271927076229120)), ((nat_lit
  16777216), (nat_lit 313594668082200125716)), ((nat_lit 16777216), (nat_lit
  75871458694236498632962)), ((nat_lit 16777216), (nat_lit 5035961451191819444242)), ((nat_lit
  16777216), (nat_lit 608742873501241848084)), ((nat_lit 16777216), (nat_lit
  75594757533126829809922)), ((nat_lit 16777216), (nat_lit 4759260290082150621202)), ((nat_lit
  16777216), (nat_lit 332041712391573025044)), ((nat_lit 16777216), (nat_lit
  75559016665084418130177)), ((nat_lit 16777216), (nat_lit 4723519422039738941457)), ((nat_lit
  16777216), (nat_lit 296300844349161345299)), ((nat_lit 16777216), (nat_lit
  75854164870503459852545)), ((nat_lit 16777216), (nat_lit 5018667627458780663825)), ((nat_lit
  16777216), (nat_lit 591449049768203067667)), ((nat_lit 16777216), (nat_lit
  19599683239492522259)), ((nat_lit 16777216), (nat_lit 75577463709393791029505)), ((nat_lit
  16777216), (nat_lit 4741966466349111840785)), ((nat_lit 16777216), (nat_lit
  314747888658534244627)), ((nat_lit 16777216), (nat_lit 38046727548865421587)), ((nat_lit
  16777216), (nat_lit 75560169885660752249088)), ((nat_lit 16777216), (nat_lit
  4724672642616073060368)), ((nat_lit 16777216), (nat_lit 297454064925495464210)), ((nat_lit
  16777216), (nat_lit 20752903815826641170)), ((nat_lit 16777216), (nat_lit
  75557935784681190461698)), ((nat_lit 16777216), (nat_lit 4722438541636511272978)), ((nat_lit
  16777216), (nat_lit 80280302567790809780224)), ((nat_lit 16777216), (nat_lit
  295219963945933676820)), ((nat_lit 16777216), (nat_lit 75853083990100232184066)), ((nat_lit
  16777216), (nat_lit 5017586747055552995346)), ((nat_lit 16777216), (nat_lit
  590368169364975399188)), ((nat_lit 16777216), (nat_lit 18518802836264853780)), ((nat_lit
  16777216), (nat_lit 75576382828990563361026)), ((nat_lit 16777216), (nat_lit
  4740885585945884172306)), ((nat_lit 16777216), (nat_lit 313667008255306576148)), ((nat_lit
  16777216), (nat_lit 36965847145637753108)), ((nat_lit 16777216), (nat_lit 1224979103226073363)),
  ((nat_lit 16777216), (nat_lit 75559089005257524580609)), ((nat_lit 16777216), (nat_lit
  4723591762212845391889)), ((nat_lit 16777216), (nat_lit 296373184522267795731)), ((nat_lit
  16777216), (nat_lit 19672023412598972691)), ((nat_lit 16777216), (nat_lit 2378199679560192274)),
  ((nat_lit 16777216), (nat_lit 75558008124854296912130)), ((nat_lit 16777216), (nat_lit
  4722510881809617723410)), ((nat_lit 16777216), (nat_lit 295292304119040127252)), ((nat_lit
  16777216), (nat_lit 18591143009371304212)), ((nat_lit 16777216), (nat_lit 1297319276332523795)),
  ((nat_lit 33554432), (nat_lit 75557863744748059169026)), ((nat_lit 33554432), (nat_lit
  4722366501703379980306)), ((nat_lit 33554432), (nat_lit 80280230527857678487552)), ((nat_lit
  33554432), (nat_lit 295147924012802384148)), ((nat_lit 33554432), (nat_lit
  75853011950167100891394)), ((nat_lit 33554432), (nat_lit 5017514707122421702674)), ((nat_lit
  33554432), (nat_lit 590296129431844106516)), ((nat_lit 33554432), (nat_lit
  18446762903133561108)), ((nat_lit 33554432), (nat_lit 75576310789057432068354)), ((nat_lit
  33554432), (nat_lit 4740813546012752879634)), ((nat_lit 33554432), (nat_lit
  313594968322175283476)), ((nat_lit 33554432), (nat_lit 36893807212506460436)), ((nat_lit
  33554432), (nat_lit 1152939170094780691)), ((nat_lit 33554432), (nat_lit
  75559016965324393287937)), ((nat_lit 33554432), (nat_lit 4723519722279714099217)), ((nat_lit
  33554432), (nat_lit 296301144589136503059)), ((nat_lit 33554432), (nat_lit
  19599983479467680019)), ((nat_lit 33554432), (nat_lit 2306159746428899602)), ((nat_lit
  33554432), (nat_lit 72058766867112212)), ((nat_lit 33554432), (nat_lit
  75557936084921165619458)), ((nat_lit 33554432), (nat_lit 4722438841876486430738)), ((nat_lit
  33554432), (nat_lit 295220264185908834580)), ((nat_lit 33554432), (nat_lit
  18519103076240011540)), ((nat_lit 33554432), (nat_lit 1225279343201231123)), ((nat_lit
  33554432), (nat_lit 144398939973562644)), ((nat_lit 50331648), (nat_lit 18833735819540)),
  ((nat_lit 50331648), (nat_lit 75557864044988034326786)), ((nat_lit 50331648), (nat_lit
  4722366801943355138066)), ((nat_lit 50331648), (nat_lit 295148224252777541908)), ((nat_lit
  50331648), (nat_lit 18447063143108718868)), ((nat_lit 50331648), (nat_lit 1153239410069938451)),
  ((nat_lit 50331648), (nat_lit 72359006842269972)), ((nat_lit 67108864), (nat_lit
  319073710977300))]
/-- The rows as pairs of natural numbers. -/
def V56 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 2), (nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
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
def C56 : Cols := ⟨[(nat_lit 1569275433846670189599148415457052050126981435596000459774), (nat_lit
  1532495540865887498559406682285755285010188801779171326), (nat_lit
  1496577676625484789300228404146393459035133576216576), (nat_lit
  1461501635971103977858819069890703058003216564224), (nat_lit
  1427246332907018267305191802174367439677030399), (nat_lit
  1392436774669743629218337590976204771426304), (nat_lit
  5440527588062689839671747330012710175748), (nat_lit 1330527338889299954891005307650048000)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 75557864026154298507246), (nat_lit 4722366783109619318526), (nat_lit
  295148205419041722368), (nat_lit 18447044309372899328), (nat_lit 1153220576334118911), (nat_lit
  72340173106450432), (nat_lit 0), (nat_lit 300239975157760)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881886189653740), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
