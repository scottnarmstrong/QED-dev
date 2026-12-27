/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 58 to 58 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 58: 6 lines -/

/-- The exponents of the class 58. -/
noncomputable def A58 : List (List ℕ) := [(nat_lit 273), (nat_lit 529), (nat_lit 4113), (nat_lit
  4353), (nat_lit 4368), (nat_lit 4369),
  (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449), (nat_lit 8464), (nat_lit 65553),
  (nat_lit 65808), (nat_lit 65809), (nat_lit 66064), (nat_lit 69633), (nat_lit 69649), (nat_lit
  69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73984),
  (nat_lit 131089), (nat_lit 131344), (nat_lit 135169), (nat_lit 135424), (nat_lit 1048593),
  (nat_lit 1048833), (nat_lit 1048849), (nat_lit 1049089), (nat_lit 1052688), (nat_lit 1052689),
  (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1053184), (nat_lit 1056784),
  (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114368),
  (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118209),
  (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664),
  (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264),
  (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit
  2166784)].map (digsK 6)
/-- The exponents of the class 58 with the total power of the variables off the face, packed. -/
def tE58 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 273) (nat_lit 0) .leaf)
  (nat_lit 529) (nat_lit 0) .leaf) (nat_lit 4113) (nat_lit 0) (.node .leaf (nat_lit 4353) (nat_lit
  0) .leaf)) (nat_lit 4368) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 4369) (nat_lit 0)
  .leaf) (nat_lit 4609) (nat_lit 0) .leaf) (nat_lit 4624) (nat_lit 0) (.node .leaf (nat_lit 8209)
  (nat_lit 0) .leaf))) (nat_lit 8449) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 8464)
  (nat_lit 0) .leaf) (nat_lit 65553) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf
  (nat_lit 65809) (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit
  69633) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0)
  .leaf)))) (nat_lit 69889) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 69904)
  (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node .leaf
  (nat_lit 73984) (nat_lit 0) .leaf)) (nat_lit 131089) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135424)
  (nat_lit 0) (.node .leaf (nat_lit 1048593) (nat_lit 0) .leaf))) (nat_lit 1048833) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1049089)
  (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) (.node .leaf (nat_lit 1052689) (nat_lit 0)
  .leaf)) (nat_lit 1052928) (nat_lit 0) (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf)
  (nat_lit 1052944) (nat_lit 0) (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf))))) (nat_lit
  1056784) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1057024) (nat_lit
  0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) (.node .leaf
  (nat_lit 1114129) (nat_lit 0) .leaf)) (nat_lit 1114368) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1114624)
  (nat_lit 0) (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf))) (nat_lit 1118209) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464)
  (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) (.node .leaf (nat_lit 1179649) (nat_lit 0)
  .leaf)) (nat_lit 1179664) (nat_lit 0) (.node (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)
  (nat_lit 1183744) (nat_lit 0) (.node .leaf (nat_lit 2097169) (nat_lit 0) .leaf)))) (nat_lit
  2097409) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2101264) (nat_lit 0)
  .leaf) (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit
  2162704) (nat_lit 0) .leaf)) (nat_lit 2162944) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf) (nat_lit 16777233) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0)
  (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf))) (nat_lit 16777489) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit 16777744) (nat_lit 0)
  .leaf) (nat_lit 16781313) (nat_lit 0) (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf))
  (nat_lit 16781329) (nat_lit 0) (.node (.node .leaf (nat_lit 16781568) (nat_lit 0) .leaf)
  (nat_lit 16781569) (nat_lit 0) (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf)))))) (nat_lit
  16781824) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16785409)
  (nat_lit 0) .leaf) (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node
  .leaf (nat_lit 16842753) (nat_lit 0) .leaf)) (nat_lit 16842768) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) .leaf) (nat_lit
  16843009) (nat_lit 0) (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf))) (nat_lit 16843264)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit
  16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) (.node .leaf (nat_lit 16847104)
  (nat_lit 0) .leaf)) (nat_lit 16850944) (nat_lit 0) (.node (.node .leaf (nat_lit 16908289)
  (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) (.node .leaf (nat_lit 16908544) (nat_lit 0)
  .leaf)))) (nat_lit 16912384) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  17825793) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809) (nat_lit
  0) (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf)) (nat_lit 17826049) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) .leaf)
  (nat_lit 17829888) (nat_lit 0) (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf))) (nat_lit
  17829904) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf)
  (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node .leaf (nat_lit
  17891329) (nat_lit 0) .leaf)) (nat_lit 17891344) (nat_lit 0) (.node (.node .leaf (nat_lit
  17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node .leaf (nat_lit 17956864)
  (nat_lit 0) .leaf))))) (nat_lit 18874369) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 18874384) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit
  18878464) (nat_lit 0) (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf)) (nat_lit 33554433)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33554448) (nat_lit 0) .leaf) (nat_lit 33554449)
  (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit 33554689) (nat_lit 0)
  .leaf))) (nat_lit 33554704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 33554944)
  (nat_lit 0) .leaf) (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node
  .leaf (nat_lit 33558544) (nat_lit 0) .leaf)) (nat_lit 33558784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33562624) (nat_lit 0) .leaf) (nat_lit 33619968) (nat_lit 0) (.node .leaf (nat_lit
  33619969) (nat_lit 0) .leaf)))) (nat_lit 33619984) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 33620224) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit 0) .leaf)
  (nat_lit 33685504) (nat_lit 0) (.node .leaf (nat_lit 34603008) (nat_lit 0) .leaf)) (nat_lit
  34603009) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit
  34603264) (nat_lit 0) .leaf) (nat_lit 34607104) (nat_lit 0) (.node .leaf (nat_lit 34668544)
  (nat_lit 0) .leaf))) (nat_lit 35651584) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  50331648) (nat_lit 0) .leaf) (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit
  0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node
  (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf
  (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E58 : List (List ℕ) := (keysK tE58).map (digsK 7)
/-- The rows of the class 58, with the losses. -/
def U58 : List (List ℤ) := [[-1, 0, 0, 0, 0, 0, 1], [0, -1, 0, 0, 0, 0, 1], [0, 1, 0, 1, 0, 1, -1,
  1], [0, 1, 1, 0, 1, 0,
  -1, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1, 0, 1, 0, 0, 1, -1, 1], [1, 1, 0, 0, 1, 1, -1, 1], [1, 1,
  0, 1, 1, 1, -2, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2,
  1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0,
  0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0,
  0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 58. -/
def S58 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 0, 1], [1,
  0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 3, 0, 1],
  [1, 0, 0, 3, 0, 0, 1], [1, 0, 3, 0, 0, 0, 1], [1, 3, 0, 0, 0, 0, 1]]), ([1, 0, 0, 1, 1, 0, -1,
  1], [[0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 3, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 0, 3, 1, 0, 0, 1], [0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 1, 0, 0, 1]]),
  ([1, 1, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 3, 1, 0,
  1], [0, 0, 2, 1, 0, 1, 1], [0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 3, 0, 0, 1], [0, 1, 2, 1, 0, 0,
  1]]), ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 3, 0, 1], [0, 0, 1, 0, 1,
  0, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 3, 0, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 2,
  1], [0, 1, 0, 0, 3, 0, 1], [0, 1, 0, 1, 1, 0, 2]]), ([0, -1, 0, 0, 0, 0, 1], [[0, 1, 0, 1, 0, 2,
  1], [0, 1, 2, 0, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 2, 1], [1, 1, 0, 0, 2, 0, 1],
  [1, 1, 0, 2, 0, 0, 1], [1, 1, 2, 0, 0, 0, 1]]), ([1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 1, 1,
  1], [0, 0, 1, 0, 2, 0, 1], [0, 0, 2, 0, 1, 1, 1], [0, 0, 2, 0, 2, 0, 1], [0, 0, 2, 1, 1, 0, 1],
  [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 1, 0, 0, 1], [1, 0, 2, 0, 0, 1, 1], [1,
  0, 2, 0, 1, 0, 1], [1, 0, 2, 1, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 2, 1],
  [0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 2, 1], [1,
  0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1]]), ([0,
  1, 0, 1, 0, 1, -1, 1], [[0, 0, 1, 0, 2, 1, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 1, 1], [1,
  0, 0, 1, 2, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 2, 1, 1],
  [0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 2, 2, 0, 1], [0, 0, 0, 3, 1, 1, 2], [0, 0, 1, 1, 1, 0, 1], [0,
  0, 1, 1, 2, 0, 1], [0, 0, 1, 2, 1, 1, 2], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1,
  0, 1, 2, 0, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0,
  1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 2, 0, 0, 1], [0, 1, 1, 1, 0, 0, 1], [1, 0,
  0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 2, 0, 0, 1], [1, 0, 1, 1, 0, 0, 1], [1, 1, 0,
  0, 0, 1, 1], [1, 1, 0, 0, 1, 0, 1], [1, 1, 0, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0, 1]]), ([0, 1, 1,
  0, 1, 0, -1, 1], [[0, 0, 1, 2, 0, 1, 1], [1, 0, 0, 2, 1, 0, 1], [1, 0, 1, 2, 0, 0, 1]]), ([1, 1,
  1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 0, 2, 0, 1, 1], [0, 1,
  0, 2, 1, 0, 1], [0, 1, 1, 2, 0, 0, 1]]), ([1, 0, 1, 0, 0, 1, -1, 1], [])]
theorem ok58 : FacetFamily.Ok 6 (A58.map fun a => (a, 1)) U58 ![30, 30, 44, 44, 44, 44] 63 4 S58 :=
  by decide +kernel
/-- The facet family of the class 58. -/
noncomputable def F58 : FacetFamily 6 := FacetFamily.ofCheck (A58.map fun a => (a, 1)) U58 _ _ 4
  S58 ok58
/-- The packed raises of the exponents. -/
def As58 : List ℕ := [(nat_lit 80575378132796770881536), (nat_lit 80870526338215813586944),
  (nat_lit
  80298676971687100088576), (nat_lit 75871458393996523536400), (nat_lit 5035961150951844221185),
  (nat_lit 80593825177106142793984), (nat_lit 76166606599415566241808), (nat_lit
  5331109356370886926593), (nat_lit 80317124015996472001024), (nat_lit 75889905438305895448848),
  (nat_lit 5054408195261216133633), (nat_lit 80281383147954078027776), (nat_lit
  5018667327218822160385), (nat_lit 80576531353373120733184), (nat_lit 5313815532637864865793),
  (nat_lit 75577463409153830682640), (nat_lit 80299830192263449940224), (nat_lit
  314747588418574815249), (nat_lit 75872611614572873388048), (nat_lit 5037114371528194072833),
  (nat_lit 609895793837617520657), (nat_lit 75595910453463202595088), (nat_lit
  333194632727946727697), (nat_lit 80282536368530427879424), (nat_lit 5019820547795172012033),
  (nat_lit 75578616629730180534288), (nat_lit 315900808994924666897), (nat_lit
  80280302267550835671296), (nat_lit 75853083689860259119120), (nat_lit 80575450472969878376704),
  (nat_lit 76148231895279301824528), (nat_lit 4740885285705909010945), (nat_lit
  80298749311860207583744), (nat_lit 313666708015332458769), (nat_lit 75871530734169631031568),
  (nat_lit 5036033491124951716353), (nat_lit 608814913434375164177), (nat_lit
  4759332330015280923393), (nat_lit 332113752324704371217), (nat_lit 75559088705017566265360),
  (nat_lit 4723591461972886950145), (nat_lit 80281455488127185522944), (nat_lit
  296372884282310397969), (nat_lit 75854236910436608970768), (nat_lit 5018739667391929655553),
  (nat_lit 591521089701353103377), (nat_lit 19671723172639605009), (nat_lit
  75577535749326938177808), (nat_lit 4742038506282258862593), (nat_lit 314819928591682310417),
  (nat_lit 38118767482011517457), (nat_lit 75560241925593916117008), (nat_lit
  4724744682549236801793), (nat_lit 297526104858660249617), (nat_lit 20824943748989456657),
  (nat_lit 80280374607723943166464), (nat_lit 75853156030033366614288), (nat_lit
  4740957625879016506113), (nat_lit 313739048188439953937), (nat_lit 75559161045190673760528),
  (nat_lit 4723663802145994445313), (nat_lit 296445224455417893137), (nat_lit
  19744063345747100177)]
/-- The packed raises of all exponents. -/
def Es58 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 80575378132796770881536)), ((nat_lit 0),
  (nat_lit
  80870526338215813586944)), ((nat_lit 0), (nat_lit 80298676971687100088576)), ((nat_lit 0),
  (nat_lit 75871458393996523536400)), ((nat_lit 0), (nat_lit 5035961150951844221185)), ((nat_lit
  0), (nat_lit 80593825177106142793984)), ((nat_lit 0), (nat_lit 76166606599415566241808)),
  ((nat_lit 0), (nat_lit 5331109356370886926593)), ((nat_lit 0), (nat_lit
  80317124015996472001024)), ((nat_lit 0), (nat_lit 75889905438305895448848)), ((nat_lit 0),
  (nat_lit 5054408195261216133633)), ((nat_lit 0), (nat_lit 80281383147954078027776)), ((nat_lit
  0), (nat_lit 5018667327218822160385)), ((nat_lit 0), (nat_lit 80576531353373120733184)),
  ((nat_lit 0), (nat_lit 5313815532637864865793)), ((nat_lit 0), (nat_lit
  75577463409153830682640)), ((nat_lit 0), (nat_lit 80299830192263449940224)), ((nat_lit 0),
  (nat_lit 314747588418574815249)), ((nat_lit 0), (nat_lit 75872611614572873388048)), ((nat_lit
  0), (nat_lit 5037114371528194072833)), ((nat_lit 0), (nat_lit 609895793837617520657)), ((nat_lit
  0), (nat_lit 75595910453463202595088)), ((nat_lit 0), (nat_lit 333194632727946727697)),
  ((nat_lit 0), (nat_lit 80282536368530427879424)), ((nat_lit 0), (nat_lit
  5019820547795172012033)), ((nat_lit 0), (nat_lit 75578616629730180534288)), ((nat_lit 0),
  (nat_lit 315900808994924666897)), ((nat_lit 0), (nat_lit 80280302267550835671296)), ((nat_lit
  0), (nat_lit 75853083689860259119120)), ((nat_lit 0), (nat_lit 80575450472969878376704)),
  ((nat_lit 0), (nat_lit 76148231895279301824528)), ((nat_lit 0), (nat_lit
  4740885285705909010945)), ((nat_lit 0), (nat_lit 80298749311860207583744)), ((nat_lit 0),
  (nat_lit 313666708015332458769)), ((nat_lit 0), (nat_lit 75871530734169631031568)), ((nat_lit
  0), (nat_lit 5036033491124951716353)), ((nat_lit 0), (nat_lit 608814913434375164177)), ((nat_lit
  0), (nat_lit 4759332330015280923393)), ((nat_lit 0), (nat_lit 332113752324704371217)), ((nat_lit
  0), (nat_lit 75559088705017566265360)), ((nat_lit 0), (nat_lit 4723591461972886950145)),
  ((nat_lit 0), (nat_lit 80281455488127185522944)), ((nat_lit 0), (nat_lit
  296372884282310397969)), ((nat_lit 0), (nat_lit 75854236910436608970768)), ((nat_lit 0),
  (nat_lit 5018739667391929655553)), ((nat_lit 0), (nat_lit 591521089701353103377)), ((nat_lit 0),
  (nat_lit 19671723172639605009)), ((nat_lit 0), (nat_lit 75577535749326938177808)), ((nat_lit 0),
  (nat_lit 4742038506282258862593)), ((nat_lit 0), (nat_lit 314819928591682310417)), ((nat_lit 0),
  (nat_lit 38118767482011517457)), ((nat_lit 0), (nat_lit 75560241925593916117008)), ((nat_lit 0),
  (nat_lit 4724744682549236801793)), ((nat_lit 0), (nat_lit 297526104858660249617)), ((nat_lit 0),
  (nat_lit 20824943748989456657)), ((nat_lit 0), (nat_lit 80280374607723943166464)), ((nat_lit 0),
  (nat_lit 75853156030033366614288)), ((nat_lit 0), (nat_lit 4740957625879016506113)), ((nat_lit
  0), (nat_lit 313739048188439953937)), ((nat_lit 0), (nat_lit 75559161045190673760528)),
  ((nat_lit 0), (nat_lit 4723663802145994445313)), ((nat_lit 0), (nat_lit 296445224455417893137)),
  ((nat_lit 0), (nat_lit 19744063345747100177)), ((nat_lit 16777216), (nat_lit
  80280230227617703334144)), ((nat_lit 16777216), (nat_lit 75853011649927126781968)), ((nat_lit
  16777216), (nat_lit 5017514406882447466753)), ((nat_lit 16777216), (nat_lit
  80575378433036746039552)), ((nat_lit 16777216), (nat_lit 76148159855346169487376)), ((nat_lit
  16777216), (nat_lit 5312662612301490172161)), ((nat_lit 16777216), (nat_lit
  75576310488817455989008)), ((nat_lit 16777216), (nat_lit 4740813245772776673793)), ((nat_lit
  16777216), (nat_lit 80298677271927075246592)), ((nat_lit 16777216), (nat_lit
  313594668082200121617)), ((nat_lit 16777216), (nat_lit 75871458694236498694416)), ((nat_lit
  16777216), (nat_lit 5035961451191819379201)), ((nat_lit 16777216), (nat_lit
  608742873501242827025)), ((nat_lit 16777216), (nat_lit 75594757533126827901456)), ((nat_lit
  16777216), (nat_lit 4759260290082148586241)), ((nat_lit 16777216), (nat_lit
  332041712391572034065)), ((nat_lit 16777216), (nat_lit 75559016665084433928208)), ((nat_lit
  16777216), (nat_lit 4723519422039754612993)), ((nat_lit 16777216), (nat_lit
  80281383448194053185792)), ((nat_lit 16777216), (nat_lit 296300844349178060817)), ((nat_lit
  16777216), (nat_lit 75854164870503476633616)), ((nat_lit 16777216), (nat_lit
  5018667627458797318401)), ((nat_lit 16777216), (nat_lit 591449049768220766225)), ((nat_lit
  16777216), (nat_lit 19599683239507267857)), ((nat_lit 16777216), (nat_lit
  75577463709393805840656)), ((nat_lit 16777216), (nat_lit 4741966466349126525441)), ((nat_lit
  16777216), (nat_lit 314747888658549973265)), ((nat_lit 16777216), (nat_lit
  38046727548879180305)), ((nat_lit 16777216), (nat_lit 75560169885660783779856)), ((nat_lit
  16777216), (nat_lit 4724672642616104464641)), ((nat_lit 16777216), (nat_lit
  297454064925527912465)), ((nat_lit 16777216), (nat_lit 20752903815857119505)), ((nat_lit
  16777216), (nat_lit 75557935784681191571728)), ((nat_lit 16777216), (nat_lit
  4722438541636512256513)), ((nat_lit 16777216), (nat_lit 80280302567790810829312)), ((nat_lit
  16777216), (nat_lit 295219963945935704337)), ((nat_lit 16777216), (nat_lit
  75853083990100234277136)), ((nat_lit 16777216), (nat_lit 5017586747055554961921)), ((nat_lit
  16777216), (nat_lit 590368169364978409745)), ((nat_lit 16777216), (nat_lit
  18518802836264911377)), ((nat_lit 16777216), (nat_lit 75576382828990563484176)), ((nat_lit
  16777216), (nat_lit 4740885585945884168961)), ((nat_lit 16777216), (nat_lit
  313667008255307616785)), ((nat_lit 16777216), (nat_lit 36965847145636823825)), ((nat_lit
  16777216), (nat_lit 1224979103242850577)), ((nat_lit 16777216), (nat_lit
  75559089005257541423376)), ((nat_lit 16777216), (nat_lit 4723591762212862108161)), ((nat_lit
  16777216), (nat_lit 296373184522285555985)), ((nat_lit 16777216), (nat_lit
  19672023412614763025)), ((nat_lit 16777216), (nat_lit 2378199679592702225)), ((nat_lit
  16777216), (nat_lit 75558008124854299066896)), ((nat_lit 16777216), (nat_lit
  4722510881809619751681)), ((nat_lit 16777216), (nat_lit 295292304119043199505)), ((nat_lit
  16777216), (nat_lit 18591143009372406545)), ((nat_lit 16777216), (nat_lit 1297319276350345745)),
  ((nat_lit 33554432), (nat_lit 75557863744748059234576)), ((nat_lit 33554432), (nat_lit
  4722366501703379919361)), ((nat_lit 33554432), (nat_lit 80280230527857678492160)), ((nat_lit
  33554432), (nat_lit 295147924012803367185)), ((nat_lit 33554432), (nat_lit
  75853011950167101939984)), ((nat_lit 33554432), (nat_lit 5017514707122422624769)), ((nat_lit
  33554432), (nat_lit 590296129431846072593)), ((nat_lit 33554432), (nat_lit
  18446762903132574225)), ((nat_lit 33554432), (nat_lit 75576310789057431147024)), ((nat_lit
  33554432), (nat_lit 4740813546012751831809)), ((nat_lit 33554432), (nat_lit
  313594968322175279633)), ((nat_lit 33554432), (nat_lit 36893807212504486673)), ((nat_lit
  33554432), (nat_lit 1152939170110513425)), ((nat_lit 33554432), (nat_lit
  75559016965324409086224)), ((nat_lit 33554432), (nat_lit 4723519722279729771009)), ((nat_lit
  33554432), (nat_lit 296301144589153218833)), ((nat_lit 33554432), (nat_lit
  19599983479482425873)), ((nat_lit 33554432), (nat_lit 2306159746460365073)), ((nat_lit
  33554432), (nat_lit 72058766868156945)), ((nat_lit 33554432), (nat_lit
  75557936084921166729744)), ((nat_lit 33554432), (nat_lit 4722438841876487414529)), ((nat_lit
  33554432), (nat_lit 295220264185910862353)), ((nat_lit 33554432), (nat_lit
  18519103076240069393)), ((nat_lit 33554432), (nat_lit 1225279343218008593)), ((nat_lit
  33554432), (nat_lit 144398939975652113)), ((nat_lit 50331648), (nat_lit 18833735819793)),
  ((nat_lit 50331648), (nat_lit 75557864044988034392592)), ((nat_lit 50331648), (nat_lit
  4722366801943355077377)), ((nat_lit 50331648), (nat_lit 295148224252778525201)), ((nat_lit
  50331648), (nat_lit 18447063143107732241)), ((nat_lit 50331648), (nat_lit 1153239410085671441)),
  ((nat_lit 50331648), (nat_lit 72359006843314961)), ((nat_lit 67108864), (nat_lit
  319073710977809))]
/-- The packed raises of the exponents of numerators. -/
def Et58 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 80280230227617703334144)), ((nat_lit
  16777216), (nat_lit
  75853011649927126781968)), ((nat_lit 16777216), (nat_lit 5017514406882447466753)), ((nat_lit
  16777216), (nat_lit 80575378433036746039552)), ((nat_lit 16777216), (nat_lit
  76148159855346169487376)), ((nat_lit 16777216), (nat_lit 5312662612301490172161)), ((nat_lit
  16777216), (nat_lit 75576310488817455989008)), ((nat_lit 16777216), (nat_lit
  4740813245772776673793)), ((nat_lit 16777216), (nat_lit 80298677271927075246592)), ((nat_lit
  16777216), (nat_lit 313594668082200121617)), ((nat_lit 16777216), (nat_lit
  75871458694236498694416)), ((nat_lit 16777216), (nat_lit 5035961451191819379201)), ((nat_lit
  16777216), (nat_lit 608742873501242827025)), ((nat_lit 16777216), (nat_lit
  75594757533126827901456)), ((nat_lit 16777216), (nat_lit 4759260290082148586241)), ((nat_lit
  16777216), (nat_lit 332041712391572034065)), ((nat_lit 16777216), (nat_lit
  75559016665084433928208)), ((nat_lit 16777216), (nat_lit 4723519422039754612993)), ((nat_lit
  16777216), (nat_lit 80281383448194053185792)), ((nat_lit 16777216), (nat_lit
  296300844349178060817)), ((nat_lit 16777216), (nat_lit 75854164870503476633616)), ((nat_lit
  16777216), (nat_lit 5018667627458797318401)), ((nat_lit 16777216), (nat_lit
  591449049768220766225)), ((nat_lit 16777216), (nat_lit 19599683239507267857)), ((nat_lit
  16777216), (nat_lit 75577463709393805840656)), ((nat_lit 16777216), (nat_lit
  4741966466349126525441)), ((nat_lit 16777216), (nat_lit 314747888658549973265)), ((nat_lit
  16777216), (nat_lit 38046727548879180305)), ((nat_lit 16777216), (nat_lit
  75560169885660783779856)), ((nat_lit 16777216), (nat_lit 4724672642616104464641)), ((nat_lit
  16777216), (nat_lit 297454064925527912465)), ((nat_lit 16777216), (nat_lit
  20752903815857119505)), ((nat_lit 16777216), (nat_lit 75557935784681191571728)), ((nat_lit
  16777216), (nat_lit 4722438541636512256513)), ((nat_lit 16777216), (nat_lit
  80280302567790810829312)), ((nat_lit 16777216), (nat_lit 295219963945935704337)), ((nat_lit
  16777216), (nat_lit 75853083990100234277136)), ((nat_lit 16777216), (nat_lit
  5017586747055554961921)), ((nat_lit 16777216), (nat_lit 590368169364978409745)), ((nat_lit
  16777216), (nat_lit 18518802836264911377)), ((nat_lit 16777216), (nat_lit
  75576382828990563484176)), ((nat_lit 16777216), (nat_lit 4740885585945884168961)), ((nat_lit
  16777216), (nat_lit 313667008255307616785)), ((nat_lit 16777216), (nat_lit
  36965847145636823825)), ((nat_lit 16777216), (nat_lit 1224979103242850577)), ((nat_lit
  16777216), (nat_lit 75559089005257541423376)), ((nat_lit 16777216), (nat_lit
  4723591762212862108161)), ((nat_lit 16777216), (nat_lit 296373184522285555985)), ((nat_lit
  16777216), (nat_lit 19672023412614763025)), ((nat_lit 16777216), (nat_lit 2378199679592702225)),
  ((nat_lit 16777216), (nat_lit 75558008124854299066896)), ((nat_lit 16777216), (nat_lit
  4722510881809619751681)), ((nat_lit 16777216), (nat_lit 295292304119043199505)), ((nat_lit
  16777216), (nat_lit 18591143009372406545)), ((nat_lit 16777216), (nat_lit 1297319276350345745)),
  ((nat_lit 33554432), (nat_lit 75557863744748059234576)), ((nat_lit 33554432), (nat_lit
  4722366501703379919361)), ((nat_lit 33554432), (nat_lit 80280230527857678492160)), ((nat_lit
  33554432), (nat_lit 295147924012803367185)), ((nat_lit 33554432), (nat_lit
  75853011950167101939984)), ((nat_lit 33554432), (nat_lit 5017514707122422624769)), ((nat_lit
  33554432), (nat_lit 590296129431846072593)), ((nat_lit 33554432), (nat_lit
  18446762903132574225)), ((nat_lit 33554432), (nat_lit 75576310789057431147024)), ((nat_lit
  33554432), (nat_lit 4740813546012751831809)), ((nat_lit 33554432), (nat_lit
  313594968322175279633)), ((nat_lit 33554432), (nat_lit 36893807212504486673)), ((nat_lit
  33554432), (nat_lit 1152939170110513425)), ((nat_lit 33554432), (nat_lit
  75559016965324409086224)), ((nat_lit 33554432), (nat_lit 4723519722279729771009)), ((nat_lit
  33554432), (nat_lit 296301144589153218833)), ((nat_lit 33554432), (nat_lit
  19599983479482425873)), ((nat_lit 33554432), (nat_lit 2306159746460365073)), ((nat_lit
  33554432), (nat_lit 72058766868156945)), ((nat_lit 33554432), (nat_lit
  75557936084921166729744)), ((nat_lit 33554432), (nat_lit 4722438841876487414529)), ((nat_lit
  33554432), (nat_lit 295220264185910862353)), ((nat_lit 33554432), (nat_lit
  18519103076240069393)), ((nat_lit 33554432), (nat_lit 1225279343218008593)), ((nat_lit
  33554432), (nat_lit 144398939975652113)), ((nat_lit 50331648), (nat_lit 18833735819793)),
  ((nat_lit 50331648), (nat_lit 75557864044988034392592)), ((nat_lit 50331648), (nat_lit
  4722366801943355077377)), ((nat_lit 50331648), (nat_lit 295148224252778525201)), ((nat_lit
  50331648), (nat_lit 18447063143107732241)), ((nat_lit 50331648), (nat_lit 1153239410085671441)),
  ((nat_lit 50331648), (nat_lit 72359006843314961)), ((nat_lit 67108864), (nat_lit
  319073710977809))]
/-- The rows as pairs of natural numbers. -/
def V58 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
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
def C58 : Cols := ⟨[(nat_lit 1569275433846670189599148415457052050126981436695512088575), (nat_lit
  1532495540865887498559406682285755285010187703343381504), (nat_lit
  1496577676625484789300228404146393460159933971431424), (nat_lit
  1461501635971103977858819069890701933201748656128), (nat_lit
  1427246332907018267305191803326163045450776576), (nat_lit
  1392436774669743629218337592102103605575680), (nat_lit
  5440527588062689839671747330012708078593), (nat_lit 1330527338889299954891005307651096576)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 75557864026154298572799), (nat_lit 4722366783109619257584), (nat_lit
  295148205419042705408), (nat_lit 18447044309371912448), (nat_lit 1153220576349851648), (nat_lit
  72340173107495168), (nat_lit 0), (nat_lit 300239975158016)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881886189654255), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
