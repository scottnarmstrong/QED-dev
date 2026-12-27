/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 29 to 29 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-! ### The class 29: 6 lines -/

/-- The exponents of the class 29. -/
noncomputable def A29 : List (List ℕ) := [(nat_lit 273), (nat_lit 289), (nat_lit 529), (nat_lit
  4113), (nat_lit 4129), (nat_lit 4353),
  (nat_lit 4368), (nat_lit 4369), (nat_lit 4384), (nat_lit 4609), (nat_lit 4624), (nat_lit 8209),
  (nat_lit 8449), (nat_lit 8464), (nat_lit 65553), (nat_lit 65569), (nat_lit 65808), (nat_lit
  65809), (nat_lit 65824), (nat_lit 66064), (nat_lit 69633), (nat_lit 69649), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73984), (nat_lit
  131089), (nat_lit 131344), (nat_lit 135169), (nat_lit 135424), (nat_lit 1048593), (nat_lit
  1048609), (nat_lit 1048833), (nat_lit 1048849), (nat_lit 1049089), (nat_lit 1052688), (nat_lit
  1052689), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit
  1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit
  1114624), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit
  1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit
  2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit
  2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 29 with the total power of the variables off the face, packed. -/
def tE29 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 273) (nat_lit 0) .leaf)
  (nat_lit 289) (nat_lit 0) .leaf) (nat_lit 529) (nat_lit 0) (.node (.node .leaf (nat_lit 4113)
  (nat_lit 0) .leaf) (nat_lit 4129) (nat_lit 0) .leaf)) (nat_lit 4353) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4369) (nat_lit 0) .leaf) (nat_lit 4384)
  (nat_lit 0) (.node .leaf (nat_lit 4609) (nat_lit 0) .leaf))) (nat_lit 4624) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 8449) (nat_lit 0) .leaf)
  (nat_lit 8464) (nat_lit 0) (.node .leaf (nat_lit 65553) (nat_lit 0) .leaf)) (nat_lit 65569)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65809)
  (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 66064) (nat_lit 0)
  .leaf)))) (nat_lit 69633) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 69649)
  (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) (.node (.node
  .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) .leaf)) (nat_lit 73729)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131089)
  (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node .leaf (nat_lit 135169) (nat_lit 0)
  .leaf))) (nat_lit 135424) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048593)
  (nat_lit 0) .leaf) (nat_lit 1048609) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) (.node
  .leaf (nat_lit 1048849) (nat_lit 0) .leaf)) (nat_lit 1049089) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit
  1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf))))) (nat_lit 1052929)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf)
  (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node (.node .leaf (nat_lit
  1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf)) (nat_lit 1114128) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0)
  .leaf) (nat_lit 1114368) (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf)))
  (nat_lit 1114384) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1114624) (nat_lit 0)
  .leaf) (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node .leaf (nat_lit
  1118224) (nat_lit 0) .leaf)) (nat_lit 1118464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0)
  (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)))) (nat_lit 1183744) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2097169) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0)
  .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf)) (nat_lit
  2162689) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit
  2162944) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) (.node .leaf (nat_lit 16777233)
  (nat_lit 0) .leaf))) (nat_lit 16777249) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777489) (nat_lit
  0) (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf)) (nat_lit 16777729) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16777744) (nat_lit 0) .leaf) (nat_lit 16781313) (nat_lit 0) .leaf)
  (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781329) (nat_lit 0) .leaf)))))) (nat_lit
  16781344) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16781568)
  (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16781824) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) .leaf))
  (nat_lit 16785424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf)
  (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842768) (nat_lit 0) (.node .leaf (nat_lit
  16842769) (nat_lit 0) .leaf))) (nat_lit 16842784) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16843008) (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024)
  (nat_lit 0) (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf)) (nat_lit 16846848) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0)
  .leaf) (nat_lit 16847104) (nat_lit 0) (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf))))
  (nat_lit 16908289) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 16908304)
  (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) .leaf) (nat_lit 16912384) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) .leaf))
  (nat_lit 17825809) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf)
  (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node .leaf (nat_lit
  17826064) (nat_lit 0) .leaf))) (nat_lit 17826304) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) .leaf) (nat_lit 17829904)
  (nat_lit 0) (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf)) (nat_lit 17833984) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0)
  .leaf) (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf)))))
  (nat_lit 17895424) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  17956864) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384) (nat_lit
  0) (.node (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0)
  .leaf)) (nat_lit 18939904) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33554433) (nat_lit 0)
  .leaf) (nat_lit 33554448) (nat_lit 0) .leaf) (nat_lit 33554449) (nat_lit 0) (.node .leaf
  (nat_lit 33554464) (nat_lit 0) .leaf))) (nat_lit 33554688) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33554704) (nat_lit 0) .leaf)
  (nat_lit 33554944) (nat_lit 0) (.node .leaf (nat_lit 33558528) (nat_lit 0) .leaf)) (nat_lit
  33558529) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit
  33558784) (nat_lit 0) .leaf) (nat_lit 33562624) (nat_lit 0) (.node .leaf (nat_lit 33619968)
  (nat_lit 0) .leaf)))) (nat_lit 33619969) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) .leaf) (nat_lit 33624064)
  (nat_lit 0) (.node .leaf (nat_lit 33685504) (nat_lit 0) .leaf)) (nat_lit 34603008) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0)
  .leaf) (nat_lit 34603264) (nat_lit 0) (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)))
  (nat_lit 34668544) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 35651584) (nat_lit 0)
  .leaf) (nat_lit 50331648) (nat_lit 0) .leaf) (nat_lit 50331649) (nat_lit 0) (.node .leaf
  (nat_lit 50331664) (nat_lit 0) .leaf)) (nat_lit 50331904) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 50335744) (nat_lit 0) .leaf) (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224)
  (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E29 : List (List ℕ) := (keysK tE29).map (digsK 7)
/-- The rows of the class 29, with the losses. -/
def U29 : List (List ℤ) := [[-1, 0, 0, 0, 0, 0, 1], [0, 1, 0, 1, 0, 1, -1, 1], [0, 1, 1, 0, 1, 0,
  -1, 1], [1, 0, 0, 1, 1,
  0, -1, 1], [1, 0, 1, 0, 0, 1, -1, 1], [1, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 0, 1, 1, -1, 1], [1,
  1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1,
  -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0,
  0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1,
  0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 29. -/
def S29 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 0, 1], [1,
  0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 3, 0, 1],
  [1, 0, 0, 3, 0, 0, 1], [1, 0, 3, 0, 0, 0, 1], [1, 3, 0, 0, 0, 0, 1]]), ([1, 0, 0, 1, 1, 0, -1,
  1], [[0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 3, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 0, 3, 1, 0, 0, 1], [0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 1, 0, 0, 1]]),
  ([1, 1, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 3, 1, 0,
  1], [0, 0, 2, 1, 0, 1, 1], [0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 3, 0, 0, 1], [0, 1, 2, 1, 0, 0,
  1]]), ([1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 3, 0, 1], [0, 0, 1, 0, 1,
  0, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 3, 0, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 2,
  1], [0, 1, 0, 0, 3, 0, 1], [0, 1, 0, 1, 1, 0, 2]]), ([1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 1,
  1, 1], [0, 0, 1, 0, 2, 0, 1], [0, 0, 2, 0, 1, 1, 1], [0, 0, 2, 0, 2, 0, 1], [0, 0, 2, 1, 1, 0,
  1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 1, 0, 0, 1],
  [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1], [1, 0, 2, 1, 0, 0, 1], [1, 1, 0, 0, 0, 0, 1], [1,
  1, 2, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 2, 0, 1, 1],
  [0, 0, 0, 2, 0, 2, 1], [0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 1], [1,
  0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 1,
  0, 0, 0, 2, 1]]), ([0, 1, 0, 1, 0, 1, -1, 1], [[0, 0, 1, 0, 2, 1, 1], [1, 0, 0, 0, 1, 1, 1], [1,
  0, 0, 0, 2, 1, 1], [1, 0, 0, 1, 2, 0, 1], [1, 1, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1],
  [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 2, 2, 0, 1], [0,
  0, 0, 3, 1, 1, 2], [0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 2, 1, 1, 2], [0, 1,
  0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 1, 1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [0, 2, 0,
  0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 1, 0, 1, 0, 1, 1], [0, 1,
  0, 2, 0, 0, 1], [0, 1, 1, 1, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0,
  1, 1, 0, 1], [1, 0, 0, 2, 0, 0, 1], [1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 0, 1, 1], [1, 1, 0, 0,
  1, 0, 1], [1, 1, 1, 0, 0, 0, 1], [1, 2, 0, 0, 0, 0, 1]]), ([0, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 1,
  2, 0, 1, 1], [1, 0, 0, 2, 1, 0, 1], [1, 0, 1, 2, 0, 0, 1], [1, 1, 0, 1, 0, 0, 1], [1, 1, 0, 2,
  0, 0, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 2, 1, 0, 1], [0, 1, 0,
  1, 1, 0, 1], [0, 1, 0, 2, 0, 1, 1], [0, 1, 1, 2, 0, 0, 1], [0, 2, 0, 2, 0, 0, 1]]), ([1, 0, 1,
  0, 0, 1, -1, 1], [[0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1], [0, 2, 1,
  1, 0, 0, 1]]), ([1, 0, 1, 1, 1, 1, -2, 1], [[1, 2, 0, 0, 0, 1, 1], [1, 2, 0, 0, 1, 0, 1], [1, 2,
  0, 1, 0, 0, 1], [1, 2, 1, 0, 0, 0, 1]])]
theorem ok29 : FacetFamily.Ok 6 (A29.map fun a => (a, 1)) U29 ![34, 46, 47, 47, 47, 47] 71 4 S29 :=
  by decide +kernel
/-- The facet family of the class 29. -/
noncomputable def F29 : FacetFamily 6 := FacetFamily.ofCheck (A29.map fun a => (a, 1)) U29 _ _ 4
  S29 ok29
/-- The packed raises of the exponents. -/
def As29 : List ℕ := [(nat_lit 80575378132796769894656), (nat_lit 85297744915906389148176),
  (nat_lit
  80870526338215812661760), (nat_lit 80298676971687100026896), (nat_lit 85021043754796719280416),
  (nat_lit 75871458393996523540480), (nat_lit 5035961150951844217105), (nat_lit
  80593825177106142794000), (nat_lit 9758327934061463470625), (nat_lit 76166606599415566307584),
  (nat_lit 5331109356370886984209), (nat_lit 80317124015996472926240), (nat_lit
  75889905438305896439824), (nat_lit 5054408195261217116449), (nat_lit 80281383147954077962496),
  (nat_lit 85003749931063697216016), (nat_lit 5018667327218822152705), (nat_lit
  80576531353373120729600), (nat_lit 9741034110328441406225), (nat_lit 5313815532637864919809),
  (nat_lit 75577463409153831608320), (nat_lit 80299830192263450861840), (nat_lit
  314747588418575798529), (nat_lit 75872611614572874375424), (nat_lit 5037114371528195052049),
  (nat_lit 609895793837618565633), (nat_lit 75595910453463204507664), (nat_lit
  333194632727948697873), (nat_lit 80282536368530428797440), (nat_lit 5019820547795172987649),
  (nat_lit 75578616629730182443264), (nat_lit 315900808994926633473), (nat_lit
  80280302267550834688016), (nat_lit 85002669050660453941536), (nat_lit 75853083689860258201600),
  (nat_lit 80575450472969877455120), (nat_lit 76148231895279300968704), (nat_lit
  4740885285705909010465), (nat_lit 80298749311860207587360), (nat_lit 9463252068815528263985),
  (nat_lit 313666708015332524049), (nat_lit 75871530734169631100944), (nat_lit
  5036033491124951777569), (nat_lit 608814913434375291153), (nat_lit 4759332330015281909809),
  (nat_lit 332113752324705423393), (nat_lit 75559088705017566269440), (nat_lit
  4723591461972886946065), (nat_lit 80281455488127185522960), (nat_lit 9445958245082506199585),
  (nat_lit 296372884282310459649), (nat_lit 75854236910436609036544), (nat_lit
  5018739667391929713169), (nat_lit 591521089701353226753), (nat_lit 19671723172640591889),
  (nat_lit 75577535749326939168784), (nat_lit 4742038506282259845409), (nat_lit
  314819928591683358993), (nat_lit 38118767482013491233), (nat_lit 75560241925593917104384),
  (nat_lit 4724744682549237781009), (nat_lit 297526104858661294593), (nat_lit
  20824943748991426833), (nat_lit 80280374607723942248480), (nat_lit 75853156030033365762064),
  (nat_lit 4740957625879016570929), (nat_lit 313739048188440084513), (nat_lit
  75559161045190673829904), (nat_lit 4723663802145994506529), (nat_lit 296445224455418020113),
  (nat_lit 19744063345748152353)]
/-- The packed raises of all exponents. -/
def Es29 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 80575378132796769894656)), ((nat_lit 0),
  (nat_lit
  85297744915906389148176)), ((nat_lit 0), (nat_lit 80870526338215812661760)), ((nat_lit 0),
  (nat_lit 80298676971687100026896)), ((nat_lit 0), (nat_lit 85021043754796719280416)), ((nat_lit
  0), (nat_lit 75871458393996523540480)), ((nat_lit 0), (nat_lit 5035961150951844217105)),
  ((nat_lit 0), (nat_lit 80593825177106142794000)), ((nat_lit 0), (nat_lit
  9758327934061463470625)), ((nat_lit 0), (nat_lit 76166606599415566307584)), ((nat_lit 0),
  (nat_lit 5331109356370886984209)), ((nat_lit 0), (nat_lit 80317124015996472926240)), ((nat_lit
  0), (nat_lit 75889905438305896439824)), ((nat_lit 0), (nat_lit 5054408195261217116449)),
  ((nat_lit 0), (nat_lit 80281383147954077962496)), ((nat_lit 0), (nat_lit
  85003749931063697216016)), ((nat_lit 0), (nat_lit 5018667327218822152705)), ((nat_lit 0),
  (nat_lit 80576531353373120729600)), ((nat_lit 0), (nat_lit 9741034110328441406225)), ((nat_lit
  0), (nat_lit 5313815532637864919809)), ((nat_lit 0), (nat_lit 75577463409153831608320)),
  ((nat_lit 0), (nat_lit 80299830192263450861840)), ((nat_lit 0), (nat_lit
  314747588418575798529)), ((nat_lit 0), (nat_lit 75872611614572874375424)), ((nat_lit 0),
  (nat_lit 5037114371528195052049)), ((nat_lit 0), (nat_lit 609895793837618565633)), ((nat_lit 0),
  (nat_lit 75595910453463204507664)), ((nat_lit 0), (nat_lit 333194632727948697873)), ((nat_lit
  0), (nat_lit 80282536368530428797440)), ((nat_lit 0), (nat_lit 5019820547795172987649)),
  ((nat_lit 0), (nat_lit 75578616629730182443264)), ((nat_lit 0), (nat_lit
  315900808994926633473)), ((nat_lit 0), (nat_lit 80280302267550834688016)), ((nat_lit 0),
  (nat_lit 85002669050660453941536)), ((nat_lit 0), (nat_lit 75853083689860258201600)), ((nat_lit
  0), (nat_lit 80575450472969877455120)), ((nat_lit 0), (nat_lit 76148231895279300968704)),
  ((nat_lit 0), (nat_lit 4740885285705909010465)), ((nat_lit 0), (nat_lit
  80298749311860207587360)), ((nat_lit 0), (nat_lit 9463252068815528263985)), ((nat_lit 0),
  (nat_lit 313666708015332524049)), ((nat_lit 0), (nat_lit 75871530734169631100944)), ((nat_lit
  0), (nat_lit 5036033491124951777569)), ((nat_lit 0), (nat_lit 608814913434375291153)), ((nat_lit
  0), (nat_lit 4759332330015281909809)), ((nat_lit 0), (nat_lit 332113752324705423393)), ((nat_lit
  0), (nat_lit 75559088705017566269440)), ((nat_lit 0), (nat_lit 4723591461972886946065)),
  ((nat_lit 0), (nat_lit 80281455488127185522960)), ((nat_lit 0), (nat_lit
  9445958245082506199585)), ((nat_lit 0), (nat_lit 296372884282310459649)), ((nat_lit 0), (nat_lit
  75854236910436609036544)), ((nat_lit 0), (nat_lit 5018739667391929713169)), ((nat_lit 0),
  (nat_lit 591521089701353226753)), ((nat_lit 0), (nat_lit 19671723172640591889)), ((nat_lit 0),
  (nat_lit 75577535749326939168784)), ((nat_lit 0), (nat_lit 4742038506282259845409)), ((nat_lit
  0), (nat_lit 314819928591683358993)), ((nat_lit 0), (nat_lit 38118767482013491233)), ((nat_lit
  0), (nat_lit 75560241925593917104384)), ((nat_lit 0), (nat_lit 4724744682549237781009)),
  ((nat_lit 0), (nat_lit 297526104858661294593)), ((nat_lit 0), (nat_lit 20824943748991426833)),
  ((nat_lit 0), (nat_lit 80280374607723942248480)), ((nat_lit 0), (nat_lit
  75853156030033365762064)), ((nat_lit 0), (nat_lit 4740957625879016570929)), ((nat_lit 0),
  (nat_lit 313739048188440084513)), ((nat_lit 0), (nat_lit 75559161045190673829904)), ((nat_lit
  0), (nat_lit 4723663802145994506529)), ((nat_lit 0), (nat_lit 296445224455418020113)), ((nat_lit
  0), (nat_lit 19744063345748152353)), ((nat_lit 16777216), (nat_lit 80280230227617702285584)),
  ((nat_lit 16777216), (nat_lit 85002597010727321539104)), ((nat_lit 16777216), (nat_lit
  75853011649927125799168)), ((nat_lit 16777216), (nat_lit 5017514406882446475793)), ((nat_lit
  16777216), (nat_lit 80575378433036745052688)), ((nat_lit 16777216), (nat_lit
  9739881189992065729313)), ((nat_lit 16777216), (nat_lit 76148159855346168566272)), ((nat_lit
  16777216), (nat_lit 5312662612301489242897)), ((nat_lit 16777216), (nat_lit
  75576310488817455931408)), ((nat_lit 16777216), (nat_lit 4740813245772776608033)), ((nat_lit
  16777216), (nat_lit 80298677271927075184928)), ((nat_lit 16777216), (nat_lit
  9463180028882395861553)), ((nat_lit 16777216), (nat_lit 313594668082200121617)), ((nat_lit
  16777216), (nat_lit 75871458694236498698512)), ((nat_lit 16777216), (nat_lit
  5035961451191819375137)), ((nat_lit 16777216), (nat_lit 608742873501242888721)), ((nat_lit
  16777216), (nat_lit 75594757533126828830752)), ((nat_lit 16777216), (nat_lit
  4759260290082149507377)), ((nat_lit 16777216), (nat_lit 332041712391573020961)), ((nat_lit
  16777216), (nat_lit 75559016665084433867008)), ((nat_lit 16777216), (nat_lit
  4723519422039754543633)), ((nat_lit 16777216), (nat_lit 80281383448194053120528)), ((nat_lit
  16777216), (nat_lit 9445886205149373797153)), ((nat_lit 16777216), (nat_lit
  296300844349178057217)), ((nat_lit 16777216), (nat_lit 75854164870503476634112)), ((nat_lit
  16777216), (nat_lit 5018667627458797310737)), ((nat_lit 16777216), (nat_lit
  591449049768220824321)), ((nat_lit 16777216), (nat_lit 19599683239508189457)), ((nat_lit
  16777216), (nat_lit 75577463709393806766352)), ((nat_lit 16777216), (nat_lit
  4741966466349127442977)), ((nat_lit 16777216), (nat_lit 314747888658550956561)), ((nat_lit
  16777216), (nat_lit 38046727548881088801)), ((nat_lit 16777216), (nat_lit
  75560169885660784701952)), ((nat_lit 16777216), (nat_lit 4724672642616105378577)), ((nat_lit
  16777216), (nat_lit 297454064925528892161)), ((nat_lit 16777216), (nat_lit
  20752903815859024401)), ((nat_lit 16777216), (nat_lit 75557935784681190592528)), ((nat_lit
  16777216), (nat_lit 4722438541636511269153)), ((nat_lit 16777216), (nat_lit
  80280302567790809846048)), ((nat_lit 16777216), (nat_lit 9444805324746130522673)), ((nat_lit
  16777216), (nat_lit 295219963945934782737)), ((nat_lit 16777216), (nat_lit
  75853083990100233359632)), ((nat_lit 16777216), (nat_lit 5017586747055554036257)), ((nat_lit
  16777216), (nat_lit 590368169364977549841)), ((nat_lit 16777216), (nat_lit
  18518802836264914977)), ((nat_lit 16777216), (nat_lit 75576382828990563491872)), ((nat_lit
  16777216), (nat_lit 4740885585945884168497)), ((nat_lit 16777216), (nat_lit
  313667008255307682081)), ((nat_lit 16777216), (nat_lit 36965847145637814321)), ((nat_lit
  16777216), (nat_lit 1224979103242850577)), ((nat_lit 16777216), (nat_lit
  75559089005257541427472)), ((nat_lit 16777216), (nat_lit 4723591762212862104097)), ((nat_lit
  16777216), (nat_lit 296373184522285617681)), ((nat_lit 16777216), (nat_lit
  19672023412615749921)), ((nat_lit 16777216), (nat_lit 2378199679593685521)), ((nat_lit
  16777216), (nat_lit 75558008124854298152992)), ((nat_lit 16777216), (nat_lit
  4722510881809618829617)), ((nat_lit 16777216), (nat_lit 295292304119042343201)), ((nat_lit
  16777216), (nat_lit 18591143009372475441)), ((nat_lit 16777216), (nat_lit 1297319276350411041)),
  ((nat_lit 33554432), (nat_lit 75557863744748058190096)), ((nat_lit 33554432), (nat_lit
  4722366501703378866721)), ((nat_lit 33554432), (nat_lit 80280230527857677443616)), ((nat_lit
  33554432), (nat_lit 9444733284812998120241)), ((nat_lit 33554432), (nat_lit
  295147924012802380305)), ((nat_lit 33554432), (nat_lit 75853011950167100957200)), ((nat_lit
  33554432), (nat_lit 5017514707122421633825)), ((nat_lit 33554432), (nat_lit
  590296129431845147409)), ((nat_lit 33554432), (nat_lit 18446762903132512545)), ((nat_lit
  33554432), (nat_lit 75576310789057431089440)), ((nat_lit 33554432), (nat_lit
  4740813546012751766065)), ((nat_lit 33554432), (nat_lit 313594968322175279649)), ((nat_lit
  33554432), (nat_lit 36893807212505411889)), ((nat_lit 33554432), (nat_lit 1152939170110448145)),
  ((nat_lit 33554432), (nat_lit 75559016965324409025040)), ((nat_lit 33554432), (nat_lit
  4723519722279729701665)), ((nat_lit 33554432), (nat_lit 296301144589153215249)), ((nat_lit
  33554432), (nat_lit 19599983479483347489)), ((nat_lit 33554432), (nat_lit 2306159746461283089)),
  ((nat_lit 33554432), (nat_lit 72058766867173665)), ((nat_lit 33554432), (nat_lit
  75557936084921165750560)), ((nat_lit 33554432), (nat_lit 4722438841876486427185)), ((nat_lit
  33554432), (nat_lit 295220264185909940769)), ((nat_lit 33554432), (nat_lit
  18519103076240073009)), ((nat_lit 33554432), (nat_lit 1225279343218008609)), ((nat_lit
  33554432), (nat_lit 144398939974734129)), ((nat_lit 50331648), (nat_lit 18833734771233)),
  ((nat_lit 50331648), (nat_lit 75557864044988033348128)), ((nat_lit 50331648), (nat_lit
  4722366801943354024753)), ((nat_lit 50331648), (nat_lit 295148224252777538337)), ((nat_lit
  50331648), (nat_lit 18447063143107670577)), ((nat_lit 50331648), (nat_lit 1153239410085606177)),
  ((nat_lit 50331648), (nat_lit 72359006842331697)), ((nat_lit 67108864), (nat_lit
  319073709929265))]
/-- The packed raises of the exponents of numerators. -/
def Et29 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 80280230227617702285584)), ((nat_lit
  16777216), (nat_lit
  85002597010727321539104)), ((nat_lit 16777216), (nat_lit 75853011649927125799168)), ((nat_lit
  16777216), (nat_lit 5017514406882446475793)), ((nat_lit 16777216), (nat_lit
  80575378433036745052688)), ((nat_lit 16777216), (nat_lit 9739881189992065729313)), ((nat_lit
  16777216), (nat_lit 76148159855346168566272)), ((nat_lit 16777216), (nat_lit
  5312662612301489242897)), ((nat_lit 16777216), (nat_lit 75576310488817455931408)), ((nat_lit
  16777216), (nat_lit 4740813245772776608033)), ((nat_lit 16777216), (nat_lit
  80298677271927075184928)), ((nat_lit 16777216), (nat_lit 9463180028882395861553)), ((nat_lit
  16777216), (nat_lit 313594668082200121617)), ((nat_lit 16777216), (nat_lit
  75871458694236498698512)), ((nat_lit 16777216), (nat_lit 5035961451191819375137)), ((nat_lit
  16777216), (nat_lit 608742873501242888721)), ((nat_lit 16777216), (nat_lit
  75594757533126828830752)), ((nat_lit 16777216), (nat_lit 4759260290082149507377)), ((nat_lit
  16777216), (nat_lit 332041712391573020961)), ((nat_lit 16777216), (nat_lit
  75559016665084433867008)), ((nat_lit 16777216), (nat_lit 4723519422039754543633)), ((nat_lit
  16777216), (nat_lit 80281383448194053120528)), ((nat_lit 16777216), (nat_lit
  9445886205149373797153)), ((nat_lit 16777216), (nat_lit 296300844349178057217)), ((nat_lit
  16777216), (nat_lit 75854164870503476634112)), ((nat_lit 16777216), (nat_lit
  5018667627458797310737)), ((nat_lit 16777216), (nat_lit 591449049768220824321)), ((nat_lit
  16777216), (nat_lit 19599683239508189457)), ((nat_lit 16777216), (nat_lit
  75577463709393806766352)), ((nat_lit 16777216), (nat_lit 4741966466349127442977)), ((nat_lit
  16777216), (nat_lit 314747888658550956561)), ((nat_lit 16777216), (nat_lit
  38046727548881088801)), ((nat_lit 16777216), (nat_lit 75560169885660784701952)), ((nat_lit
  16777216), (nat_lit 4724672642616105378577)), ((nat_lit 16777216), (nat_lit
  297454064925528892161)), ((nat_lit 16777216), (nat_lit 20752903815859024401)), ((nat_lit
  16777216), (nat_lit 75557935784681190592528)), ((nat_lit 16777216), (nat_lit
  4722438541636511269153)), ((nat_lit 16777216), (nat_lit 80280302567790809846048)), ((nat_lit
  16777216), (nat_lit 9444805324746130522673)), ((nat_lit 16777216), (nat_lit
  295219963945934782737)), ((nat_lit 16777216), (nat_lit 75853083990100233359632)), ((nat_lit
  16777216), (nat_lit 5017586747055554036257)), ((nat_lit 16777216), (nat_lit
  590368169364977549841)), ((nat_lit 16777216), (nat_lit 18518802836264914977)), ((nat_lit
  16777216), (nat_lit 75576382828990563491872)), ((nat_lit 16777216), (nat_lit
  4740885585945884168497)), ((nat_lit 16777216), (nat_lit 313667008255307682081)), ((nat_lit
  16777216), (nat_lit 36965847145637814321)), ((nat_lit 16777216), (nat_lit 1224979103242850577)),
  ((nat_lit 16777216), (nat_lit 75559089005257541427472)), ((nat_lit 16777216), (nat_lit
  4723591762212862104097)), ((nat_lit 16777216), (nat_lit 296373184522285617681)), ((nat_lit
  16777216), (nat_lit 19672023412615749921)), ((nat_lit 16777216), (nat_lit 2378199679593685521)),
  ((nat_lit 16777216), (nat_lit 75558008124854298152992)), ((nat_lit 16777216), (nat_lit
  4722510881809618829617)), ((nat_lit 16777216), (nat_lit 295292304119042343201)), ((nat_lit
  16777216), (nat_lit 18591143009372475441)), ((nat_lit 16777216), (nat_lit 1297319276350411041)),
  ((nat_lit 33554432), (nat_lit 75557863744748058190096)), ((nat_lit 33554432), (nat_lit
  4722366501703378866721)), ((nat_lit 33554432), (nat_lit 80280230527857677443616)), ((nat_lit
  33554432), (nat_lit 9444733284812998120241)), ((nat_lit 33554432), (nat_lit
  295147924012802380305)), ((nat_lit 33554432), (nat_lit 75853011950167100957200)), ((nat_lit
  33554432), (nat_lit 5017514707122421633825)), ((nat_lit 33554432), (nat_lit
  590296129431845147409)), ((nat_lit 33554432), (nat_lit 18446762903132512545)), ((nat_lit
  33554432), (nat_lit 75576310789057431089440)), ((nat_lit 33554432), (nat_lit
  4740813546012751766065)), ((nat_lit 33554432), (nat_lit 313594968322175279649)), ((nat_lit
  33554432), (nat_lit 36893807212505411889)), ((nat_lit 33554432), (nat_lit 1152939170110448145)),
  ((nat_lit 33554432), (nat_lit 75559016965324409025040)), ((nat_lit 33554432), (nat_lit
  4723519722279729701665)), ((nat_lit 33554432), (nat_lit 296301144589153215249)), ((nat_lit
  33554432), (nat_lit 19599983479483347489)), ((nat_lit 33554432), (nat_lit 2306159746461283089)),
  ((nat_lit 33554432), (nat_lit 72058766867173665)), ((nat_lit 33554432), (nat_lit
  75557936084921165750560)), ((nat_lit 33554432), (nat_lit 4722438841876486427185)), ((nat_lit
  33554432), (nat_lit 295220264185909940769)), ((nat_lit 33554432), (nat_lit
  18519103076240073009)), ((nat_lit 33554432), (nat_lit 1225279343218008609)), ((nat_lit
  33554432), (nat_lit 144398939974734129)), ((nat_lit 50331648), (nat_lit 18833734771233)),
  ((nat_lit 50331648), (nat_lit 75557864044988033348128)), ((nat_lit 50331648), (nat_lit
  4722366801943354024753)), ((nat_lit 50331648), (nat_lit 295148224252777538337)), ((nat_lit
  50331648), (nat_lit 18447063143107670577)), ((nat_lit 50331648), (nat_lit 1153239410085606177)),
  ((nat_lit 50331648), (nat_lit 72359006842331697)), ((nat_lit 67108864), (nat_lit
  319073709929265))]
/-- The rows as pairs of natural numbers. -/
def V29 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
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
def C29 : Cols := ⟨[(nat_lit 1569275433846670189599148415457052050126981436696585830399), (nat_lit
  1532495540865887498559406682285755285010187702269641728), (nat_lit
  1496577676625484789300228404146393460161032410365952), (nat_lit
  1461501635971103977858819069890703058003216565248), (nat_lit
  1427246332907018267305191803327287845847040000), (nat_lit
  1392436774669743629218337592103203116155904), (nat_lit
  5440527588062689839671746204112801233921), (nat_lit 1330527338889299954891005307651097600)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 75557864026154298576895), (nat_lit 4722366783109619253520), (nat_lit
  295148205419042767104), (nat_lit 18447044309372899344), (nat_lit 1153220576350834944), (nat_lit
  72340173107560464), (nat_lit 0), (nat_lit 300239975158032)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881886190702863), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleKey
