/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 76 to 76 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 76: 7 lines -/

/-- The exponents of the class 76. -/
noncomputable def A76 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184), (nat_lit 135424),
  (nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833), (nat_lit 1048849), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114129), (nat_lit 1114369),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504),
  (nat_lit 2162689), (nat_lit 2166784), (nat_lit 16777233), (nat_lit 16777249), (nat_lit
  16777473), (nat_lit 16777489), (nat_lit 16777729), (nat_lit 16781328), (nat_lit 16781344),
  (nat_lit 16781568), (nat_lit 16781584), (nat_lit 16781824), (nat_lit 16785424), (nat_lit
  16785664), (nat_lit 16842768), (nat_lit 16842769), (nat_lit 16842784), (nat_lit 16843008),
  (nat_lit 16843009), (nat_lit 16843024), (nat_lit 16843264), (nat_lit 16846864), (nat_lit
  16847104), (nat_lit 16908304), (nat_lit 16908544), (nat_lit 17825793), (nat_lit 17825808),
  (nat_lit 17825809), (nat_lit 17825824), (nat_lit 17826048), (nat_lit 17826049), (nat_lit
  17826064), (nat_lit 17826304), (nat_lit 17829888), (nat_lit 17829904), (nat_lit 17830144),
  (nat_lit 17833984), (nat_lit 17891328), (nat_lit 17891329), (nat_lit 17891344), (nat_lit
  17891584), (nat_lit 17895424), (nat_lit 17956864), (nat_lit 18874369), (nat_lit 18874384),
  (nat_lit 18874624), (nat_lit 18878464), (nat_lit 18939904), (nat_lit 33554449), (nat_lit
  33554689), (nat_lit 33558544), (nat_lit 33558784), (nat_lit 33619984), (nat_lit 33620224),
  (nat_lit 34603009), (nat_lit 34603024), (nat_lit 34603264), (nat_lit 34607104), (nat_lit
  34668544)].map (digsK 7)
/-- The exponents of the class 76 with the total power of the variables off the face, packed. -/
def tE76 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65553) (nat_lit 0) .leaf)
  (nat_lit 65569) (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf)) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0)
  .leaf)) (nat_lit 69664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69888) (nat_lit 0)
  .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf)) (nat_lit
  73744) (nat_lit 0) (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131089)
  (nat_lit 0) .leaf))) (nat_lit 131329) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) (.node .leaf (nat_lit 1048593) (nat_lit
  0) .leaf)) (nat_lit 1048609) (nat_lit 0) (.node (.node .leaf (nat_lit 1048833) (nat_lit 0)
  .leaf) (nat_lit 1048849) (nat_lit 0) .leaf)) (nat_lit 1049089) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit
  1052928) (nat_lit 0) (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184)
  (nat_lit 0) .leaf)))) (nat_lit 1056784) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) (.node .leaf (nat_lit
  1114129) (nat_lit 0) .leaf)) (nat_lit 1114369) (nat_lit 0) (.node (.node .leaf (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf)) (nat_lit 1118464) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) .leaf)
  (nat_lit 1183744) (nat_lit 0) (.node (.node .leaf (nat_lit 2097169) (nat_lit 0) .leaf) (nat_lit
  2097409) (nat_lit 0) .leaf))) (nat_lit 2101264) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf)) (nat_lit 16777233) (nat_lit 0) (.node (.node .leaf (nat_lit
  16777249) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) .leaf)) (nat_lit 16777489) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit
  0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node (.node .leaf (nat_lit 16781568) (nat_lit 0)
  .leaf) (nat_lit 16781584) (nat_lit 0) .leaf))))) (nat_lit 16781824) (nat_lit 0) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664)
  (nat_lit 0) (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf)) (nat_lit 16842769) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) .leaf))
  (nat_lit 16843009) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf)
  (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) .leaf))) (nat_lit 16908544)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit
  17825808) (nat_lit 0) (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf)) (nat_lit 17825824)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049)
  (nat_lit 0) .leaf)) (nat_lit 17826064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826304)
  (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) .leaf))))
  (nat_lit 17891328) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 17891329)
  (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node .leaf (nat_lit 17891584) (nat_lit 0)
  .leaf)) (nat_lit 17895424) (nat_lit 0) (.node (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf)
  (nat_lit 18874369) (nat_lit 0) .leaf)) (nat_lit 18874384) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554689)
  (nat_lit 0) .leaf))) (nat_lit 33558544) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  33558784) (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0) (.node .leaf (nat_lit 33620224)
  (nat_lit 0) .leaf)) (nat_lit 34603009) (nat_lit 0) (.node (.node .leaf (nat_lit 34603024)
  (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf) (nat_lit 268435473) (nat_lit 0) .leaf)
  (nat_lit 268435489) (nat_lit 0) (.node (.node .leaf (nat_lit 268435713) (nat_lit 0) .leaf)
  (nat_lit 268435729) (nat_lit 0) .leaf)))))) (nat_lit 268435969) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 268439568) (nat_lit 0) .leaf) (nat_lit 268439584)
  (nat_lit 0) (.node .leaf (nat_lit 268439808) (nat_lit 0) .leaf)) (nat_lit 268439824) (nat_lit 0)
  (.node (.node .leaf (nat_lit 268440064) (nat_lit 0) .leaf) (nat_lit 268443664) (nat_lit 0)
  .leaf)) (nat_lit 268443904) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268500993) (nat_lit
  0) .leaf) (nat_lit 268501008) (nat_lit 0) (.node .leaf (nat_lit 268501009) (nat_lit 0) .leaf))
  (nat_lit 268501024) (nat_lit 0) (.node (.node .leaf (nat_lit 268501248) (nat_lit 0) .leaf)
  (nat_lit 268501249) (nat_lit 0) .leaf))) (nat_lit 268501264) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 268501504) (nat_lit 0) .leaf) (nat_lit 268505088) (nat_lit 0) (.node .leaf
  (nat_lit 268505104) (nat_lit 0) .leaf)) (nat_lit 268505344) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268509184) (nat_lit 0) .leaf) (nat_lit 268566529) (nat_lit 0) .leaf)) (nat_lit
  268566544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268566784) (nat_lit 0) .leaf)
  (nat_lit 268570624) (nat_lit 0) .leaf) (nat_lit 269484033) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269484048) (nat_lit 0) .leaf) (nat_lit 269484049) (nat_lit 0) .leaf)))) (nat_lit
  269484064) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 269484288) (nat_lit 0)
  .leaf) (nat_lit 269484289) (nat_lit 0) (.node .leaf (nat_lit 269484304) (nat_lit 0) .leaf))
  (nat_lit 269484544) (nat_lit 0) (.node (.node .leaf (nat_lit 269488128) (nat_lit 0) .leaf)
  (nat_lit 269488144) (nat_lit 0) .leaf)) (nat_lit 269488384) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 269492224) (nat_lit 0) .leaf) (nat_lit 269549568) (nat_lit 0) .leaf) (nat_lit
  269549569) (nat_lit 0) (.node (.node .leaf (nat_lit 269549584) (nat_lit 0) .leaf) (nat_lit
  269549824) (nat_lit 0) .leaf))) (nat_lit 269553664) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 269615104) (nat_lit 0) .leaf) (nat_lit 270532609) (nat_lit 0) (.node .leaf
  (nat_lit 270532624) (nat_lit 0) .leaf)) (nat_lit 270532864) (nat_lit 0) (.node (.node .leaf
  (nat_lit 270536704) (nat_lit 0) .leaf) (nat_lit 270598144) (nat_lit 0) .leaf)) (nat_lit
  285212673) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285212688) (nat_lit 0) .leaf)
  (nat_lit 285212689) (nat_lit 0) .leaf) (nat_lit 285212704) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285212928) (nat_lit 0) .leaf) (nat_lit 285212929) (nat_lit 0) .leaf))))) (nat_lit
  285212944) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 285213184)
  (nat_lit 0) .leaf) (nat_lit 285216768) (nat_lit 0) (.node .leaf (nat_lit 285216784) (nat_lit 0)
  .leaf)) (nat_lit 285217024) (nat_lit 0) (.node (.node .leaf (nat_lit 285220864) (nat_lit 0)
  .leaf) (nat_lit 285278208) (nat_lit 0) .leaf)) (nat_lit 285278209) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 285278224) (nat_lit 0) .leaf) (nat_lit 285278464) (nat_lit 0) .leaf)
  (nat_lit 285282304) (nat_lit 0) (.node (.node .leaf (nat_lit 285343744) (nat_lit 0) .leaf)
  (nat_lit 286261248) (nat_lit 0) .leaf))) (nat_lit 286261249) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 286261264) (nat_lit 0) .leaf) (nat_lit 286261504) (nat_lit 0) (.node .leaf
  (nat_lit 286265344) (nat_lit 0) .leaf)) (nat_lit 286326784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 287309824) (nat_lit 0) .leaf) (nat_lit 301989889) (nat_lit 0) .leaf)) (nat_lit
  301989904) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 301990144) (nat_lit 0) .leaf)
  (nat_lit 301993984) (nat_lit 0) .leaf) (nat_lit 302055424) (nat_lit 0) (.node (.node .leaf
  (nat_lit 303038464) (nat_lit 0) .leaf) (nat_lit 536870913) (nat_lit 0) .leaf)))) (nat_lit
  536870928) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 536870929) (nat_lit 0)
  .leaf) (nat_lit 536870944) (nat_lit 0) (.node .leaf (nat_lit 536871168) (nat_lit 0) .leaf))
  (nat_lit 536871184) (nat_lit 0) (.node (.node .leaf (nat_lit 536871424) (nat_lit 0) .leaf)
  (nat_lit 536875008) (nat_lit 0) .leaf)) (nat_lit 536875024) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536875264) (nat_lit 0) .leaf) (nat_lit 536879104) (nat_lit 0) .leaf) (nat_lit
  536936448) (nat_lit 0) (.node (.node .leaf (nat_lit 536936464) (nat_lit 0) .leaf) (nat_lit
  536940544) (nat_lit 0) .leaf))) (nat_lit 537001984) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 537919488) (nat_lit 0) .leaf) (nat_lit 537919504) (nat_lit 0) (.node .leaf
  (nat_lit 537919744) (nat_lit 0) .leaf)) (nat_lit 537923584) (nat_lit 0) (.node (.node .leaf
  (nat_lit 537985024) (nat_lit 0) .leaf) (nat_lit 538968064) (nat_lit 0) .leaf)) (nat_lit
  553648128) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 553648144) (nat_lit 0) .leaf)
  (nat_lit 553648384) (nat_lit 0) .leaf) (nat_lit 553652224) (nat_lit 0) (.node (.node .leaf
  (nat_lit 554696704) (nat_lit 0) .leaf) (nat_lit 570425344) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E76 : List (List ℕ) := (keysK tE76).map (digsK 8)
/-- The rows of the class 76, with the losses. -/
def U76 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 0, 2], [0, 0, 0, 0, 1, 1, 1, -1, 1], [0, 1, 1, 0,
  0, 1, 0, -1, 1], [0, 1,
  1, 0, 1, 0, 1, -1, 1], [0, 1, 1, 0, 1, 1, 1, -2, 1], [1, 0, 0, 1, 0, 0, 1, -1, 1], [1, 0, 0, 1,
  1, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 1, 0,
  1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1,
  -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0,
  1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 76. -/
def S76 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 0, 3,
  1], [0, 0, 0, 0, 0, 3, 0, 1], [0, 0, 0,
  0, 3, 0, 0, 1], [0, 0, 0, 3, 0, 0, 0, 1], [0, 0, 3, 0, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 0, 1],
  [3, 0, 0, 0, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 0, 1, 2, 1], [0, 0, 0,
  0, 0, 2, 2, 1], [0, 0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 0, 2, 2, 0, 1], [0, 0, 0, 2, 0, 1, 0, 1],
  [0, 0, 0, 2, 0, 2, 0, 1], [0, 0, 2, 0, 0, 1, 0, 1], [0, 0, 2, 0, 0, 2, 0, 1], [0, 2, 0, 0, 0, 1,
  0, 1], [0, 2, 0, 0, 0, 2, 0, 1], [2, 0, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 0, 2, 0, 1]]), ([1, 1,
  1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 0, 2, 0,
  2, 1], [0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 2, 0, 0, 1, 1], [0, 0, 0, 2, 0, 0, 2, 1], [0, 0, 1,
  0, 0, 1, 1, 1], [0, 0, 2, 0, 0, 0, 1, 1], [0, 0, 2, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 1, 1, 1],
  [0, 2, 0, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 0, 0,
  1, 1], [2, 0, 0, 0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 2, 1], [0,
  0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 0, 1, 2,
  1], [0, 0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 0, 0, 1, 2, 1], [0, 1, 0, 0, 0, 2, 1, 1], [1, 0, 0, 0,
  0, 1, 2, 1], [1, 0, 0, 0, 0, 2, 1, 1]]), ([0, 0, 0, 0, 1, 1, 1, -1, 1], [[0, 0, 0, 2, 1, 0, 0,
  1], [0, 0, 0, 3, 0, 0, 1, 1], [0, 0, 0, 3, 0, 1, 0, 1], [0, 0, 0, 3, 1, 0, 0, 1], [0, 0, 2, 0,
  1, 0, 0, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 3, 0, 0, 1, 0, 1], [0, 0, 3, 0, 1, 0, 0, 1], [0,
  2, 0, 0, 1, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 0,
  1], [2, 0, 0, 0, 1, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1, 1], [3, 0, 0, 0, 0, 1, 0, 1], [3, 0, 0, 0,
  1, 0, 0, 1]]), ([0, 1, 1, 0, 1, 0, 1, -1, 1], [[0, 0, 0, 1, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 0,
  1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1, 0, 2, 0, 1], [0, 0, 1, 2, 0, 1, 0, 1], [0, 1, 0, 1,
  0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1], [0, 1, 0, 2, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1,
  0, 0, 0, 1, 2, 0, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1], [1, 1, 0, 0, 0, 1, 0,
  1], [1, 1, 0, 0, 0, 2, 0, 1], [2, 0, 1, 0, 0, 1, 0, 1], [2, 1, 0, 0, 0, 1, 0, 1]]), ([1, 0, 0,
  1, 1, 1, 0, -1, 1], [[0, 0, 1, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, 0, 2, 1], [0, 0, 1, 1, 0, 0, 1,
  1], [0, 0, 1, 1, 0, 0, 2, 1], [0, 0, 2, 1, 0, 0, 1, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0,
  1, 0, 2, 1], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 2, 1], [0, 2, 0, 1, 0, 0, 1, 1], [1,
  0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 2, 1], [1, 0, 2, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1,
  1], [1, 1, 0, 0, 0, 0, 2, 1], [1, 2, 0, 0, 0, 0, 1, 1]]), ([0, 1, 1, 0, 1, 1, 1, -2, 1], [[0, 0,
  0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 2, 0, 0, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 0, 2, 1, 1, 0, 1],
  [0, 0, 0, 2, 2, 0, 0, 1], [0, 0, 1, 1, 1, 0, 0, 1], [0, 0, 1, 2, 0, 0, 1, 1], [0, 0, 1, 2, 1, 0,
  0, 1], [0, 1, 0, 1, 1, 0, 0, 1], [0, 1, 0, 2, 0, 0, 1, 1], [0, 1, 0, 2, 1, 0, 0, 1], [1, 0, 0,
  0, 1, 0, 1, 1], [1, 0, 0, 0, 2, 0, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 0, 1],
  [2, 0, 0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 0, 2, 0, 0, 1], [2, 0, 1, 0, 0, 0,
  1, 1], [2, 0, 1, 0, 1, 0, 0, 1], [2, 1, 0, 0, 0, 0, 1, 1], [2, 1, 0, 0, 1, 0, 0, 1]]), ([0, 1,
  1, 0, 0, 1, 0, -1, 1], [[0, 0, 0, 0, 3, 1, 0, 1], [0, 0, 1, 0, 2, 0, 0, 1], [0, 0, 1, 0, 3, 0,
  0, 1], [0, 1, 0, 0, 2, 0, 0, 1], [0, 1, 0, 0, 3, 0, 0, 1]]), ([-2, 0, 0, -1, 0, 0, 0, 2], [[1,
  0, 0, 0, 2, 1, 0, 1], [1, 0, 1, 0, 2, 0, 0, 1], [1, 0, 2, 0, 0, 1, 0, 1], [1, 0, 2, 0, 1, 0, 0,
  1], [1, 1, 0, 0, 2, 0, 0, 1], [1, 2, 0, 0, 0, 1, 0, 1], [1, 2, 0, 0, 1, 0, 0, 1]]), ([1, 0, 0,
  1, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 2, 0, 0, 1, 1, 1], [0, 0, 2, 0, 1, 0, 1,
  1], [0, 0, 2, 0, 2, 0, 0, 1], [0, 0, 2, 1, 0, 1, 0, 1], [0, 0, 2, 1, 1, 0, 0, 1], [0, 1, 0, 0,
  1, 1, 0, 1], [0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 0, 1, 0, 1, 1], [0, 2, 0, 0, 2, 0, 0, 1], [0,
  2, 0, 1, 0, 1, 0, 1], [0, 2, 0, 1, 1, 0, 0, 1]]), ([1, 0, 0, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0,
  2, 1, 1, 1], [0, 0, 0, 1, 2, 1, 0, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0, 1, 1, 2, 0, 0, 1], [0,
  1, 0, 0, 2, 0, 1, 1], [0, 1, 0, 1, 2, 0, 0, 1]])]
theorem ok76 : FacetFamily.Ok 7 (A76.map fun a => (a, 1)) U76 ![34, 52, 52, 50, 57, 66, 68] 100 4
  S76 :=
  by decide +kernel
/-- The facet family of the class 76. -/
noncomputable def F76 : FacetFamily 7 := FacetFamily.ofCheck (A76.map fun a => (a, 1)) U76 _ _ 4
  S76 ok76
/-- The packed raises of the exponents. -/
def As76 : List ℕ := [(nat_lit 80281383131465413300224), (nat_lit 85003749633099770700032),
  (nat_lit
  75854164553775120912384), (nat_lit 80576531055409478312192), (nat_lit 76149312477719185924352),
  (nat_lit 4741966149624799432705), (nat_lit 9464332651259156832513), (nat_lit
  314747571934507044865), (nat_lit 5037114073568864444673), (nat_lit 609895495878572056833),
  (nat_lit 4760412912463507361792), (nat_lit 333194334773214973952), (nat_lit
  80282536071735017545744), (nat_lit 75855317494044725157904), (nat_lit 4743119089894403678225),
  (nat_lit 315900512204111290385), (nat_lit 80280302267481829933312), (nat_lit
  85002668769116187333120), (nat_lit 75853083689791537545472), (nat_lit 80575450191425894945280),
  (nat_lit 76148231613735602557440), (nat_lit 4740885285641216065793), (nat_lit
  9463251787275573465601), (nat_lit 313666707950923677953), (nat_lit 5036033209585281077761),
  (nat_lit 608814631894988689921), (nat_lit 4759332048479923994880), (nat_lit
  332113470789631607040), (nat_lit 75559088706117076779024), (nat_lit 80281455207751434178832),
  (nat_lit 75854236630061141790992), (nat_lit 19671724276462911505), (nat_lit
  4742038225910820311313), (nat_lit 314819648220527923473), (nat_lit 38118487115170840592),
  (nat_lit 75560241646386681024544), (nat_lit 20824664546067157025), (nat_lit
  80280374343767850811920), (nat_lit 75853155766077558424080), (nat_lit 4740957361927236944401),
  (nat_lit 313738784236944556561), (nat_lit 75559160782403097657632), (nat_lit
  19743800562483790113), (nat_lit 80280234712456611500032), (nat_lit 85002601214090968899840),
  (nat_lit 75853016134766319112192), (nat_lit 80575382636400676512000), (nat_lit
  76148164058710384124160), (nat_lit 4740817730615997632513), (nat_lit 9463184232250355032321),
  (nat_lit 313599152925705244673), (nat_lit 5035965654560062644481), (nat_lit
  608747076869770256641), (nat_lit 4759264493454705561600), (nat_lit 332045915764413173760),
  (nat_lit 4723523908046893948946), (nat_lit 80281387652726215745552), (nat_lit
  9445890409681251348754), (nat_lit 296305330356601561106), (nat_lit 75854169075035923357712),
  (nat_lit 5018671831990958960914), (nat_lit 591453254300666573074), (nat_lit
  4741970670885601878033), (nat_lit 314752093195309490193), (nat_lit 4724676848316498194466),
  (nat_lit 297458270626205806626), (nat_lit 75557940287108274978832), (nat_lit
  4722443044063310582034), (nat_lit 80280306788742632378640), (nat_lit 9444809545697667981842),
  (nat_lit 295224466373018194194), (nat_lit 75853088211052339990800), (nat_lit
  5017590968007375594002), (nat_lit 590372390317083206162), (nat_lit 18523305267661111313),
  (nat_lit 4740889806902018511121), (nat_lit 313671229211726123281), (nat_lit
  36970068106369040400), (nat_lit 1229482698557427746), (nat_lit 75559093227377879224352),
  (nat_lit 4723595984332914827554), (nat_lit 296377406642622439714), (nat_lit
  19676245537265356833), (nat_lit 2382422968161673266), (nat_lit 75558012363394295857440),
  (nat_lit 4722515120349331460642), (nat_lit 295296542659039072802), (nat_lit
  18595381553681989921), (nat_lit 1301558984578306354), (nat_lit 80280239233717413945360),
  (nat_lit 75853020656027121557520), (nat_lit 4740822251876800077841), (nat_lit
  313603674186507690001), (nat_lit 4723528429307696394274), (nat_lit 296309851617404006434),
  (nat_lit 75557944808369077424160), (nat_lit 4722447565324113027362), (nat_lit
  295228987633820639522), (nat_lit 18527826528463556641), (nat_lit 1234003959359873074)]
/-- The packed raises of all exponents. -/
def Es76 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 80281383131465413300224)), ((nat_lit 0),
  (nat_lit
  85003749633099770700032)), ((nat_lit 0), (nat_lit 75854164553775120912384)), ((nat_lit 0),
  (nat_lit 80576531055409478312192)), ((nat_lit 0), (nat_lit 76149312477719185924352)), ((nat_lit
  0), (nat_lit 4741966149624799432705)), ((nat_lit 0), (nat_lit 9464332651259156832513)),
  ((nat_lit 0), (nat_lit 314747571934507044865)), ((nat_lit 0), (nat_lit 5037114073568864444673)),
  ((nat_lit 0), (nat_lit 609895495878572056833)), ((nat_lit 0), (nat_lit 4760412912463507361792)),
  ((nat_lit 0), (nat_lit 333194334773214973952)), ((nat_lit 0), (nat_lit
  80282536071735017545744)), ((nat_lit 0), (nat_lit 75855317494044725157904)), ((nat_lit 0),
  (nat_lit 4743119089894403678225)), ((nat_lit 0), (nat_lit 315900512204111290385)), ((nat_lit 0),
  (nat_lit 80280302267481829933312)), ((nat_lit 0), (nat_lit 85002668769116187333120)), ((nat_lit
  0), (nat_lit 75853083689791537545472)), ((nat_lit 0), (nat_lit 80575450191425894945280)),
  ((nat_lit 0), (nat_lit 76148231613735602557440)), ((nat_lit 0), (nat_lit
  4740885285641216065793)), ((nat_lit 0), (nat_lit 9463251787275573465601)), ((nat_lit 0),
  (nat_lit 313666707950923677953)), ((nat_lit 0), (nat_lit 5036033209585281077761)), ((nat_lit 0),
  (nat_lit 608814631894988689921)), ((nat_lit 0), (nat_lit 4759332048479923994880)), ((nat_lit 0),
  (nat_lit 332113470789631607040)), ((nat_lit 0), (nat_lit 75559088706117076779024)), ((nat_lit
  0), (nat_lit 80281455207751434178832)), ((nat_lit 0), (nat_lit 75854236630061141790992)),
  ((nat_lit 0), (nat_lit 19671724276462911505)), ((nat_lit 0), (nat_lit 4742038225910820311313)),
  ((nat_lit 0), (nat_lit 314819648220527923473)), ((nat_lit 0), (nat_lit 38118487115170840592)),
  ((nat_lit 0), (nat_lit 75560241646386681024544)), ((nat_lit 0), (nat_lit 20824664546067157025)),
  ((nat_lit 0), (nat_lit 80280374343767850811920)), ((nat_lit 0), (nat_lit
  75853155766077558424080)), ((nat_lit 0), (nat_lit 4740957361927236944401)), ((nat_lit 0),
  (nat_lit 313738784236944556561)), ((nat_lit 0), (nat_lit 75559160782403097657632)), ((nat_lit
  0), (nat_lit 19743800562483790113)), ((nat_lit 0), (nat_lit 80280234712456611500032)), ((nat_lit
  0), (nat_lit 85002601214090968899840)), ((nat_lit 0), (nat_lit 75853016134766319112192)),
  ((nat_lit 0), (nat_lit 80575382636400676512000)), ((nat_lit 0), (nat_lit
  76148164058710384124160)), ((nat_lit 0), (nat_lit 4740817730615997632513)), ((nat_lit 0),
  (nat_lit 9463184232250355032321)), ((nat_lit 0), (nat_lit 313599152925705244673)), ((nat_lit 0),
  (nat_lit 5035965654560062644481)), ((nat_lit 0), (nat_lit 608747076869770256641)), ((nat_lit 0),
  (nat_lit 4759264493454705561600)), ((nat_lit 0), (nat_lit 332045915764413173760)), ((nat_lit 0),
  (nat_lit 4723523908046893948946)), ((nat_lit 0), (nat_lit 80281387652726215745552)), ((nat_lit
  0), (nat_lit 9445890409681251348754)), ((nat_lit 0), (nat_lit 296305330356601561106)), ((nat_lit
  0), (nat_lit 75854169075035923357712)), ((nat_lit 0), (nat_lit 5018671831990958960914)),
  ((nat_lit 0), (nat_lit 591453254300666573074)), ((nat_lit 0), (nat_lit 4741970670885601878033)),
  ((nat_lit 0), (nat_lit 314752093195309490193)), ((nat_lit 0), (nat_lit 4724676848316498194466)),
  ((nat_lit 0), (nat_lit 297458270626205806626)), ((nat_lit 0), (nat_lit
  75557940287108274978832)), ((nat_lit 0), (nat_lit 4722443044063310582034)), ((nat_lit 0),
  (nat_lit 80280306788742632378640)), ((nat_lit 0), (nat_lit 9444809545697667981842)), ((nat_lit
  0), (nat_lit 295224466373018194194)), ((nat_lit 0), (nat_lit 75853088211052339990800)),
  ((nat_lit 0), (nat_lit 5017590968007375594002)), ((nat_lit 0), (nat_lit 590372390317083206162)),
  ((nat_lit 0), (nat_lit 18523305267661111313)), ((nat_lit 0), (nat_lit 4740889806902018511121)),
  ((nat_lit 0), (nat_lit 313671229211726123281)), ((nat_lit 0), (nat_lit 36970068106369040400)),
  ((nat_lit 0), (nat_lit 1229482698557427746)), ((nat_lit 0), (nat_lit 75559093227377879224352)),
  ((nat_lit 0), (nat_lit 4723595984332914827554)), ((nat_lit 0), (nat_lit 296377406642622439714)),
  ((nat_lit 0), (nat_lit 19676245537265356833)), ((nat_lit 0), (nat_lit 2382422968161673266)),
  ((nat_lit 0), (nat_lit 75558012363394295857440)), ((nat_lit 0), (nat_lit
  4722515120349331460642)), ((nat_lit 0), (nat_lit 295296542659039072802)), ((nat_lit 0), (nat_lit
  18595381553681989921)), ((nat_lit 0), (nat_lit 1301558984578306354)), ((nat_lit 0), (nat_lit
  80280239233717413945360)), ((nat_lit 0), (nat_lit 75853020656027121557520)), ((nat_lit 0),
  (nat_lit 4740822251876800077841)), ((nat_lit 0), (nat_lit 313603674186507690001)), ((nat_lit 0),
  (nat_lit 4723528429307696394274)), ((nat_lit 0), (nat_lit 296309851617404006434)), ((nat_lit 0),
  (nat_lit 75557944808369077424160)), ((nat_lit 0), (nat_lit 4722447565324113027362)), ((nat_lit
  0), (nat_lit 295228987633820639522)), ((nat_lit 0), (nat_lit 18527826528463556641)), ((nat_lit
  0), (nat_lit 1234003959359873074)), ((nat_lit 268435456), (nat_lit 80280230209960807502080)),
  ((nat_lit 268435456), (nat_lit 85002596711595164901888)), ((nat_lit 268435456), (nat_lit
  75853011632270515114240)), ((nat_lit 268435456), (nat_lit 80575378133904872514048)), ((nat_lit
  268435456), (nat_lit 76148159556214580126208)), ((nat_lit 268435456), (nat_lit
  4740813228120193634561)), ((nat_lit 268435456), (nat_lit 9463179729754551034369)), ((nat_lit
  268435456), (nat_lit 313594650429901246721)), ((nat_lit 268435456), (nat_lit
  5035961152064258646529)), ((nat_lit 268435456), (nat_lit 608742574373966258689)), ((nat_lit
  268435456), (nat_lit 4759259990958901563648)), ((nat_lit 268435456), (nat_lit
  332041413268609175808)), ((nat_lit 268435456), (nat_lit 75559016648596054347792)), ((nat_lit
  268435456), (nat_lit 4723519405551089950994)), ((nat_lit 268435456), (nat_lit
  80281383150230411747600)), ((nat_lit 268435456), (nat_lit 9445885907185447350802)), ((nat_lit
  268435456), (nat_lit 296300827860797563154)), ((nat_lit 268435456), (nat_lit
  75854164572540119359760)), ((nat_lit 268435456), (nat_lit 5018667329495154962962)), ((nat_lit
  268435456), (nat_lit 591448751804862575122)), ((nat_lit 268435456), (nat_lit
  19599666755440480273)), ((nat_lit 268435456), (nat_lit 4741966168389797880081)), ((nat_lit
  268435456), (nat_lit 314747590699505492241)), ((nat_lit 268435456), (nat_lit
  38046429594148409360)), ((nat_lit 268435456), (nat_lit 75560169588865658593312)), ((nat_lit
  268435456), (nat_lit 4724672345820694196514)), ((nat_lit 268435456), (nat_lit
  297453768130401808674)), ((nat_lit 268435456), (nat_lit 20752607025044725793)), ((nat_lit
  268435456), (nat_lit 75557935784612470980880)), ((nat_lit 268435456), (nat_lit
  4722438541567506584082)), ((nat_lit 268435456), (nat_lit 80280302286246828380688)), ((nat_lit
  268435456), (nat_lit 9444805043201863983890)), ((nat_lit 268435456), (nat_lit
  295219963877214196242)), ((nat_lit 268435456), (nat_lit 75853083708556535992848)), ((nat_lit
  268435456), (nat_lit 5017586465511571596050)), ((nat_lit 268435456), (nat_lit
  590367887821279208210)), ((nat_lit 268435456), (nat_lit 18518802771857113361)), ((nat_lit
  268435456), (nat_lit 4740885304406214513169)), ((nat_lit 268435456), (nat_lit
  313666726715922125329)), ((nat_lit 268435456), (nat_lit 36965565610565042448)), ((nat_lit
  268435456), (nat_lit 1224980202753429794)), ((nat_lit 268435456), (nat_lit
  75559088724882075226400)), ((nat_lit 268435456), (nat_lit 4723591481837110829602)), ((nat_lit
  268435456), (nat_lit 296372904146818441762)), ((nat_lit 268435456), (nat_lit
  19671743041461358881)), ((nat_lit 268435456), (nat_lit 2377920472357675314)), ((nat_lit
  268435456), (nat_lit 75558007860898491859488)), ((nat_lit 268435456), (nat_lit
  4722510617853527462690)), ((nat_lit 268435456), (nat_lit 295292040163235074850)), ((nat_lit
  268435456), (nat_lit 18590879057877991969)), ((nat_lit 268435456), (nat_lit
  1297056488774308402)), ((nat_lit 268435456), (nat_lit 75557868229587252547600)), ((nat_lit
  268435456), (nat_lit 4722370986542288150802)), ((nat_lit 268435456), (nat_lit
  80280234731221609947408)), ((nat_lit 268435456), (nat_lit 9444737488176645550610)), ((nat_lit
  268435456), (nat_lit 295152408851995762962)), ((nat_lit 268435456), (nat_lit
  75853016153531317559568)), ((nat_lit 268435456), (nat_lit 5017518910486353162770)), ((nat_lit
  268435456), (nat_lit 590300332796060774930)), ((nat_lit 268435456), (nat_lit
  18451247746638680081)), ((nat_lit 268435456), (nat_lit 4740817749380996079889)), ((nat_lit
  268435456), (nat_lit 313599171690703692049)), ((nat_lit 268435456), (nat_lit
  36898010585346609168)), ((nat_lit 268435456), (nat_lit 1157425177534996514)), ((nat_lit
  268435456), (nat_lit 75559021169856856793120)), ((nat_lit 268435456), (nat_lit
  4723523926811892396322)), ((nat_lit 268435456), (nat_lit 296305349121600008482)), ((nat_lit
  268435456), (nat_lit 19604188016242925601)), ((nat_lit 268435456), (nat_lit
  2310365447139242034)), ((nat_lit 268435456), (nat_lit 76561193951629602)), ((nat_lit 268435456),
  (nat_lit 75557940305873273426208)), ((nat_lit 268435456), (nat_lit 4722443062828309029410)),
  ((nat_lit 268435456), (nat_lit 295224485138016641570)), ((nat_lit 268435456), (nat_lit
  18523324032659558689)), ((nat_lit 268435456), (nat_lit 1229501463555875122)), ((nat_lit
  268435456), (nat_lit 148637479972508210)), ((nat_lit 268435456), (nat_lit
  75557872750848054992928)), ((nat_lit 268435456), (nat_lit 4722375507803090596130)), ((nat_lit
  268435456), (nat_lit 295156930112798208290)), ((nat_lit 268435456), (nat_lit
  18455769007441125409)), ((nat_lit 268435456), (nat_lit 1161946438337441842)), ((nat_lit
  268435456), (nat_lit 81082454754074930)), ((nat_lit 536870912), (nat_lit
  75557863727091448549648)), ((nat_lit 536870912), (nat_lit 4722366484046484152850)), ((nat_lit
  536870912), (nat_lit 80280230228725805949456)), ((nat_lit 536870912), (nat_lit
  9444732985680841552658)), ((nat_lit 536870912), (nat_lit 295147906356191765010)), ((nat_lit
  536870912), (nat_lit 5017514407990549164818)), ((nat_lit 536870912), (nat_lit
  590295830300256776978)), ((nat_lit 536870912), (nat_lit 18446745250834682129)), ((nat_lit
  536870912), (nat_lit 4740813246885192081937)), ((nat_lit 536870912), (nat_lit
  313594669194899694097)), ((nat_lit 536870912), (nat_lit 36893508089542611216)), ((nat_lit
  536870912), (nat_lit 1152922681730998562)), ((nat_lit 536870912), (nat_lit
  4723519424316088398370)), ((nat_lit 536870912), (nat_lit 19599685520438927649)), ((nat_lit
  536870912), (nat_lit 2305862951335244082)), ((nat_lit 536870912), (nat_lit 72058698147631650)),
  ((nat_lit 536870912), (nat_lit 4722438560332505031458)), ((nat_lit 536870912), (nat_lit
  295219982642212643618)), ((nat_lit 536870912), (nat_lit 18518821536855560737)), ((nat_lit
  536870912), (nat_lit 1224998967751877170)), ((nat_lit 536870912), (nat_lit 144134984168510258)),
  ((nat_lit 536870912), (nat_lit 4503672929198370)), ((nat_lit 536870912), (nat_lit
  4722371005307286598178)), ((nat_lit 536870912), (nat_lit 295152427616994210338)), ((nat_lit
  536870912), (nat_lit 18451266511637127457)), ((nat_lit 536870912), (nat_lit 76579958950076978)),
  ((nat_lit 536870912), (nat_lit 9024933731643698))]
/-- The packed raises of the exponents of numerators. -/
def Et76 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 80280230209960807502080)), ((nat_lit
  268435456), (nat_lit
  85002596711595164901888)), ((nat_lit 268435456), (nat_lit 75853011632270515114240)), ((nat_lit
  268435456), (nat_lit 80575378133904872514048)), ((nat_lit 268435456), (nat_lit
  76148159556214580126208)), ((nat_lit 268435456), (nat_lit 4740813228120193634561)), ((nat_lit
  268435456), (nat_lit 9463179729754551034369)), ((nat_lit 268435456), (nat_lit
  313594650429901246721)), ((nat_lit 268435456), (nat_lit 5035961152064258646529)), ((nat_lit
  268435456), (nat_lit 608742574373966258689)), ((nat_lit 268435456), (nat_lit
  4759259990958901563648)), ((nat_lit 268435456), (nat_lit 332041413268609175808)), ((nat_lit
  268435456), (nat_lit 75559016648596054347792)), ((nat_lit 268435456), (nat_lit
  4723519405551089950994)), ((nat_lit 268435456), (nat_lit 80281383150230411747600)), ((nat_lit
  268435456), (nat_lit 9445885907185447350802)), ((nat_lit 268435456), (nat_lit
  296300827860797563154)), ((nat_lit 268435456), (nat_lit 75854164572540119359760)), ((nat_lit
  268435456), (nat_lit 5018667329495154962962)), ((nat_lit 268435456), (nat_lit
  591448751804862575122)), ((nat_lit 268435456), (nat_lit 19599666755440480273)), ((nat_lit
  268435456), (nat_lit 4741966168389797880081)), ((nat_lit 268435456), (nat_lit
  314747590699505492241)), ((nat_lit 268435456), (nat_lit 38046429594148409360)), ((nat_lit
  268435456), (nat_lit 75560169588865658593312)), ((nat_lit 268435456), (nat_lit
  4724672345820694196514)), ((nat_lit 268435456), (nat_lit 297453768130401808674)), ((nat_lit
  268435456), (nat_lit 20752607025044725793)), ((nat_lit 268435456), (nat_lit
  75557935784612470980880)), ((nat_lit 268435456), (nat_lit 4722438541567506584082)), ((nat_lit
  268435456), (nat_lit 80280302286246828380688)), ((nat_lit 268435456), (nat_lit
  9444805043201863983890)), ((nat_lit 268435456), (nat_lit 295219963877214196242)), ((nat_lit
  268435456), (nat_lit 75853083708556535992848)), ((nat_lit 268435456), (nat_lit
  5017586465511571596050)), ((nat_lit 268435456), (nat_lit 590367887821279208210)), ((nat_lit
  268435456), (nat_lit 18518802771857113361)), ((nat_lit 268435456), (nat_lit
  4740885304406214513169)), ((nat_lit 268435456), (nat_lit 313666726715922125329)), ((nat_lit
  268435456), (nat_lit 36965565610565042448)), ((nat_lit 268435456), (nat_lit
  1224980202753429794)), ((nat_lit 268435456), (nat_lit 75559088724882075226400)), ((nat_lit
  268435456), (nat_lit 4723591481837110829602)), ((nat_lit 268435456), (nat_lit
  296372904146818441762)), ((nat_lit 268435456), (nat_lit 19671743041461358881)), ((nat_lit
  268435456), (nat_lit 2377920472357675314)), ((nat_lit 268435456), (nat_lit
  75558007860898491859488)), ((nat_lit 268435456), (nat_lit 4722510617853527462690)), ((nat_lit
  268435456), (nat_lit 295292040163235074850)), ((nat_lit 268435456), (nat_lit
  18590879057877991969)), ((nat_lit 268435456), (nat_lit 1297056488774308402)), ((nat_lit
  268435456), (nat_lit 75557868229587252547600)), ((nat_lit 268435456), (nat_lit
  4722370986542288150802)), ((nat_lit 268435456), (nat_lit 80280234731221609947408)), ((nat_lit
  268435456), (nat_lit 9444737488176645550610)), ((nat_lit 268435456), (nat_lit
  295152408851995762962)), ((nat_lit 268435456), (nat_lit 75853016153531317559568)), ((nat_lit
  268435456), (nat_lit 5017518910486353162770)), ((nat_lit 268435456), (nat_lit
  590300332796060774930)), ((nat_lit 268435456), (nat_lit 18451247746638680081)), ((nat_lit
  268435456), (nat_lit 4740817749380996079889)), ((nat_lit 268435456), (nat_lit
  313599171690703692049)), ((nat_lit 268435456), (nat_lit 36898010585346609168)), ((nat_lit
  268435456), (nat_lit 1157425177534996514)), ((nat_lit 268435456), (nat_lit
  75559021169856856793120)), ((nat_lit 268435456), (nat_lit 4723523926811892396322)), ((nat_lit
  268435456), (nat_lit 296305349121600008482)), ((nat_lit 268435456), (nat_lit
  19604188016242925601)), ((nat_lit 268435456), (nat_lit 2310365447139242034)), ((nat_lit
  268435456), (nat_lit 76561193951629602)), ((nat_lit 268435456), (nat_lit
  75557940305873273426208)), ((nat_lit 268435456), (nat_lit 4722443062828309029410)), ((nat_lit
  268435456), (nat_lit 295224485138016641570)), ((nat_lit 268435456), (nat_lit
  18523324032659558689)), ((nat_lit 268435456), (nat_lit 1229501463555875122)), ((nat_lit
  268435456), (nat_lit 148637479972508210)), ((nat_lit 268435456), (nat_lit
  75557872750848054992928)), ((nat_lit 268435456), (nat_lit 4722375507803090596130)), ((nat_lit
  268435456), (nat_lit 295156930112798208290)), ((nat_lit 268435456), (nat_lit
  18455769007441125409)), ((nat_lit 268435456), (nat_lit 1161946438337441842)), ((nat_lit
  268435456), (nat_lit 81082454754074930)), ((nat_lit 536870912), (nat_lit
  75557863727091448549648)), ((nat_lit 536870912), (nat_lit 4722366484046484152850)), ((nat_lit
  536870912), (nat_lit 80280230228725805949456)), ((nat_lit 536870912), (nat_lit
  9444732985680841552658)), ((nat_lit 536870912), (nat_lit 295147906356191765010)), ((nat_lit
  536870912), (nat_lit 5017514407990549164818)), ((nat_lit 536870912), (nat_lit
  590295830300256776978)), ((nat_lit 536870912), (nat_lit 18446745250834682129)), ((nat_lit
  536870912), (nat_lit 4740813246885192081937)), ((nat_lit 536870912), (nat_lit
  313594669194899694097)), ((nat_lit 536870912), (nat_lit 36893508089542611216)), ((nat_lit
  536870912), (nat_lit 1152922681730998562)), ((nat_lit 536870912), (nat_lit
  4723519424316088398370)), ((nat_lit 536870912), (nat_lit 19599685520438927649)), ((nat_lit
  536870912), (nat_lit 2305862951335244082)), ((nat_lit 536870912), (nat_lit 72058698147631650)),
  ((nat_lit 536870912), (nat_lit 4722438560332505031458)), ((nat_lit 536870912), (nat_lit
  295219982642212643618)), ((nat_lit 536870912), (nat_lit 18518821536855560737)), ((nat_lit
  536870912), (nat_lit 1224998967751877170)), ((nat_lit 536870912), (nat_lit 144134984168510258)),
  ((nat_lit 536870912), (nat_lit 4503672929198370)), ((nat_lit 536870912), (nat_lit
  4722371005307286598178)), ((nat_lit 536870912), (nat_lit 295152427616994210338)), ((nat_lit
  536870912), (nat_lit 18451266511637127457)), ((nat_lit 536870912), (nat_lit 76579958950076978)),
  ((nat_lit 536870912), (nat_lit 9024933731643698))]
/-- The rows as pairs of natural numbers. -/
def V76 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C76 : Cols := ⟨[(nat_lit 1569275433846670190957619427149236072234672251202512617470), (nat_lit
  1532495540865888857030418374469776210956462187349016576), (nat_lit
  1496577676626843260311920588168501149850740089421824), (nat_lit
  1461501637329574989551004300925366409742436532223), (nat_lit
  1427247691378031228377754178531760423565263872), (nat_lit
  1393795246979510026665226369310904630117376), (nat_lit
  1359801537763421512907379883283677447168), (nat_lit 5313015222717470547707361157060754434),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  75557863744679321796606), (nat_lit 4722366501634357399808), (nat_lit 295147923944065011968),
  (nat_lit 18446762838707929087), (nat_lit 1152940269604245520), (nat_lit 72076286020878608),
  (nat_lit 4521260802445328), (nat_lit 0), (nat_lit 18764998447376)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 55117870141710),
  (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
