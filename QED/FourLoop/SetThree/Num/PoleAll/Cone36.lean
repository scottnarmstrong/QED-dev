/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 69 to 69 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 69: 7 lines -/

/-- The exponents of the class 69. -/
noncomputable def A69 : List (List ℕ) := [(nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833),
  (nat_lit 1048849), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114129),
  (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 16777233), (nat_lit 16777249),
  (nat_lit 16777473), (nat_lit 16777489), (nat_lit 16777729), (nat_lit 16781328), (nat_lit
  16781344), (nat_lit 16781568), (nat_lit 16781584), (nat_lit 16781824), (nat_lit 16785424),
  (nat_lit 16785664), (nat_lit 16842753), (nat_lit 16842768), (nat_lit 16842769), (nat_lit
  16842784), (nat_lit 16843008), (nat_lit 16843009), (nat_lit 16843024), (nat_lit 16843264),
  (nat_lit 16846848), (nat_lit 16846864), (nat_lit 16847104), (nat_lit 16850944), (nat_lit
  16908289), (nat_lit 16908304), (nat_lit 16908544), (nat_lit 16912384), (nat_lit 17825793),
  (nat_lit 17825808), (nat_lit 17825809), (nat_lit 17825824), (nat_lit 17826048), (nat_lit
  17826049), (nat_lit 17826064), (nat_lit 17826304), (nat_lit 17829888), (nat_lit 17829904),
  (nat_lit 17830144), (nat_lit 17833984), (nat_lit 17891329), (nat_lit 17891344), (nat_lit
  17891584), (nat_lit 17895424), (nat_lit 33554449), (nat_lit 33554689), (nat_lit 33558544),
  (nat_lit 33558784), (nat_lit 33619969), (nat_lit 33619984), (nat_lit 33620224), (nat_lit
  33624064), (nat_lit 34603009), (nat_lit 34603024), (nat_lit 34603264), (nat_lit 34607104)].map
  (digsK 7)
/-- The exponents of the class 69 with the total power of the variables off the face, packed. -/
def tE69 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1048593) (nat_lit 0)
  .leaf) (nat_lit 1048609) (nat_lit 0) (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf)) (nat_lit
  1048849) (nat_lit 0) (.node (.node .leaf (nat_lit 1049089) (nat_lit 0) .leaf) (nat_lit 1052688)
  (nat_lit 0) .leaf)) (nat_lit 1052704) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052928)
  (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) .leaf)))
  (nat_lit 1114113) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1114128) (nat_lit 0)
  .leaf) (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) .leaf)) (nat_lit 1114384)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node (.node .leaf (nat_lit 1118464) (nat_lit
  0) .leaf) (nat_lit 1122304) (nat_lit 0) .leaf)))) (nat_lit 1179649) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0)
  .leaf) (nat_lit 1183744) (nat_lit 0) (.node (.node .leaf (nat_lit 16777233) (nat_lit 0) .leaf)
  (nat_lit 16777249) (nat_lit 0) .leaf)) (nat_lit 16777473) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16777489) (nat_lit 0) .leaf) (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit 16781328)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit 16781568)
  (nat_lit 0) .leaf))) (nat_lit 16781584) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16781824) (nat_lit 0) .leaf) (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit
  0) (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842768) (nat_lit 0)
  .leaf)) (nat_lit 16842769) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842784) (nat_lit 0)
  .leaf) (nat_lit 16843008) (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16843264) (nat_lit 0) .leaf))))) (nat_lit
  16846848) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16846864)
  (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) .leaf))
  (nat_lit 16908544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf)
  (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) .leaf))) (nat_lit 17826048)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit
  17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) (.node (.node .leaf (nat_lit
  17829888) (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit
  0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node (.node .leaf (nat_lit 17891584) (nat_lit 0)
  .leaf) (nat_lit 17895424) (nat_lit 0) .leaf)))) (nat_lit 33554449) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0)
  .leaf) (nat_lit 33558784) (nat_lit 0) (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf)
  (nat_lit 33619984) (nat_lit 0) .leaf)) (nat_lit 33620224) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) .leaf) (nat_lit 34603024)
  (nat_lit 0) (.node (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit 34607104)
  (nat_lit 0) .leaf))) (nat_lit 268435473) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  268435489) (nat_lit 0) .leaf) (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435729)
  (nat_lit 0) (.node (.node .leaf (nat_lit 268435969) (nat_lit 0) .leaf) (nat_lit 268439568)
  (nat_lit 0) .leaf)) (nat_lit 268439584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  268439808) (nat_lit 0) .leaf) (nat_lit 268439824) (nat_lit 0) .leaf) (nat_lit 268440064)
  (nat_lit 0) (.node (.node .leaf (nat_lit 268443664) (nat_lit 0) .leaf) (nat_lit 268443904)
  (nat_lit 0) .leaf)))))) (nat_lit 268500993) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 268501008) (nat_lit 0) .leaf) (nat_lit 268501009) (nat_lit 0)
  .leaf) (nat_lit 268501024) (nat_lit 0) (.node (.node .leaf (nat_lit 268501248) (nat_lit 0)
  .leaf) (nat_lit 268501249) (nat_lit 0) .leaf)) (nat_lit 268501264) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 268501504) (nat_lit 0) .leaf) (nat_lit 268505088) (nat_lit 0) .leaf)
  (nat_lit 268505104) (nat_lit 0) (.node (.node .leaf (nat_lit 268505344) (nat_lit 0) .leaf)
  (nat_lit 268509184) (nat_lit 0) .leaf))) (nat_lit 268566529) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 268566544) (nat_lit 0) .leaf) (nat_lit 268566784) (nat_lit 0) .leaf)
  (nat_lit 268570624) (nat_lit 0) (.node (.node .leaf (nat_lit 269484033) (nat_lit 0) .leaf)
  (nat_lit 269484048) (nat_lit 0) .leaf)) (nat_lit 269484049) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 269484064) (nat_lit 0) .leaf) (nat_lit 269484288) (nat_lit 0) .leaf) (nat_lit
  269484289) (nat_lit 0) (.node (.node .leaf (nat_lit 269484304) (nat_lit 0) .leaf) (nat_lit
  269484544) (nat_lit 0) .leaf)))) (nat_lit 269488128) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 269488144) (nat_lit 0) .leaf) (nat_lit 269488384) (nat_lit 0) .leaf)
  (nat_lit 269492224) (nat_lit 0) (.node (.node .leaf (nat_lit 269549568) (nat_lit 0) .leaf)
  (nat_lit 269549569) (nat_lit 0) .leaf)) (nat_lit 269549584) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 269549824) (nat_lit 0) .leaf) (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit
  269615104) (nat_lit 0) (.node (.node .leaf (nat_lit 285212673) (nat_lit 0) .leaf) (nat_lit
  285212688) (nat_lit 0) .leaf))) (nat_lit 285212689) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 285212704) (nat_lit 0) .leaf) (nat_lit 285212928) (nat_lit 0) .leaf) (nat_lit
  285212929) (nat_lit 0) (.node (.node .leaf (nat_lit 285212944) (nat_lit 0) .leaf) (nat_lit
  285213184) (nat_lit 0) .leaf)) (nat_lit 285216768) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 285216784) (nat_lit 0) .leaf) (nat_lit 285217024) (nat_lit 0) .leaf) (nat_lit
  285220864) (nat_lit 0) (.node (.node .leaf (nat_lit 285278208) (nat_lit 0) .leaf) (nat_lit
  285278209) (nat_lit 0) .leaf))))) (nat_lit 285278224) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 285278464) (nat_lit 0) .leaf) (nat_lit 285282304) (nat_lit 0)
  .leaf) (nat_lit 285343744) (nat_lit 0) (.node (.node .leaf (nat_lit 286261248) (nat_lit 0)
  .leaf) (nat_lit 286261249) (nat_lit 0) .leaf)) (nat_lit 286261264) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 286261504) (nat_lit 0) .leaf) (nat_lit 286265344) (nat_lit 0) .leaf)
  (nat_lit 286326784) (nat_lit 0) (.node (.node .leaf (nat_lit 301989889) (nat_lit 0) .leaf)
  (nat_lit 301989904) (nat_lit 0) .leaf))) (nat_lit 301990144) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 301993984) (nat_lit 0) .leaf) (nat_lit 302055424) (nat_lit 0) .leaf)
  (nat_lit 303038464) (nat_lit 0) (.node (.node .leaf (nat_lit 536870913) (nat_lit 0) .leaf)
  (nat_lit 536870928) (nat_lit 0) .leaf)) (nat_lit 536870929) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536870944) (nat_lit 0) .leaf) (nat_lit 536871168) (nat_lit 0) .leaf) (nat_lit
  536871169) (nat_lit 0) (.node (.node .leaf (nat_lit 536871184) (nat_lit 0) .leaf) (nat_lit
  536871424) (nat_lit 0) .leaf)))) (nat_lit 536875008) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 536875024) (nat_lit 0) .leaf) (nat_lit 536875264) (nat_lit 0) .leaf)
  (nat_lit 536879104) (nat_lit 0) (.node (.node .leaf (nat_lit 536936448) (nat_lit 0) .leaf)
  (nat_lit 536936449) (nat_lit 0) .leaf)) (nat_lit 536936464) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536936704) (nat_lit 0) .leaf) (nat_lit 536940544) (nat_lit 0) .leaf) (nat_lit
  537001984) (nat_lit 0) (.node (.node .leaf (nat_lit 537919488) (nat_lit 0) .leaf) (nat_lit
  537919489) (nat_lit 0) .leaf))) (nat_lit 537919504) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 537919744) (nat_lit 0) .leaf) (nat_lit 537923584) (nat_lit 0) .leaf) (nat_lit
  537985024) (nat_lit 0) (.node (.node .leaf (nat_lit 553648128) (nat_lit 0) .leaf) (nat_lit
  553648129) (nat_lit 0) .leaf)) (nat_lit 553648144) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 553648384) (nat_lit 0) .leaf) (nat_lit 553652224) (nat_lit 0) .leaf) (nat_lit
  553713664) (nat_lit 0) (.node (.node .leaf (nat_lit 554696704) (nat_lit 0) .leaf) (nat_lit
  570425344) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E69 : List (List ℕ) := (keysK tE69).map (digsK 8)
/-- The rows of the class 69, with the losses. -/
def U69 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 0, 2], [0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0,
  1, 1, -1, 1], [0, 1, 1,
  0, 1, 1, 0, -1, 1], [0, 1, 1, 0, 1, 1, 1, -2, 1], [1, 0, 0, 1, 1, 1, 0, -1, 1], [1, 0, 0, 1, 1,
  1, 1, -2, 1], [1, 1, 1, 1, 0, 0, 0, -1, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1,
  -3, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0,
  0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0,
  0], [0, 0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 69. -/
def S69 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 0,
  3, 1, 0, 1], [0, 0, 0, 3, 0, 1, 0, 1], [0, 0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 0, 0, 1, 0, 1], [3,
  0, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0,
  3, 0, 1, 1], [0, 0, 0, 3, 0, 0, 1, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0, 3, 0, 0, 0, 0, 1, 1], [3,
  0, 0, 0, 0, 0, 1, 1]]), ([0, 1, 1, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 0,
  1, 0, 3, 1], [0, 0, 0, 2, 1, 0, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 1, 0, 0, 0, 3, 1], [0,
  0, 1, 2, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 3, 1], [0, 1, 0, 2, 0, 0, 1,
  1], [2, 0, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 0, 0, 1, 1], [2, 1, 0, 0, 0, 0, 1, 1]]), ([0, 1, 1,
  0, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 2, 0, 1, 1,
  1], [0, 0, 0, 2, 1, 1, 0, 1], [0, 0, 1, 0, 0, 1, 0, 1], [0, 0, 1, 2, 0, 1, 0, 1], [0, 1, 0, 0,
  0, 1, 0, 1], [0, 1, 0, 2, 0, 1, 0, 1], [2, 0, 0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 1, 0, 1], [2,
  0, 1, 0, 0, 1, 0, 1], [2, 1, 0, 0, 0, 1, 0, 1]]), ([1, 0, 0, 1, 1, 1, 0, -1, 1], [[0, 0, 1, 1,
  0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 2, 1], [0, 0, 2, 0, 1, 0, 1, 1], [0, 0, 2, 1, 0, 0, 1, 1], [0,
  1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 2, 1], [0, 2, 0, 0, 1, 0, 1, 1], [0, 2, 0, 1, 0, 0, 1,
  1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 2, 1], [1, 0, 2, 0, 0, 0, 1, 1], [1, 1, 0, 0,
  0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 2, 1], [1, 2, 0, 0, 0, 0, 1, 1]]), ([1, 0, 0, 1, 1, 1, 1, -2,
  1], [[0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 2, 0, 0, 1, 1, 1], [0, 0, 2, 0, 1, 1, 0, 1], [0, 0, 2, 1,
  0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0,
  2, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 2, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 1, 0,
  1], [1, 2, 0, 0, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 1, 2, 1], [0, 0,
  0, 0, 1, 0, 2, 1], [0, 0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 1, 0, 1, 1, 1],
  [0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0,
  1, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0,
  0, 1, 1, 0, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1]]),
  ([1, 1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 0,
  2, 0, 2, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0, 0, 1, 0, 0, 1, 2, 1], [0,
  0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 0, 0, 1, 2, 1], [0, 1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 0, 0, 1, 2,
  1], [1, 0, 0, 0, 1, 0, 2, 1]]), ([-2, 0, 0, -1, 0, 0, 0, 2], [[1, 0, 0, 0, 2, 0, 1, 1], [1, 0,
  0, 0, 2, 1, 0, 1]]), ([1, 1, 1, 1, 0, 0, 0, -1, 1], [[0, 0, 0, 1, 2, 0, 1, 1], [0, 0, 0, 1, 2,
  1, 0, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0, 1, 0, 2, 1, 0, 1], [0, 1, 0, 0, 2, 0, 1, 1], [0, 1,
  0, 0, 2, 1, 0, 1]])]
theorem ok69 : FacetFamily.Ok 7 (A69.map fun a => (a, 1)) U69 ![26, 43, 43, 40, 48, 48, 68] 84 4
  S69 :=
  by decide +kernel
/-- The facet family of the class 69. -/
noncomputable def F69 : FacetFamily 7 := FacetFamily.ofCheck (A69.map fun a => (a, 1)) U69 _ _ 4
  S69 ok69
/-- The packed raises of the exponents. -/
def As69 : List ℕ := [(nat_lit 19599683175066898432), (nat_lit 20752604752956694528), (nat_lit
  18518819264497979392),
  (nat_lit 19671740842387775488), (nat_lit 18590876931818856448), (nat_lit 1157442700984717313),
  (nat_lit 2310364278874513409), (nat_lit 76578790415798273), (nat_lit 1229500368305594369),
  (nat_lit 148636457736675329), (nat_lit 1161946373912793088), (nat_lit 81082463343874048),
  (nat_lit 18447043145186152448), (nat_lit 1153220576065691650), (nat_lit 19599964723075948544),
  (nat_lit 2306142153955487746), (nat_lit 72356665496772610), (nat_lit 18519100812507029504),
  (nat_lit 1225278243386568706), (nat_lit 144414332817649666), (nat_lit 4802671103971329),
  (nat_lit 1157724248993767425), (nat_lit 76860338424848385), (nat_lit 9306344032047104), (nat_lit
  18447324693195202560), (nat_lit 1153502124074741762), (nat_lit 72638213505822722), (nat_lit
  5084219113021441), (nat_lit 314747570757937659920), (nat_lit 315900492335827456016), (nat_lit
  313666706847368740880), (nat_lit 314819628425258536976), (nat_lit 313738764514689617936),
  (nat_lit 296305330283855478801), (nat_lit 297458251861745274897), (nat_lit
  295224466373286559761), (nat_lit 296377387951176355857), (nat_lit 295296524040607436817),
  (nat_lit 296309833956783554576), (nat_lit 295228970046214635536), (nat_lit
  313594930728056913936), (nat_lit 296301108158936453138), (nat_lit 314747852305946710032),
  (nat_lit 297454029736826249234), (nat_lit 295220244248367534098), (nat_lit
  313666988395377790992), (nat_lit 296373165826257330194), (nat_lit 295292301915688411154),
  (nat_lit 295152690253974732817), (nat_lit 296305611831864528913), (nat_lit
  295224747921295609873), (nat_lit 295157193926902808592), (nat_lit 313595212276065964048),
  (nat_lit 296301389706945503250), (nat_lit 295220525796376584210), (nat_lit
  295152971801983782929), (nat_lit 313594666845266247936), (nat_lit 296300844276145787138),
  (nat_lit 314747588423156044032), (nat_lit 297453765854035583234), (nat_lit
  295219980365576868098), (nat_lit 313666724512587124992), (nat_lit 296372901943466664194),
  (nat_lit 295292038032897745154), (nat_lit 295152426371184066817), (nat_lit
  296305347949073862913), (nat_lit 295224484038504943873), (nat_lit 295156930044112142592),
  (nat_lit 313594948393275298048), (nat_lit 296301125824154837250), (nat_lit
  295220261913585918210), (nat_lit 295152707919193116929), (nat_lit 609895476006026805520),
  (nat_lit 608814612095457886480), (nat_lit 591453235531944624401), (nat_lit
  590372371621375705361), (nat_lit 608742835976146059536), (nat_lit 591449013407025598738),
  (nat_lit 590368149496456679698), (nat_lit 590300595502063878417), (nat_lit
  608742572093355393536), (nat_lit 591448749524234932738), (nat_lit 590367885613666013698),
  (nat_lit 590300331619273212417)]
/-- The packed raises of all exponents. -/
def Es69 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 19599683175066898432)), ((nat_lit 0), (nat_lit
  20752604752956694528)),
  ((nat_lit 0), (nat_lit 18518819264497979392)), ((nat_lit 0), (nat_lit 19671740842387775488)),
  ((nat_lit 0), (nat_lit 18590876931818856448)), ((nat_lit 0), (nat_lit 1157442700984717313)),
  ((nat_lit 0), (nat_lit 2310364278874513409)), ((nat_lit 0), (nat_lit 76578790415798273)),
  ((nat_lit 0), (nat_lit 1229500368305594369)), ((nat_lit 0), (nat_lit 148636457736675329)),
  ((nat_lit 0), (nat_lit 1161946373912793088)), ((nat_lit 0), (nat_lit 81082463343874048)),
  ((nat_lit 0), (nat_lit 18447043145186152448)), ((nat_lit 0), (nat_lit 1153220576065691650)),
  ((nat_lit 0), (nat_lit 19599964723075948544)), ((nat_lit 0), (nat_lit 2306142153955487746)),
  ((nat_lit 0), (nat_lit 72356665496772610)), ((nat_lit 0), (nat_lit 18519100812507029504)),
  ((nat_lit 0), (nat_lit 1225278243386568706)), ((nat_lit 0), (nat_lit 144414332817649666)),
  ((nat_lit 0), (nat_lit 4802671103971329)), ((nat_lit 0), (nat_lit 1157724248993767425)),
  ((nat_lit 0), (nat_lit 76860338424848385)), ((nat_lit 0), (nat_lit 9306344032047104)), ((nat_lit
  0), (nat_lit 18447324693195202560)), ((nat_lit 0), (nat_lit 1153502124074741762)), ((nat_lit 0),
  (nat_lit 72638213505822722)), ((nat_lit 0), (nat_lit 5084219113021441)), ((nat_lit 0), (nat_lit
  314747570757937659920)), ((nat_lit 0), (nat_lit 315900492335827456016)), ((nat_lit 0), (nat_lit
  313666706847368740880)), ((nat_lit 0), (nat_lit 314819628425258536976)), ((nat_lit 0), (nat_lit
  313738764514689617936)), ((nat_lit 0), (nat_lit 296305330283855478801)), ((nat_lit 0), (nat_lit
  297458251861745274897)), ((nat_lit 0), (nat_lit 295224466373286559761)), ((nat_lit 0), (nat_lit
  296377387951176355857)), ((nat_lit 0), (nat_lit 295296524040607436817)), ((nat_lit 0), (nat_lit
  296309833956783554576)), ((nat_lit 0), (nat_lit 295228970046214635536)), ((nat_lit 0), (nat_lit
  313594930728056913936)), ((nat_lit 0), (nat_lit 296301108158936453138)), ((nat_lit 0), (nat_lit
  314747852305946710032)), ((nat_lit 0), (nat_lit 297454029736826249234)), ((nat_lit 0), (nat_lit
  295220244248367534098)), ((nat_lit 0), (nat_lit 313666988395377790992)), ((nat_lit 0), (nat_lit
  296373165826257330194)), ((nat_lit 0), (nat_lit 295292301915688411154)), ((nat_lit 0), (nat_lit
  295152690253974732817)), ((nat_lit 0), (nat_lit 296305611831864528913)), ((nat_lit 0), (nat_lit
  295224747921295609873)), ((nat_lit 0), (nat_lit 295157193926902808592)), ((nat_lit 0), (nat_lit
  313595212276065964048)), ((nat_lit 0), (nat_lit 296301389706945503250)), ((nat_lit 0), (nat_lit
  295220525796376584210)), ((nat_lit 0), (nat_lit 295152971801983782929)), ((nat_lit 0), (nat_lit
  313594666845266247936)), ((nat_lit 0), (nat_lit 296300844276145787138)), ((nat_lit 0), (nat_lit
  314747588423156044032)), ((nat_lit 0), (nat_lit 297453765854035583234)), ((nat_lit 0), (nat_lit
  295219980365576868098)), ((nat_lit 0), (nat_lit 313666724512587124992)), ((nat_lit 0), (nat_lit
  296372901943466664194)), ((nat_lit 0), (nat_lit 295292038032897745154)), ((nat_lit 0), (nat_lit
  295152426371184066817)), ((nat_lit 0), (nat_lit 296305347949073862913)), ((nat_lit 0), (nat_lit
  295224484038504943873)), ((nat_lit 0), (nat_lit 295156930044112142592)), ((nat_lit 0), (nat_lit
  313594948393275298048)), ((nat_lit 0), (nat_lit 296301125824154837250)), ((nat_lit 0), (nat_lit
  295220261913585918210)), ((nat_lit 0), (nat_lit 295152707919193116929)), ((nat_lit 0), (nat_lit
  609895476006026805520)), ((nat_lit 0), (nat_lit 608814612095457886480)), ((nat_lit 0), (nat_lit
  591453235531944624401)), ((nat_lit 0), (nat_lit 590372371621375705361)), ((nat_lit 0), (nat_lit
  608742835976146059536)), ((nat_lit 0), (nat_lit 591449013407025598738)), ((nat_lit 0), (nat_lit
  590368149496456679698)), ((nat_lit 0), (nat_lit 590300595502063878417)), ((nat_lit 0), (nat_lit
  608742572093355393536)), ((nat_lit 0), (nat_lit 591448749524234932738)), ((nat_lit 0), (nat_lit
  590367885613666013698)), ((nat_lit 0), (nat_lit 590300331619273212417)), ((nat_lit 268435456),
  (nat_lit 19599665583149289488)), ((nat_lit 268435456), (nat_lit 20752587161039085584)),
  ((nat_lit 268435456), (nat_lit 18518801672580370448)), ((nat_lit 268435456), (nat_lit
  19671723250470166544)), ((nat_lit 268435456), (nat_lit 18590859339901247504)), ((nat_lit
  268435456), (nat_lit 1157425109067108369)), ((nat_lit 268435456), (nat_lit
  2310346686956904465)), ((nat_lit 268435456), (nat_lit 76561198498189329)), ((nat_lit 268435456),
  (nat_lit 1229482776387985425)), ((nat_lit 268435456), (nat_lit 148618865819066385)), ((nat_lit
  268435456), (nat_lit 1161928781995184144)), ((nat_lit 268435456), (nat_lit 81064871426265104)),
  ((nat_lit 268435456), (nat_lit 18447025553268543504)), ((nat_lit 268435456), (nat_lit
  1153202984148082706)), ((nat_lit 268435456), (nat_lit 19599947131158339600)), ((nat_lit
  268435456), (nat_lit 2306124562037878802)), ((nat_lit 268435456), (nat_lit 72339073579163666)),
  ((nat_lit 268435456), (nat_lit 18519083220589420560)), ((nat_lit 268435456), (nat_lit
  1225260651468959762)), ((nat_lit 268435456), (nat_lit 144396740900040722)), ((nat_lit
  268435456), (nat_lit 4785079186362385)), ((nat_lit 268435456), (nat_lit 1157706657076158481)),
  ((nat_lit 268435456), (nat_lit 76842746507239441)), ((nat_lit 268435456), (nat_lit
  9288752114438160)), ((nat_lit 268435456), (nat_lit 18447307101277593616)), ((nat_lit 268435456),
  (nat_lit 1153484532157132818)), ((nat_lit 268435456), (nat_lit 72620621588213778)), ((nat_lit
  268435456), (nat_lit 5066627195412497)), ((nat_lit 268435456), (nat_lit 18446761670477877504)),
  ((nat_lit 268435456), (nat_lit 1152939101357416706)), ((nat_lit 268435456), (nat_lit
  19599683248367673600)), ((nat_lit 268435456), (nat_lit 2305860679247212802)), ((nat_lit
  268435456), (nat_lit 72075190788497666)), ((nat_lit 268435456), (nat_lit 18518819337798754560)),
  ((nat_lit 268435456), (nat_lit 1224996768678293762)), ((nat_lit 268435456), (nat_lit
  144132858109374722)), ((nat_lit 268435456), (nat_lit 4521196395696385)), ((nat_lit 268435456),
  (nat_lit 1157442774285492481)), ((nat_lit 268435456), (nat_lit 76578863716573441)), ((nat_lit
  268435456), (nat_lit 9024869323772160)), ((nat_lit 268435456), (nat_lit 299071476670722)),
  ((nat_lit 268435456), (nat_lit 18447043218486927616)), ((nat_lit 268435456), (nat_lit
  1153220649366466818)), ((nat_lit 268435456), (nat_lit 72356738797547778)), ((nat_lit 268435456),
  (nat_lit 4802744404746497)), ((nat_lit 268435456), (nat_lit 580619485720834)), ((nat_lit
  268435456), (nat_lit 313594649253348638992)), ((nat_lit 268435456), (nat_lit
  296300826684228178194)), ((nat_lit 268435456), (nat_lit 314747570831238435088)), ((nat_lit
  268435456), (nat_lit 297453748262117974290)), ((nat_lit 268435456), (nat_lit
  295219962773659259154)), ((nat_lit 268435456), (nat_lit 313666706920669516048)), ((nat_lit
  268435456), (nat_lit 296372884351549055250)), ((nat_lit 268435456), (nat_lit
  295292020440980136210)), ((nat_lit 268435456), (nat_lit 295152408779266457873)), ((nat_lit
  268435456), (nat_lit 296305330357156253969)), ((nat_lit 268435456), (nat_lit
  295224466446587334929)), ((nat_lit 268435456), (nat_lit 295156912452194533648)), ((nat_lit
  268435456), (nat_lit 295148186654347432210)), ((nat_lit 268435456), (nat_lit
  313594930801357689104)), ((nat_lit 268435456), (nat_lit 296301108232237228306)), ((nat_lit
  268435456), (nat_lit 295220244321668309266)), ((nat_lit 268435456), (nat_lit
  295152690327275507985)), ((nat_lit 268435456), (nat_lit 295148468202356482322)), ((nat_lit
  268435456), (nat_lit 295147922771556766210)), ((nat_lit 268435456), (nat_lit
  313594666918567023104)), ((nat_lit 268435456), (nat_lit 296300844349446562306)), ((nat_lit
  268435456), (nat_lit 295219980438877643266)), ((nat_lit 268435456), (nat_lit
  295152426444484841985)), ((nat_lit 268435456), (nat_lit 295148204319565816322)), ((nat_lit
  268435456), (nat_lit 608742554501437784592)), ((nat_lit 268435456), (nat_lit
  591448731932317323794)), ((nat_lit 268435456), (nat_lit 590367868021748404754)), ((nat_lit
  268435456), (nat_lit 590300314027355603473)), ((nat_lit 268435456), (nat_lit
  590296091902436577810)), ((nat_lit 268435456), (nat_lit 590295828019645911810)), ((nat_lit
  536870912), (nat_lit 18446744078560268560)), ((nat_lit 536870912), (nat_lit
  1152921509439807762)), ((nat_lit 536870912), (nat_lit 19599665656450064656)), ((nat_lit
  536870912), (nat_lit 2305843087329603858)), ((nat_lit 536870912), (nat_lit 72057598870888722)),
  ((nat_lit 536870912), (nat_lit 18518801745881145616)), ((nat_lit 536870912), (nat_lit
  1224979176760684818)), ((nat_lit 536870912), (nat_lit 144115266191765778)), ((nat_lit
  536870912), (nat_lit 4503604478087441)), ((nat_lit 536870912), (nat_lit 1157425182367883537)),
  ((nat_lit 536870912), (nat_lit 76561271798964497)), ((nat_lit 536870912), (nat_lit
  9007277406163216)), ((nat_lit 536870912), (nat_lit 281479559061778)), ((nat_lit 536870912),
  (nat_lit 18447025626569318672)), ((nat_lit 536870912), (nat_lit 1153203057448857874)), ((nat_lit
  536870912), (nat_lit 72339146879938834)), ((nat_lit 536870912), (nat_lit 4785152487137553)),
  ((nat_lit 536870912), (nat_lit 563027568111890)), ((nat_lit 536870912), (nat_lit
  17596768395778)), ((nat_lit 536870912), (nat_lit 18446761743778652672)), ((nat_lit 536870912),
  (nat_lit 1152939174658191874)), ((nat_lit 536870912), (nat_lit 72075264089272834)), ((nat_lit
  536870912), (nat_lit 4521269696471553)), ((nat_lit 536870912), (nat_lit 299144777445890)),
  ((nat_lit 536870912), (nat_lit 295147905179639157266)), ((nat_lit 536870912), (nat_lit
  313594649326649414160)), ((nat_lit 536870912), (nat_lit 296300826757528953362)), ((nat_lit
  536870912), (nat_lit 295219962846960034322)), ((nat_lit 536870912), (nat_lit
  295152408852567233041)), ((nat_lit 536870912), (nat_lit 295148186727648207378)), ((nat_lit
  536870912), (nat_lit 295147922844857541378)), ((nat_lit 536870912), (nat_lit
  590295810427728302866))]
/-- The packed raises of the exponents of numerators. -/
def Et69 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 19599665583149289488)), ((nat_lit
  268435456), (nat_lit
  20752587161039085584)), ((nat_lit 268435456), (nat_lit 18518801672580370448)), ((nat_lit
  268435456), (nat_lit 19671723250470166544)), ((nat_lit 268435456), (nat_lit
  18590859339901247504)), ((nat_lit 268435456), (nat_lit 1157425109067108369)), ((nat_lit
  268435456), (nat_lit 2310346686956904465)), ((nat_lit 268435456), (nat_lit 76561198498189329)),
  ((nat_lit 268435456), (nat_lit 1229482776387985425)), ((nat_lit 268435456), (nat_lit
  148618865819066385)), ((nat_lit 268435456), (nat_lit 1161928781995184144)), ((nat_lit
  268435456), (nat_lit 81064871426265104)), ((nat_lit 268435456), (nat_lit 18447025553268543504)),
  ((nat_lit 268435456), (nat_lit 1153202984148082706)), ((nat_lit 268435456), (nat_lit
  19599947131158339600)), ((nat_lit 268435456), (nat_lit 2306124562037878802)), ((nat_lit
  268435456), (nat_lit 72339073579163666)), ((nat_lit 268435456), (nat_lit 18519083220589420560)),
  ((nat_lit 268435456), (nat_lit 1225260651468959762)), ((nat_lit 268435456), (nat_lit
  144396740900040722)), ((nat_lit 268435456), (nat_lit 4785079186362385)), ((nat_lit 268435456),
  (nat_lit 1157706657076158481)), ((nat_lit 268435456), (nat_lit 76842746507239441)), ((nat_lit
  268435456), (nat_lit 9288752114438160)), ((nat_lit 268435456), (nat_lit 18447307101277593616)),
  ((nat_lit 268435456), (nat_lit 1153484532157132818)), ((nat_lit 268435456), (nat_lit
  72620621588213778)), ((nat_lit 268435456), (nat_lit 5066627195412497)), ((nat_lit 268435456),
  (nat_lit 18446761670477877504)), ((nat_lit 268435456), (nat_lit 1152939101357416706)), ((nat_lit
  268435456), (nat_lit 19599683248367673600)), ((nat_lit 268435456), (nat_lit
  2305860679247212802)), ((nat_lit 268435456), (nat_lit 72075190788497666)), ((nat_lit 268435456),
  (nat_lit 18518819337798754560)), ((nat_lit 268435456), (nat_lit 1224996768678293762)), ((nat_lit
  268435456), (nat_lit 144132858109374722)), ((nat_lit 268435456), (nat_lit 4521196395696385)),
  ((nat_lit 268435456), (nat_lit 1157442774285492481)), ((nat_lit 268435456), (nat_lit
  76578863716573441)), ((nat_lit 268435456), (nat_lit 9024869323772160)), ((nat_lit 268435456),
  (nat_lit 299071476670722)), ((nat_lit 268435456), (nat_lit 18447043218486927616)), ((nat_lit
  268435456), (nat_lit 1153220649366466818)), ((nat_lit 268435456), (nat_lit 72356738797547778)),
  ((nat_lit 268435456), (nat_lit 4802744404746497)), ((nat_lit 268435456), (nat_lit
  580619485720834)), ((nat_lit 268435456), (nat_lit 313594649253348638992)), ((nat_lit 268435456),
  (nat_lit 296300826684228178194)), ((nat_lit 268435456), (nat_lit 314747570831238435088)),
  ((nat_lit 268435456), (nat_lit 297453748262117974290)), ((nat_lit 268435456), (nat_lit
  295219962773659259154)), ((nat_lit 268435456), (nat_lit 313666706920669516048)), ((nat_lit
  268435456), (nat_lit 296372884351549055250)), ((nat_lit 268435456), (nat_lit
  295292020440980136210)), ((nat_lit 268435456), (nat_lit 295152408779266457873)), ((nat_lit
  268435456), (nat_lit 296305330357156253969)), ((nat_lit 268435456), (nat_lit
  295224466446587334929)), ((nat_lit 268435456), (nat_lit 295156912452194533648)), ((nat_lit
  268435456), (nat_lit 295148186654347432210)), ((nat_lit 268435456), (nat_lit
  313594930801357689104)), ((nat_lit 268435456), (nat_lit 296301108232237228306)), ((nat_lit
  268435456), (nat_lit 295220244321668309266)), ((nat_lit 268435456), (nat_lit
  295152690327275507985)), ((nat_lit 268435456), (nat_lit 295148468202356482322)), ((nat_lit
  268435456), (nat_lit 295147922771556766210)), ((nat_lit 268435456), (nat_lit
  313594666918567023104)), ((nat_lit 268435456), (nat_lit 296300844349446562306)), ((nat_lit
  268435456), (nat_lit 295219980438877643266)), ((nat_lit 268435456), (nat_lit
  295152426444484841985)), ((nat_lit 268435456), (nat_lit 295148204319565816322)), ((nat_lit
  268435456), (nat_lit 608742554501437784592)), ((nat_lit 268435456), (nat_lit
  591448731932317323794)), ((nat_lit 268435456), (nat_lit 590367868021748404754)), ((nat_lit
  268435456), (nat_lit 590300314027355603473)), ((nat_lit 268435456), (nat_lit
  590296091902436577810)), ((nat_lit 268435456), (nat_lit 590295828019645911810)), ((nat_lit
  536870912), (nat_lit 18446744078560268560)), ((nat_lit 536870912), (nat_lit
  1152921509439807762)), ((nat_lit 536870912), (nat_lit 19599665656450064656)), ((nat_lit
  536870912), (nat_lit 2305843087329603858)), ((nat_lit 536870912), (nat_lit 72057598870888722)),
  ((nat_lit 536870912), (nat_lit 18518801745881145616)), ((nat_lit 536870912), (nat_lit
  1224979176760684818)), ((nat_lit 536870912), (nat_lit 144115266191765778)), ((nat_lit
  536870912), (nat_lit 4503604478087441)), ((nat_lit 536870912), (nat_lit 1157425182367883537)),
  ((nat_lit 536870912), (nat_lit 76561271798964497)), ((nat_lit 536870912), (nat_lit
  9007277406163216)), ((nat_lit 536870912), (nat_lit 281479559061778)), ((nat_lit 536870912),
  (nat_lit 18447025626569318672)), ((nat_lit 536870912), (nat_lit 1153203057448857874)), ((nat_lit
  536870912), (nat_lit 72339146879938834)), ((nat_lit 536870912), (nat_lit 4785152487137553)),
  ((nat_lit 536870912), (nat_lit 563027568111890)), ((nat_lit 536870912), (nat_lit
  17596768395778)), ((nat_lit 536870912), (nat_lit 18446761743778652672)), ((nat_lit 536870912),
  (nat_lit 1152939174658191874)), ((nat_lit 536870912), (nat_lit 72075264089272834)), ((nat_lit
  536870912), (nat_lit 4521269696471553)), ((nat_lit 536870912), (nat_lit 299144777445890)),
  ((nat_lit 536870912), (nat_lit 295147905179639157266)), ((nat_lit 536870912), (nat_lit
  313594649326649414160)), ((nat_lit 536870912), (nat_lit 296300826757528953362)), ((nat_lit
  536870912), (nat_lit 295219962846960034322)), ((nat_lit 536870912), (nat_lit
  295152408852567233041)), ((nat_lit 536870912), (nat_lit 295148186727648207378)), ((nat_lit
  536870912), (nat_lit 295147922844857541378)), ((nat_lit 536870912), (nat_lit
  590295810427728302866))]
/-- The rows as pairs of natural numbers. -/
def V69 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C69 : Cols := ⟨[(nat_lit 1461501637330902916937273382634904281185228161022), (nat_lit
  1427247692705958614646835886916710361750044672), (nat_lit
  1393796574906897534895899859255747961421824), (nat_lit
  1361129466417342403772119691256368463871), (nat_lit 1329226729373464610933448972750028800),
  (nat_lit 1296807803182444936774536553036800), (nat_lit
  1496577676626844588239306856041286021029057239449600), (nat_lit
  5066886161760523644077136151554), (nat_lit 1239150146850664126585241600)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 18446744147010256894), (nat_lit 1152921577889796096), (nat_lit
  72057667320877056), (nat_lit 4503672928075775), (nat_lit 281548009050112), (nat_lit
  17665218384112), (nat_lit 295147905248089145600), (nat_lit 0), (nat_lit 73300775168)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  215051538670), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
