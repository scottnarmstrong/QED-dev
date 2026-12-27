/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 72 to 72 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 72: 7 lines -/

/-- The exponents of the class 72. -/
noncomputable def A72 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184), (nat_lit 135424),
  (nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833), (nat_lit 1048849), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114129), (nat_lit 1114369),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1183744), (nat_lit 16777233), (nat_lit 16777249), (nat_lit 16777473), (nat_lit
  16777489), (nat_lit 16777729), (nat_lit 16781328), (nat_lit 16781344), (nat_lit 16781568),
  (nat_lit 16781584), (nat_lit 16781824), (nat_lit 16785424), (nat_lit 16785664), (nat_lit
  16842768), (nat_lit 16842769), (nat_lit 16842784), (nat_lit 16843008), (nat_lit 16843009),
  (nat_lit 16843024), (nat_lit 16843264), (nat_lit 16846864), (nat_lit 16847104), (nat_lit
  16908304), (nat_lit 16908544), (nat_lit 17825793), (nat_lit 17825808), (nat_lit 17825809),
  (nat_lit 17825824), (nat_lit 17826048), (nat_lit 17826049), (nat_lit 17826064), (nat_lit
  17826304), (nat_lit 17829888), (nat_lit 17829904), (nat_lit 17830144), (nat_lit 17833984),
  (nat_lit 17891328), (nat_lit 17891329), (nat_lit 17891344), (nat_lit 17891584), (nat_lit
  17895424), (nat_lit 17956864), (nat_lit 33554449), (nat_lit 33554689), (nat_lit 33558544),
  (nat_lit 33558784), (nat_lit 33619984), (nat_lit 33620224), (nat_lit 34603009), (nat_lit
  34603024), (nat_lit 34603264), (nat_lit 34607104), (nat_lit 34668544)].map (digsK 7)
/-- The exponents of the class 72 with the total power of the variables off the face, packed. -/
def tE72 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65553) (nat_lit 0) .leaf)
  (nat_lit 65569) (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf)) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0)
  .leaf)) (nat_lit 69664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69888) (nat_lit 0)
  .leaf) (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node (.node .leaf
  (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) .leaf))) (nat_lit 131089)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit
  135184) (nat_lit 0) (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf)) (nat_lit 1048593) (nat_lit
  0) (.node (.node .leaf (nat_lit 1048609) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0)
  .leaf)) (nat_lit 1048849) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1049089) (nat_lit 0)
  .leaf) (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) .leaf)))) (nat_lit 1053184)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf)
  (nat_lit 1057024) (nat_lit 0) (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf)) (nat_lit
  1114129) (nat_lit 0) (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1118208)
  (nat_lit 0) .leaf)) (nat_lit 1118224) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1118464)
  (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 16777233) (nat_lit 0) .leaf)))
  (nat_lit 16777249) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16777473) (nat_lit 0)
  .leaf) (nat_lit 16777489) (nat_lit 0) .leaf) (nat_lit 16777729) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) .leaf)) (nat_lit 16781568)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16781824)
  (nat_lit 0) .leaf) (nat_lit 16785424) (nat_lit 0) (.node (.node .leaf (nat_lit 16785664)
  (nat_lit 0) .leaf) (nat_lit 16842768) (nat_lit 0) .leaf))))) (nat_lit 16842769) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit
  16843008) (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)) (nat_lit 16843024)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit 16846864)
  (nat_lit 0) .leaf)) (nat_lit 16847104) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16908304)
  (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809) (nat_lit 0) .leaf)))
  (nat_lit 17825824) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17826048) (nat_lit 0)
  .leaf) (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17826304) (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) .leaf)) (nat_lit 17829904)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit 17833984)
  (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node (.node .leaf (nat_lit 17891329)
  (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) .leaf)))) (nat_lit 17891584) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit
  17956864) (nat_lit 0) (.node .leaf (nat_lit 33554449) (nat_lit 0) .leaf)) (nat_lit 33554689)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit 33558784)
  (nat_lit 0) .leaf)) (nat_lit 33619984) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33620224)
  (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) (.node
  (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf) (nat_lit 34607104) (nat_lit 0) .leaf)))
  (nat_lit 34668544) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 268435473) (nat_lit 0)
  .leaf) (nat_lit 268435489) (nat_lit 0) .leaf) (nat_lit 268435713) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268435729) (nat_lit 0) .leaf) (nat_lit 268435969) (nat_lit 0) .leaf)) (nat_lit
  268439568) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268439584) (nat_lit 0) .leaf)
  (nat_lit 268439808) (nat_lit 0) .leaf) (nat_lit 268439824) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268440064) (nat_lit 0) .leaf) (nat_lit 268443664) (nat_lit 0) .leaf)))))) (nat_lit
  268443904) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  268500993) (nat_lit 0) .leaf) (nat_lit 268501008) (nat_lit 0) (.node .leaf (nat_lit 268501009)
  (nat_lit 0) .leaf)) (nat_lit 268501024) (nat_lit 0) (.node (.node .leaf (nat_lit 268501248)
  (nat_lit 0) .leaf) (nat_lit 268501249) (nat_lit 0) .leaf)) (nat_lit 268501264) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 268501504) (nat_lit 0) .leaf) (nat_lit 268505088) (nat_lit
  0) .leaf) (nat_lit 268505104) (nat_lit 0) (.node (.node .leaf (nat_lit 268505344) (nat_lit 0)
  .leaf) (nat_lit 268509184) (nat_lit 0) .leaf))) (nat_lit 268566529) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 268566544) (nat_lit 0) .leaf) (nat_lit 268566784) (nat_lit 0)
  (.node .leaf (nat_lit 268570624) (nat_lit 0) .leaf)) (nat_lit 269484033) (nat_lit 0) (.node
  (.node .leaf (nat_lit 269484048) (nat_lit 0) .leaf) (nat_lit 269484049) (nat_lit 0) .leaf))
  (nat_lit 269484064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269484288) (nat_lit 0)
  .leaf) (nat_lit 269484289) (nat_lit 0) .leaf) (nat_lit 269484304) (nat_lit 0) (.node (.node
  .leaf (nat_lit 269484544) (nat_lit 0) .leaf) (nat_lit 269488128) (nat_lit 0) .leaf)))) (nat_lit
  269488144) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 269488384) (nat_lit 0)
  .leaf) (nat_lit 269492224) (nat_lit 0) (.node .leaf (nat_lit 269549568) (nat_lit 0) .leaf))
  (nat_lit 269549569) (nat_lit 0) (.node (.node .leaf (nat_lit 269549584) (nat_lit 0) .leaf)
  (nat_lit 269549824) (nat_lit 0) .leaf)) (nat_lit 269553664) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 269615104) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) .leaf) (nat_lit
  285212688) (nat_lit 0) (.node (.node .leaf (nat_lit 285212689) (nat_lit 0) .leaf) (nat_lit
  285212704) (nat_lit 0) .leaf))) (nat_lit 285212928) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 285212929) (nat_lit 0) .leaf) (nat_lit 285212944) (nat_lit 0) .leaf) (nat_lit
  285213184) (nat_lit 0) (.node (.node .leaf (nat_lit 285216768) (nat_lit 0) .leaf) (nat_lit
  285216784) (nat_lit 0) .leaf)) (nat_lit 285217024) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 285220864) (nat_lit 0) .leaf) (nat_lit 285278208) (nat_lit 0) .leaf) (nat_lit
  285278209) (nat_lit 0) (.node (.node .leaf (nat_lit 285278224) (nat_lit 0) .leaf) (nat_lit
  285278464) (nat_lit 0) .leaf))))) (nat_lit 285282304) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 285343744) (nat_lit 0) .leaf) (nat_lit 286261248) (nat_lit 0)
  (.node .leaf (nat_lit 286261249) (nat_lit 0) .leaf)) (nat_lit 286261264) (nat_lit 0) (.node
  (.node .leaf (nat_lit 286261504) (nat_lit 0) .leaf) (nat_lit 286265344) (nat_lit 0) .leaf))
  (nat_lit 286326784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 301989889) (nat_lit 0)
  .leaf) (nat_lit 301989904) (nat_lit 0) .leaf) (nat_lit 301990144) (nat_lit 0) (.node (.node
  .leaf (nat_lit 301993984) (nat_lit 0) .leaf) (nat_lit 302055424) (nat_lit 0) .leaf))) (nat_lit
  303038464) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 536870913) (nat_lit 0) .leaf)
  (nat_lit 536870928) (nat_lit 0) .leaf) (nat_lit 536870929) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536870944) (nat_lit 0) .leaf) (nat_lit 536871168) (nat_lit 0) .leaf)) (nat_lit
  536871169) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 536871184) (nat_lit 0) .leaf)
  (nat_lit 536871424) (nat_lit 0) .leaf) (nat_lit 536875008) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536875024) (nat_lit 0) .leaf) (nat_lit 536875264) (nat_lit 0) .leaf)))) (nat_lit
  536879104) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 536936449) (nat_lit 0)
  .leaf) (nat_lit 536936464) (nat_lit 0) (.node .leaf (nat_lit 536936704) (nat_lit 0) .leaf))
  (nat_lit 536940544) (nat_lit 0) (.node (.node .leaf (nat_lit 537919488) (nat_lit 0) .leaf)
  (nat_lit 537919489) (nat_lit 0) .leaf)) (nat_lit 537919504) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 537919744) (nat_lit 0) .leaf) (nat_lit 537923584) (nat_lit 0) .leaf) (nat_lit
  537985024) (nat_lit 0) (.node (.node .leaf (nat_lit 553648128) (nat_lit 0) .leaf) (nat_lit
  553648129) (nat_lit 0) .leaf))) (nat_lit 553648144) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 553648384) (nat_lit 0) .leaf) (nat_lit 553652224) (nat_lit 0) .leaf) (nat_lit
  553713664) (nat_lit 0) (.node (.node .leaf (nat_lit 554696704) (nat_lit 0) .leaf) (nat_lit
  570425344) (nat_lit 0) .leaf)) (nat_lit 805306369) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 805306384) (nat_lit 0) .leaf) (nat_lit 805306624) (nat_lit 0) .leaf) (nat_lit
  805310464) (nat_lit 0) (.node (.node .leaf (nat_lit 806354944) (nat_lit 0) .leaf) (nat_lit
  822083584) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E72 : List (List ℕ) := (keysK tE72).map (digsK 8)
/-- The rows of the class 72, with the losses. -/
def U72 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 0, 2], [0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1,
  1, 1, -1, 1], [0, 1, 1,
  0, 0, 1, 0, -1, 1], [0, 1, 1, 0, 1, 1, 1, -2, 1], [1, 0, 0, 1, 0, 0, 1, -1, 1], [1, 0, 0, 1, 1,
  1, 0, -1, 1], [1, 0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1,
  -3, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0,
  0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0,
  0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 72. -/
def S72 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 0,
  3, 1, 0, 1], [0, 0, 0, 3, 0, 1, 0, 1], [0, 0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 0, 0, 1, 0, 1], [3,
  0, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, 1, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0,
  1, 0, 0, 1], [0, 0, 0, 3, 0, 0, 1, 1], [0, 0, 0, 3, 1, 0, 0, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0,
  0, 3, 0, 1, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1, 1], [0, 3, 0, 0, 1, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1,
  1], [3, 0, 0, 0, 1, 0, 0, 1]]), ([1, 0, 0, 1, 1, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 0, 3, 1], [0, 0,
  0, 1, 0, 0, 1, 1], [0, 0, 0, 1, 0, 0, 3, 1], [0, 0, 2, 1, 0, 0, 1, 1], [0, 2, 0, 1, 0, 0, 1, 1],
  [1, 0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 0, 3, 1], [1, 0, 2, 0, 0, 0, 1, 1], [1, 2, 0, 0, 0, 0,
  1, 1]]), ([1, 0, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 1], [0,
  0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 1, 0, 0,
  1], [0, 0, 2, 0, 0, 1, 1, 1], [0, 0, 2, 0, 1, 0, 1, 1], [0, 0, 2, 0, 1, 1, 0, 1], [0, 0, 2, 0,
  2, 0, 0, 1], [0, 0, 2, 1, 0, 1, 0, 1], [0, 0, 2, 1, 1, 0, 0, 1], [0, 2, 0, 0, 0, 1, 1, 1], [0,
  2, 0, 0, 1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 0, 2, 0, 0, 1], [0, 2, 0, 1, 0, 1, 0,
  1], [0, 2, 0, 1, 1, 0, 0, 1], [1, 0, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 0, 0, 1], [1, 0, 2, 0,
  0, 1, 0, 1], [1, 0, 2, 0, 1, 0, 0, 1], [1, 2, 0, 0, 0, 1, 0, 1], [1, 2, 0, 0, 1, 0, 0, 1]]),
  ([1, 0, 0, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 2, 1, 1, 1], [0, 0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 1,
  2, 1, 0, 1], [0, 0, 0, 1, 3, 0, 0, 1], [1, 0, 0, 0, 2, 1, 0, 1], [1, 0, 0, 0, 3, 0, 0, 1]]),
  ([-2, 0, 0, -1, 0, 0, 0, 2], [[0, 0, 0, 2, 0, 0, 1, 1], [0, 0, 0, 2, 0, 0, 2, 1], [0, 0, 0, 2,
  0, 1, 0, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 0, 2, 1, 0, 0, 1], [0, 0, 0, 2, 1, 1, 0, 1], [0,
  0, 0, 2, 2, 0, 0, 1], [0, 0, 1, 2, 0, 0, 1, 1], [0, 0, 1, 2, 0, 1, 0, 1], [0, 0, 1, 2, 1, 0, 0,
  1], [0, 1, 0, 2, 0, 0, 1, 1], [0, 1, 0, 2, 0, 1, 0, 1], [0, 1, 0, 2, 1, 0, 0, 1], [1, 0, 0, 0,
  0, 1, 2, 1]]), ([0, 1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 0, 1, 0, 0, 2, 1], [0, 0, 0, 1, 1, 1, 0,
  1], [0, 0, 0, 1, 2, 0, 0, 1], [0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1,
  1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0, 0, 1], [1,
  0, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 2, 0, 0,
  1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1], [1, 1, 0, 0,
  0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 0, 1], [1, 1, 0, 0, 1, 0, 0, 1]]), ([1, 1, 1, 1, 1, 1, 1, -3,
  1], [[0, 0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 1, 0, 2, 1], [0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0,
  2, 0, 1, 1], [0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1], [0,
  1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 1, 1]]), ([0, 1, 1, 0, 0, 1, 0, -1, 1], [[0, 0, 1, 0,
  1, 0, 2, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0, 1, 1, 0, 0, 2, 1], [0, 0, 1, 1, 2, 0, 0, 1], [0,
  1, 0, 0, 1, 0, 2, 1], [0, 1, 0, 0, 2, 0, 1, 1], [0, 1, 0, 1, 0, 0, 2, 1], [0, 1, 0, 1, 2, 0, 0,
  1], [1, 0, 1, 0, 0, 0, 2, 1], [1, 0, 1, 0, 2, 0, 0, 1], [1, 1, 0, 0, 0, 0, 2, 1], [1, 1, 0, 0,
  2, 0, 0, 1]]), ([1, 1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 0, 1, 2,
  1], [0, 0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 0, 0, 1, 2, 1]])]
theorem ok72 : FacetFamily.Ok 7 (A72.map fun a => (a, 1)) U72 ![30, 49, 49, 46, 54, 44, 63] 89 4
  S72 :=
  by decide +kernel
/-- The facet family of the class 72. -/
noncomputable def F72 : FacetFamily 7 := FacetFamily.ofCheck (A72.map fun a => (a, 1)) U72 _ _ 4
  S72 ok72
/-- The packed raises of the exponents. -/
def As72 : List ℕ := [(nat_lit 313599152857001492496), (nat_lit 332045897003725557776), (nat_lit
  296305330287898787856), (nat_lit 314752074434622853136), (nat_lit 297458251865520148496),
  (nat_lit 18523305271686594577), (nat_lit 36970049418410659857), (nat_lit 1229482702583889937),
  (nat_lit 19676226849307955217), (nat_lit 2382404280205250577), (nat_lit 18595362939025227792),
  (nat_lit 1301540369922523152), (nat_lit 313603656529928585488), (nat_lit 296309833960825880848),
  (nat_lit 18527808944613687569), (nat_lit 1233986375510982929), (nat_lit 313594930732350836736),
  (nat_lit 332041674879074902016), (nat_lit 296301108163248132096), (nat_lit
  314747852309972197376), (nat_lit 297454029740869492736), (nat_lit 18519083147035938817),
  (nat_lit 36965827293760004097), (nat_lit 1225260577933234177), (nat_lit 19672004724657299457),
  (nat_lit 2378182155554594817), (nat_lit 18591140814374572032), (nat_lit 1297318245271867392),
  (nat_lit 295152690258553864448), (nat_lit 313599434405277929728), (nat_lit
  296305611836175225088), (nat_lit 76842673238966529), (nat_lit 18523586819963031809), (nat_lit
  1229764250860327169), (nat_lit 148900340577599744), (nat_lit 295157193931480957440), (nat_lit
  81346346166059521), (nat_lit 313594666845249470480), (nat_lit 332041410991973535760), (nat_lit
  296300844276146765840), (nat_lit 314747588422870831120), (nat_lit 297453765853768126480),
  (nat_lit 18518819259934572561), (nat_lit 36965563406658637841), (nat_lit 1224996690831867921),
  (nat_lit 19671740837555933201), (nat_lit 2377918268453228561), (nat_lit 18590876927273205776),
  (nat_lit 1297054358170501136), (nat_lit 18451265265523032338), (nat_lit 313599170518176563472),
  (nat_lit 36898009412247097618), (nat_lit 1157442696420327698), (nat_lit 296305347949073858832),
  (nat_lit 19604186843144392978), (nat_lit 2310364274041688338), (nat_lit 18523322932861665553),
  (nat_lit 1229500363758960913), (nat_lit 18455768938450125330), (nat_lit 1161946369347420690),
  (nat_lit 295148204246801842432), (nat_lit 18447043140872376578), (nat_lit
  313594948393525907712), (nat_lit 36893787287596441858), (nat_lit 1153220571769671938), (nat_lit
  296301125824423203072), (nat_lit 19599964718493737218), (nat_lit 2306142149391032578), (nat_lit
  72356661486944513), (nat_lit 18519100808211009793), (nat_lit 1225278239108305153), (nat_lit
  144414328825577728), (nat_lit 4802667075404290), (nat_lit 295152707919728935424), (nat_lit
  18451546813799469570), (nat_lit 1157724244696764930), (nat_lit 76860334414037505), (nat_lit
  9306340002497282), (nat_lit 313594684506424541456), (nat_lit 296300861937321836816), (nat_lit
  18518836921109643537), (nat_lit 1225014352006938897), (nat_lit 18451282926698103314), (nat_lit
  1157460357595398674), (nat_lit 295148221907976913408), (nat_lit 18447060802047447554), (nat_lit
  1153238232944742914), (nat_lit 72374322662015489), (nat_lit 4820328250475266)]
/-- The packed raises of all exponents. -/
def Es72 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 313599152857001492496)), ((nat_lit 0), (nat_lit
  332045897003725557776)),
  ((nat_lit 0), (nat_lit 296305330287898787856)), ((nat_lit 0), (nat_lit 314752074434622853136)),
  ((nat_lit 0), (nat_lit 297458251865520148496)), ((nat_lit 0), (nat_lit 18523305271686594577)),
  ((nat_lit 0), (nat_lit 36970049418410659857)), ((nat_lit 0), (nat_lit 1229482702583889937)),
  ((nat_lit 0), (nat_lit 19676226849307955217)), ((nat_lit 0), (nat_lit 2382404280205250577)),
  ((nat_lit 0), (nat_lit 18595362939025227792)), ((nat_lit 0), (nat_lit 1301540369922523152)),
  ((nat_lit 0), (nat_lit 313603656529928585488)), ((nat_lit 0), (nat_lit 296309833960825880848)),
  ((nat_lit 0), (nat_lit 18527808944613687569)), ((nat_lit 0), (nat_lit 1233986375510982929)),
  ((nat_lit 0), (nat_lit 313594930732350836736)), ((nat_lit 0), (nat_lit 332041674879074902016)),
  ((nat_lit 0), (nat_lit 296301108163248132096)), ((nat_lit 0), (nat_lit 314747852309972197376)),
  ((nat_lit 0), (nat_lit 297454029740869492736)), ((nat_lit 0), (nat_lit 18519083147035938817)),
  ((nat_lit 0), (nat_lit 36965827293760004097)), ((nat_lit 0), (nat_lit 1225260577933234177)),
  ((nat_lit 0), (nat_lit 19672004724657299457)), ((nat_lit 0), (nat_lit 2378182155554594817)),
  ((nat_lit 0), (nat_lit 18591140814374572032)), ((nat_lit 0), (nat_lit 1297318245271867392)),
  ((nat_lit 0), (nat_lit 295152690258553864448)), ((nat_lit 0), (nat_lit 313599434405277929728)),
  ((nat_lit 0), (nat_lit 296305611836175225088)), ((nat_lit 0), (nat_lit 76842673238966529)),
  ((nat_lit 0), (nat_lit 18523586819963031809)), ((nat_lit 0), (nat_lit 1229764250860327169)),
  ((nat_lit 0), (nat_lit 148900340577599744)), ((nat_lit 0), (nat_lit 295157193931480957440)),
  ((nat_lit 0), (nat_lit 81346346166059521)), ((nat_lit 0), (nat_lit 313594666845249470480)),
  ((nat_lit 0), (nat_lit 332041410991973535760)), ((nat_lit 0), (nat_lit 296300844276146765840)),
  ((nat_lit 0), (nat_lit 314747588422870831120)), ((nat_lit 0), (nat_lit 297453765853768126480)),
  ((nat_lit 0), (nat_lit 18518819259934572561)), ((nat_lit 0), (nat_lit 36965563406658637841)),
  ((nat_lit 0), (nat_lit 1224996690831867921)), ((nat_lit 0), (nat_lit 19671740837555933201)),
  ((nat_lit 0), (nat_lit 2377918268453228561)), ((nat_lit 0), (nat_lit 18590876927273205776)),
  ((nat_lit 0), (nat_lit 1297054358170501136)), ((nat_lit 0), (nat_lit 18451265265523032338)),
  ((nat_lit 0), (nat_lit 313599170518176563472)), ((nat_lit 0), (nat_lit 36898009412247097618)),
  ((nat_lit 0), (nat_lit 1157442696420327698)), ((nat_lit 0), (nat_lit 296305347949073858832)),
  ((nat_lit 0), (nat_lit 19604186843144392978)), ((nat_lit 0), (nat_lit 2310364274041688338)),
  ((nat_lit 0), (nat_lit 18523322932861665553)), ((nat_lit 0), (nat_lit 1229500363758960913)),
  ((nat_lit 0), (nat_lit 18455768938450125330)), ((nat_lit 0), (nat_lit 1161946369347420690)),
  ((nat_lit 0), (nat_lit 295148204246801842432)), ((nat_lit 0), (nat_lit 18447043140872376578)),
  ((nat_lit 0), (nat_lit 313594948393525907712)), ((nat_lit 0), (nat_lit 36893787287596441858)),
  ((nat_lit 0), (nat_lit 1153220571769671938)), ((nat_lit 0), (nat_lit 296301125824423203072)),
  ((nat_lit 0), (nat_lit 19599964718493737218)), ((nat_lit 0), (nat_lit 2306142149391032578)),
  ((nat_lit 0), (nat_lit 72356661486944513)), ((nat_lit 0), (nat_lit 18519100808211009793)),
  ((nat_lit 0), (nat_lit 1225278239108305153)), ((nat_lit 0), (nat_lit 144414328825577728)),
  ((nat_lit 0), (nat_lit 4802667075404290)), ((nat_lit 0), (nat_lit 295152707919728935424)),
  ((nat_lit 0), (nat_lit 18451546813799469570)), ((nat_lit 0), (nat_lit 1157724244696764930)),
  ((nat_lit 0), (nat_lit 76860334414037505)), ((nat_lit 0), (nat_lit 9306340002497282)), ((nat_lit
  0), (nat_lit 313594684506424541456)), ((nat_lit 0), (nat_lit 296300861937321836816)), ((nat_lit
  0), (nat_lit 18518836921109643537)), ((nat_lit 0), (nat_lit 1225014352006938897)), ((nat_lit 0),
  (nat_lit 18451282926698103314)), ((nat_lit 0), (nat_lit 1157460357595398674)), ((nat_lit 0),
  (nat_lit 295148221907976913408)), ((nat_lit 0), (nat_lit 18447060802047447554)), ((nat_lit 0),
  (nat_lit 1153238232944742914)), ((nat_lit 0), (nat_lit 72374322662015489)), ((nat_lit 0),
  (nat_lit 4820328250475266)), ((nat_lit 268435456), (nat_lit 313594649257375174672)), ((nat_lit
  268435456), (nat_lit 332041393404099239952)), ((nat_lit 268435456), (nat_lit
  296300826688272470032)), ((nat_lit 268435456), (nat_lit 314747570834996535312)), ((nat_lit
  268435456), (nat_lit 297453748265893830672)), ((nat_lit 268435456), (nat_lit
  18518801672060276753)), ((nat_lit 268435456), (nat_lit 36965545818784342033)), ((nat_lit
  268435456), (nat_lit 1224979102957572113)), ((nat_lit 268435456), (nat_lit
  19671723249681637393)), ((nat_lit 268435456), (nat_lit 2377900680578932753)), ((nat_lit
  268435456), (nat_lit 18590859339398909968)), ((nat_lit 268435456), (nat_lit
  1297036770296205328)), ((nat_lit 268435456), (nat_lit 295152408783578202384)), ((nat_lit
  268435456), (nat_lit 18451247677648736530)), ((nat_lit 268435456), (nat_lit
  313599152930302267664)), ((nat_lit 268435456), (nat_lit 36897991824372801810)), ((nat_lit
  268435456), (nat_lit 1157425108546031890)), ((nat_lit 268435456), (nat_lit
  296305330361199563024)), ((nat_lit 268435456), (nat_lit 19604169255270097170)), ((nat_lit
  268435456), (nat_lit 2310346686167392530)), ((nat_lit 268435456), (nat_lit 76561198263304465)),
  ((nat_lit 268435456), (nat_lit 18523305344987369745)), ((nat_lit 268435456), (nat_lit
  1229482775884665105)), ((nat_lit 268435456), (nat_lit 148618865601937680)), ((nat_lit
  268435456), (nat_lit 295156912456505295376)), ((nat_lit 268435456), (nat_lit
  18455751350575829522)), ((nat_lit 268435456), (nat_lit 1161928781473124882)), ((nat_lit
  268435456), (nat_lit 81064871190397457)), ((nat_lit 268435456), (nat_lit
  295148186658927546624)), ((nat_lit 268435456), (nat_lit 18447025552998080770)), ((nat_lit
  268435456), (nat_lit 313594930805651611904)), ((nat_lit 268435456), (nat_lit
  36893769699722146050)), ((nat_lit 268435456), (nat_lit 1153202983895376130)), ((nat_lit
  268435456), (nat_lit 296301108236548907264)), ((nat_lit 268435456), (nat_lit
  19599947130619441410)), ((nat_lit 268435456), (nat_lit 2306124561516736770)), ((nat_lit
  268435456), (nat_lit 72339073612648705)), ((nat_lit 268435456), (nat_lit 18519083220336713985)),
  ((nat_lit 268435456), (nat_lit 1225260651234009345)), ((nat_lit 268435456), (nat_lit
  144396740951281920)), ((nat_lit 268435456), (nat_lit 4785079201108482)), ((nat_lit 268435456),
  (nat_lit 295152690331854639616)), ((nat_lit 268435456), (nat_lit 18451529225925173762)),
  ((nat_lit 268435456), (nat_lit 1157706656822469122)), ((nat_lit 268435456), (nat_lit
  76842746539741697)), ((nat_lit 268435456), (nat_lit 9288752128201474)), ((nat_lit 268435456),
  (nat_lit 295147922771826180368)), ((nat_lit 268435456), (nat_lit 18446761665896714514)),
  ((nat_lit 268435456), (nat_lit 313594666918550245648)), ((nat_lit 268435456), (nat_lit
  36893505812620779794)), ((nat_lit 268435456), (nat_lit 1152939096794009874)), ((nat_lit
  268435456), (nat_lit 296300844349447541008)), ((nat_lit 268435456), (nat_lit
  19599683243518075154)), ((nat_lit 268435456), (nat_lit 2305860674415370514)), ((nat_lit
  268435456), (nat_lit 72075186511282449)), ((nat_lit 268435456), (nat_lit 18518819333235347729)),
  ((nat_lit 268435456), (nat_lit 1224996764132643089)), ((nat_lit 268435456), (nat_lit
  144132853849915664)), ((nat_lit 268435456), (nat_lit 4521192099742226)), ((nat_lit 268435456),
  (nat_lit 295152426444753273360)), ((nat_lit 268435456), (nat_lit 18451265338823807506)),
  ((nat_lit 268435456), (nat_lit 1157442769721102866)), ((nat_lit 268435456), (nat_lit
  76578859438375441)), ((nat_lit 268435456), (nat_lit 9024865026835218)), ((nat_lit 268435456),
  (nat_lit 299067449086466)), ((nat_lit 268435456), (nat_lit 295148204320102617600)), ((nat_lit
  268435456), (nat_lit 18447043214173151746)), ((nat_lit 268435456), (nat_lit
  1153220645070447106)), ((nat_lit 268435456), (nat_lit 72356734787719681)), ((nat_lit 268435456),
  (nat_lit 4802740376179458)), ((nat_lit 268435456), (nat_lit 295147940433001251344)), ((nat_lit
  268435456), (nat_lit 18446779327071785490)), ((nat_lit 268435456), (nat_lit
  1152956757969080850)), ((nat_lit 268435456), (nat_lit 72092847686353425)), ((nat_lit 268435456),
  (nat_lit 4538853274813202)), ((nat_lit 268435456), (nat_lit 316728624157442)), ((nat_lit
  536870912), (nat_lit 295147905183951884560)), ((nat_lit 536870912), (nat_lit
  18446744078022418706)), ((nat_lit 536870912), (nat_lit 313594649330675949840)), ((nat_lit
  536870912), (nat_lit 36893488224746483986)), ((nat_lit 536870912), (nat_lit
  1152921508919714066)), ((nat_lit 536870912), (nat_lit 296300826761573245200)), ((nat_lit
  536870912), (nat_lit 19599665655643779346)), ((nat_lit 536870912), (nat_lit
  2305843086541074706)), ((nat_lit 536870912), (nat_lit 72057598636986641)), ((nat_lit 536870912),
  (nat_lit 18518801745361051921)), ((nat_lit 536870912), (nat_lit 1224979176258347281)), ((nat_lit
  536870912), (nat_lit 144115265975619856)), ((nat_lit 536870912), (nat_lit
  295152408856878977552)), ((nat_lit 536870912), (nat_lit 18451247750949511698)), ((nat_lit
  536870912), (nat_lit 1157425181846807058)), ((nat_lit 536870912), (nat_lit 76561271564079633)),
  ((nat_lit 536870912), (nat_lit 281479574790658)), ((nat_lit 536870912), (nat_lit
  295148186732228321792)), ((nat_lit 536870912), (nat_lit 18447025626298855938)), ((nat_lit
  536870912), (nat_lit 1153203057196151298)), ((nat_lit 536870912), (nat_lit 72339146913423873)),
  ((nat_lit 536870912), (nat_lit 4785152501883650)), ((nat_lit 536870912), (nat_lit
  17592473424402)), ((nat_lit 536870912), (nat_lit 295147922845126955536)), ((nat_lit 536870912),
  (nat_lit 18446761739197489682)), ((nat_lit 536870912), (nat_lit 1152939170094785042)), ((nat_lit
  536870912), (nat_lit 72075259812057617)), ((nat_lit 536870912), (nat_lit 4521265400517394)),
  ((nat_lit 536870912), (nat_lit 299140749861634)), ((nat_lit 536870912), (nat_lit
  35253648495378)), ((nat_lit 805306368), (nat_lit 295147905257252659728)), ((nat_lit 805306368),
  (nat_lit 18446744151323193874)), ((nat_lit 805306368), (nat_lit 1152921582220489234)), ((nat_lit
  805306368), (nat_lit 72057671937761809)), ((nat_lit 805306368), (nat_lit 281552875565826)),
  ((nat_lit 805306368), (nat_lit 17665774199570))]
/-- The packed raises of the exponents of numerators. -/
def Et72 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 313594649257375174672)), ((nat_lit
  268435456), (nat_lit
  332041393404099239952)), ((nat_lit 268435456), (nat_lit 296300826688272470032)), ((nat_lit
  268435456), (nat_lit 314747570834996535312)), ((nat_lit 268435456), (nat_lit
  297453748265893830672)), ((nat_lit 268435456), (nat_lit 18518801672060276753)), ((nat_lit
  268435456), (nat_lit 36965545818784342033)), ((nat_lit 268435456), (nat_lit
  1224979102957572113)), ((nat_lit 268435456), (nat_lit 19671723249681637393)), ((nat_lit
  268435456), (nat_lit 2377900680578932753)), ((nat_lit 268435456), (nat_lit
  18590859339398909968)), ((nat_lit 268435456), (nat_lit 1297036770296205328)), ((nat_lit
  268435456), (nat_lit 295152408783578202384)), ((nat_lit 268435456), (nat_lit
  18451247677648736530)), ((nat_lit 268435456), (nat_lit 313599152930302267664)), ((nat_lit
  268435456), (nat_lit 36897991824372801810)), ((nat_lit 268435456), (nat_lit
  1157425108546031890)), ((nat_lit 268435456), (nat_lit 296305330361199563024)), ((nat_lit
  268435456), (nat_lit 19604169255270097170)), ((nat_lit 268435456), (nat_lit
  2310346686167392530)), ((nat_lit 268435456), (nat_lit 76561198263304465)), ((nat_lit 268435456),
  (nat_lit 18523305344987369745)), ((nat_lit 268435456), (nat_lit 1229482775884665105)), ((nat_lit
  268435456), (nat_lit 148618865601937680)), ((nat_lit 268435456), (nat_lit
  295156912456505295376)), ((nat_lit 268435456), (nat_lit 18455751350575829522)), ((nat_lit
  268435456), (nat_lit 1161928781473124882)), ((nat_lit 268435456), (nat_lit 81064871190397457)),
  ((nat_lit 268435456), (nat_lit 295148186658927546624)), ((nat_lit 268435456), (nat_lit
  18447025552998080770)), ((nat_lit 268435456), (nat_lit 313594930805651611904)), ((nat_lit
  268435456), (nat_lit 36893769699722146050)), ((nat_lit 268435456), (nat_lit
  1153202983895376130)), ((nat_lit 268435456), (nat_lit 296301108236548907264)), ((nat_lit
  268435456), (nat_lit 19599947130619441410)), ((nat_lit 268435456), (nat_lit
  2306124561516736770)), ((nat_lit 268435456), (nat_lit 72339073612648705)), ((nat_lit 268435456),
  (nat_lit 18519083220336713985)), ((nat_lit 268435456), (nat_lit 1225260651234009345)), ((nat_lit
  268435456), (nat_lit 144396740951281920)), ((nat_lit 268435456), (nat_lit 4785079201108482)),
  ((nat_lit 268435456), (nat_lit 295152690331854639616)), ((nat_lit 268435456), (nat_lit
  18451529225925173762)), ((nat_lit 268435456), (nat_lit 1157706656822469122)), ((nat_lit
  268435456), (nat_lit 76842746539741697)), ((nat_lit 268435456), (nat_lit 9288752128201474)),
  ((nat_lit 268435456), (nat_lit 295147922771826180368)), ((nat_lit 268435456), (nat_lit
  18446761665896714514)), ((nat_lit 268435456), (nat_lit 313594666918550245648)), ((nat_lit
  268435456), (nat_lit 36893505812620779794)), ((nat_lit 268435456), (nat_lit
  1152939096794009874)), ((nat_lit 268435456), (nat_lit 296300844349447541008)), ((nat_lit
  268435456), (nat_lit 19599683243518075154)), ((nat_lit 268435456), (nat_lit
  2305860674415370514)), ((nat_lit 268435456), (nat_lit 72075186511282449)), ((nat_lit 268435456),
  (nat_lit 18518819333235347729)), ((nat_lit 268435456), (nat_lit 1224996764132643089)), ((nat_lit
  268435456), (nat_lit 144132853849915664)), ((nat_lit 268435456), (nat_lit 4521192099742226)),
  ((nat_lit 268435456), (nat_lit 295152426444753273360)), ((nat_lit 268435456), (nat_lit
  18451265338823807506)), ((nat_lit 268435456), (nat_lit 1157442769721102866)), ((nat_lit
  268435456), (nat_lit 76578859438375441)), ((nat_lit 268435456), (nat_lit 9024865026835218)),
  ((nat_lit 268435456), (nat_lit 299067449086466)), ((nat_lit 268435456), (nat_lit
  295148204320102617600)), ((nat_lit 268435456), (nat_lit 18447043214173151746)), ((nat_lit
  268435456), (nat_lit 1153220645070447106)), ((nat_lit 268435456), (nat_lit 72356734787719681)),
  ((nat_lit 268435456), (nat_lit 4802740376179458)), ((nat_lit 268435456), (nat_lit
  295147940433001251344)), ((nat_lit 268435456), (nat_lit 18446779327071785490)), ((nat_lit
  268435456), (nat_lit 1152956757969080850)), ((nat_lit 268435456), (nat_lit 72092847686353425)),
  ((nat_lit 268435456), (nat_lit 4538853274813202)), ((nat_lit 268435456), (nat_lit
  316728624157442)), ((nat_lit 536870912), (nat_lit 295147905183951884560)), ((nat_lit 536870912),
  (nat_lit 18446744078022418706)), ((nat_lit 536870912), (nat_lit 313594649330675949840)),
  ((nat_lit 536870912), (nat_lit 36893488224746483986)), ((nat_lit 536870912), (nat_lit
  1152921508919714066)), ((nat_lit 536870912), (nat_lit 296300826761573245200)), ((nat_lit
  536870912), (nat_lit 19599665655643779346)), ((nat_lit 536870912), (nat_lit
  2305843086541074706)), ((nat_lit 536870912), (nat_lit 72057598636986641)), ((nat_lit 536870912),
  (nat_lit 18518801745361051921)), ((nat_lit 536870912), (nat_lit 1224979176258347281)), ((nat_lit
  536870912), (nat_lit 144115265975619856)), ((nat_lit 536870912), (nat_lit
  295152408856878977552)), ((nat_lit 536870912), (nat_lit 18451247750949511698)), ((nat_lit
  536870912), (nat_lit 1157425181846807058)), ((nat_lit 536870912), (nat_lit 76561271564079633)),
  ((nat_lit 536870912), (nat_lit 281479574790658)), ((nat_lit 536870912), (nat_lit
  295148186732228321792)), ((nat_lit 536870912), (nat_lit 18447025626298855938)), ((nat_lit
  536870912), (nat_lit 1153203057196151298)), ((nat_lit 536870912), (nat_lit 72339146913423873)),
  ((nat_lit 536870912), (nat_lit 4785152501883650)), ((nat_lit 536870912), (nat_lit
  17592473424402)), ((nat_lit 536870912), (nat_lit 295147922845126955536)), ((nat_lit 536870912),
  (nat_lit 18446761739197489682)), ((nat_lit 536870912), (nat_lit 1152939170094785042)), ((nat_lit
  536870912), (nat_lit 72075259812057617)), ((nat_lit 536870912), (nat_lit 4521265400517394)),
  ((nat_lit 536870912), (nat_lit 299140749861634)), ((nat_lit 536870912), (nat_lit
  35253648495378)), ((nat_lit 805306368), (nat_lit 295147905257252659728)), ((nat_lit 805306368),
  (nat_lit 18446744151323193874)), ((nat_lit 805306368), (nat_lit 1152921582220489234)), ((nat_lit
  805306368), (nat_lit 72057671937761809)), ((nat_lit 805306368), (nat_lit 281552875565826)),
  ((nat_lit 805306368), (nat_lit 17665774199570))]
/-- The rows as pairs of natural numbers. -/
def V72 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C72 : Cols := ⟨[(nat_lit 1496577676626844588239306857251392433389204219625470), (nat_lit
  1461501637330902916937273381453158614163888537600), (nat_lit
  1427247692705958614646834706325089644338741248), (nat_lit
  1393796574906897534895901013302051889741823), (nat_lit
  1361129466417342403772118566455974297600), (nat_lit 1329226729373465791523943790255537152),
  (nat_lit 1296807801974698555859119109046272), (nat_lit 5066886160581084944864331695106),
  (nat_lit 1239150146850664126585241600)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  295147905252653531134), (nat_lit 18446744146724065280), (nat_lit 1152921577621360640), (nat_lit
  72057667338633215), (nat_lit 4503672927092992), (nat_lit 281548276437232), (nat_lit
  17661175070976), (nat_lit 0), (nat_lit 73300775168)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 215303196910), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
