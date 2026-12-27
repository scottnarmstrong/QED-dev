/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 70 to 70 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 70: 7 lines -/

/-- The exponents of the class 70. -/
noncomputable def A70 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184), (nat_lit 135424),
  (nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833), (nat_lit 1048849), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114128), (nat_lit 1114144), (nat_lit 1114368),
  (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1179664),
  (nat_lit 1179904), (nat_lit 16777233), (nat_lit 16777249), (nat_lit 16777473), (nat_lit
  16777489), (nat_lit 16777729), (nat_lit 16781328), (nat_lit 16781344), (nat_lit 16781568),
  (nat_lit 16781584), (nat_lit 16781824), (nat_lit 16785424), (nat_lit 16785664), (nat_lit
  16842753), (nat_lit 16842769), (nat_lit 16843009), (nat_lit 16846848), (nat_lit 16846864),
  (nat_lit 16847104), (nat_lit 16850944), (nat_lit 16908289), (nat_lit 16912384), (nat_lit
  17825793), (nat_lit 17825808), (nat_lit 17825809), (nat_lit 17825824), (nat_lit 17826048),
  (nat_lit 17826049), (nat_lit 17826064), (nat_lit 17826304), (nat_lit 17829888), (nat_lit
  17829904), (nat_lit 17830144), (nat_lit 17833984), (nat_lit 17891328), (nat_lit 17891344),
  (nat_lit 17891584), (nat_lit 17895424), (nat_lit 17956864), (nat_lit 33554449), (nat_lit
  33554689), (nat_lit 33558544), (nat_lit 33558784), (nat_lit 33619969), (nat_lit 33624064),
  (nat_lit 34603009), (nat_lit 34603024), (nat_lit 34603264), (nat_lit 34607104), (nat_lit
  34668544)].map (digsK 7)
/-- The exponents of the class 70 with the total power of the variables off the face, packed. -/
def tE70 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65553) (nat_lit 0) .leaf)
  (nat_lit 65569) (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf)) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0)
  .leaf)) (nat_lit 69664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69888) (nat_lit 0)
  .leaf) (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node (.node .leaf
  (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) .leaf))) (nat_lit 131089)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit
  135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) (.node (.node .leaf (nat_lit 1048593)
  (nat_lit 0) .leaf) (nat_lit 1048609) (nat_lit 0) .leaf)) (nat_lit 1048833) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) .leaf)
  (nat_lit 1052688) (nat_lit 0) (.node (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit
  1052928) (nat_lit 0) .leaf)))) (nat_lit 1052944) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit
  1057024) (nat_lit 0) .leaf)) (nat_lit 1114128) (nat_lit 0) (.node (.node .leaf (nat_lit 1114144)
  (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf)) (nat_lit 1114384) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf)
  (nat_lit 1118464) (nat_lit 0) (.node (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit
  1179904) (nat_lit 0) .leaf))) (nat_lit 16777233) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16777249) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit 16777489)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit 16781328)
  (nat_lit 0) .leaf)) (nat_lit 16781344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781568)
  (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16781824) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) .leaf)))))
  (nat_lit 16842753) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  16842769) (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0) (.node .leaf (nat_lit 16846848)
  (nat_lit 0) .leaf)) (nat_lit 16846864) (nat_lit 0) (.node (.node .leaf (nat_lit 16847104)
  (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) .leaf)) (nat_lit 16908289) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) .leaf)
  (nat_lit 17825808) (nat_lit 0) (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf)
  (nat_lit 17825824) (nat_lit 0) .leaf))) (nat_lit 17826048) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) .leaf)
  (nat_lit 17826304) (nat_lit 0) (.node (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf)
  (nat_lit 17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891344)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf) (nat_lit 17895424)
  (nat_lit 0) .leaf)))) (nat_lit 17956864) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33558544)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33558784) (nat_lit 0) .leaf) (nat_lit 33619969)
  (nat_lit 0) .leaf)) (nat_lit 33624064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34603009)
  (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0) (.node
  (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) .leaf)))
  (nat_lit 268435473) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 268435489) (nat_lit
  0) .leaf) (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435729) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268435969) (nat_lit 0) .leaf) (nat_lit 268439568) (nat_lit 0) .leaf)) (nat_lit
  268439584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268439808) (nat_lit 0) .leaf)
  (nat_lit 268439824) (nat_lit 0) .leaf) (nat_lit 268440064) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268443664) (nat_lit 0) .leaf) (nat_lit 268443904) (nat_lit 0) .leaf)))))) (nat_lit
  268500993) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  268501008) (nat_lit 0) .leaf) (nat_lit 268501009) (nat_lit 0) (.node .leaf (nat_lit 268501024)
  (nat_lit 0) .leaf)) (nat_lit 268501248) (nat_lit 0) (.node (.node .leaf (nat_lit 268501249)
  (nat_lit 0) .leaf) (nat_lit 268501264) (nat_lit 0) .leaf)) (nat_lit 268501504) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 268505088) (nat_lit 0) .leaf) (nat_lit 268505104) (nat_lit
  0) .leaf) (nat_lit 268505344) (nat_lit 0) (.node (.node .leaf (nat_lit 268509184) (nat_lit 0)
  .leaf) (nat_lit 268566529) (nat_lit 0) .leaf))) (nat_lit 268566544) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 268566784) (nat_lit 0) .leaf) (nat_lit 268570624) (nat_lit 0)
  .leaf) (nat_lit 269484033) (nat_lit 0) (.node (.node .leaf (nat_lit 269484048) (nat_lit 0)
  .leaf) (nat_lit 269484049) (nat_lit 0) .leaf)) (nat_lit 269484064) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 269484288) (nat_lit 0) .leaf) (nat_lit 269484289) (nat_lit 0) .leaf)
  (nat_lit 269484304) (nat_lit 0) (.node (.node .leaf (nat_lit 269484544) (nat_lit 0) .leaf)
  (nat_lit 269488128) (nat_lit 0) .leaf)))) (nat_lit 269488144) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 269488384) (nat_lit 0) .leaf) (nat_lit 269492224) (nat_lit 0)
  (.node .leaf (nat_lit 269549568) (nat_lit 0) .leaf)) (nat_lit 269549584) (nat_lit 0) (.node
  (.node .leaf (nat_lit 269549824) (nat_lit 0) .leaf) (nat_lit 269553664) (nat_lit 0) .leaf))
  (nat_lit 269615104) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285212673) (nat_lit 0)
  .leaf) (nat_lit 285212688) (nat_lit 0) .leaf) (nat_lit 285212689) (nat_lit 0) (.node (.node
  .leaf (nat_lit 285212704) (nat_lit 0) .leaf) (nat_lit 285212928) (nat_lit 0) .leaf))) (nat_lit
  285212929) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 285212944) (nat_lit 0) .leaf)
  (nat_lit 285213184) (nat_lit 0) .leaf) (nat_lit 285216768) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285216784) (nat_lit 0) .leaf) (nat_lit 285217024) (nat_lit 0) .leaf)) (nat_lit
  285220864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285278208) (nat_lit 0) .leaf)
  (nat_lit 285278209) (nat_lit 0) .leaf) (nat_lit 285278224) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285278464) (nat_lit 0) .leaf) (nat_lit 285282304) (nat_lit 0) .leaf))))) (nat_lit
  285343744) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 286261248)
  (nat_lit 0) .leaf) (nat_lit 286261249) (nat_lit 0) (.node .leaf (nat_lit 286261264) (nat_lit 0)
  .leaf)) (nat_lit 286261504) (nat_lit 0) (.node (.node .leaf (nat_lit 286265344) (nat_lit 0)
  .leaf) (nat_lit 286326784) (nat_lit 0) .leaf)) (nat_lit 301989889) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 301989904) (nat_lit 0) .leaf) (nat_lit 301990144) (nat_lit 0) .leaf)
  (nat_lit 301993984) (nat_lit 0) (.node (.node .leaf (nat_lit 302055424) (nat_lit 0) .leaf)
  (nat_lit 303038464) (nat_lit 0) .leaf))) (nat_lit 536870913) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 536870928) (nat_lit 0) .leaf) (nat_lit 536870929) (nat_lit 0) .leaf)
  (nat_lit 536870944) (nat_lit 0) (.node (.node .leaf (nat_lit 536871168) (nat_lit 0) .leaf)
  (nat_lit 536871169) (nat_lit 0) .leaf)) (nat_lit 536871184) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536871424) (nat_lit 0) .leaf) (nat_lit 536875008) (nat_lit 0) .leaf) (nat_lit
  536875024) (nat_lit 0) (.node (.node .leaf (nat_lit 536875264) (nat_lit 0) .leaf) (nat_lit
  536879104) (nat_lit 0) .leaf)))) (nat_lit 536936449) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 536936464) (nat_lit 0) .leaf) (nat_lit 536936704) (nat_lit 0) .leaf)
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
noncomputable def E70 : List (List ℕ) := (keysK tE70).map (digsK 8)
/-- The rows of the class 70, with the losses. -/
def U70 : List (List ℤ) := [[-2, 0, 0, -1, -1, -2, 0, 4], [-2, 0, 0, -1, 0, 0, 0, 2], [0, 0, 0, 0,
  0, -1, 0, 1], [0, 0, 0,
  0, 1, 1, 1, -1, 1], [0, 1, 1, 0, 0, 0, 1, -1, 1], [0, 1, 1, 0, 1, 1, 0, -1, 1], [0, 1, 1, 0, 1,
  1, 1, -2, 1], [1, 0, 0, 1, 0, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0,
  0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 70. -/
def S70 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 0,
  3, 1, 0, 1], [0, 0, 0, 3, 0, 1, 0, 1], [0, 0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 0, 0, 1, 0, 1], [3,
  0, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, 1, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0,
  1, 0, 0, 1], [0, 0, 0, 3, 0, 0, 1, 1], [0, 0, 0, 3, 1, 0, 0, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0,
  0, 3, 0, 1, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1, 1], [0, 3, 0, 0, 1, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1,
  1], [3, 0, 0, 0, 1, 0, 0, 1]]), ([0, 1, 1, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 0, 3, 1], [0, 0,
  1, 0, 0, 0, 1, 1], [0, 0, 1, 0, 0, 0, 3, 1], [0, 0, 1, 2, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 1, 1],
  [0, 1, 0, 0, 0, 0, 3, 1], [0, 1, 0, 2, 0, 0, 1, 1], [2, 0, 1, 0, 0, 0, 1, 1], [2, 1, 0, 0, 0, 0,
  1, 1]]), ([-2, 0, 0, -1, -1, -2, 0, 4], [[0, 0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 0, 2, 1, 1, 1], [0,
  0, 0, 2, 0, 1, 0, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 1, 0, 2, 1, 0, 1], [0, 0, 1, 2, 0, 1, 0,
  1], [0, 0, 1, 8, 0, 2, 1, 3], [0, 1, 0, 0, 2, 1, 0, 1], [0, 1, 0, 2, 0, 1, 0, 1], [0, 1, 0, 8,
  0, 2, 1, 3], [1, 0, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 2, 1], [1, 0, 2, 0, 0, 1, 0, 1], [1,
  2, 0, 0, 0, 1, 0, 1], [3, 0, 0, 0, 2, 0, 0, 2], [3, 0, 0, 0, 2, 0, 3, 2], [3, 0, 3, 0, 2, 0, 0,
  2], [3, 3, 0, 0, 2, 0, 0, 2]]), ([0, 1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0,
  0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 1, 1, 1, 0, 1],
  [0, 0, 0, 2, 1, 0, 1, 1], [0, 0, 0, 2, 2, 0, 0, 1], [0, 0, 1, 0, 0, 1, 0, 1], [0, 0, 1, 0, 1, 0,
  0, 1], [0, 0, 1, 2, 1, 0, 0, 1], [0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 1, 0, 0, 1], [0, 1, 0,
  2, 1, 0, 0, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 0, 0, 1], [1, 0, 0, 0, 2, 2, 0, 2],
  [1, 0, 0, 1, 1, 0, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 1, 1, 0, 0, 1], [1, 1, 0, 0, 0, 1,
  0, 1], [1, 1, 0, 1, 1, 0, 0, 1], [3, 0, 0, 0, 2, 0, 2, 2], [3, 0, 2, 0, 2, 0, 0, 2], [3, 2, 0,
  0, 2, 0, 0, 2]]), ([0, 1, 1, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 3, 0, 1, 1], [0, 0, 1, 0, 3, 0,
  0, 1], [0, 1, 0, 0, 3, 0, 0, 1], [1, 0, 0, 0, 2, 0, 1, 1], [1, 0, 1, 0, 2, 0, 0, 1], [1, 1, 0,
  0, 2, 0, 0, 1]]), ([-2, 0, 0, -1, 0, 0, 0, 2], [[1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 0, 2,
  1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 2, 1], [1, 0, 1, 0, 1, 0, 0, 1], [1, 0, 2, 0,
  0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 2, 1], [1,
  1, 0, 0, 1, 0, 0, 1], [1, 2, 0, 0, 0, 0, 1, 1], [1, 2, 0, 0, 1, 0, 0, 1]]), ([1, 0, 0, 1, 0, 1,
  0, -1, 1], [[0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0, 0, 0, 1, 2, 0, 1, 1], [0, 0,
  1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 2, 1], [0, 0, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 0, 0, 1],
  [0, 0, 2, 1, 0, 0, 1, 1], [0, 0, 2, 1, 1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0,
  2, 1], [0, 1, 0, 1, 1, 0, 0, 1], [0, 1, 0, 1, 2, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1, 1], [0, 2, 0,
  1, 1, 0, 0, 1]]), ([1, 1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1,
  2, 1], [0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 0, 1, 2, 1], [0, 1, 0,
  0, 0, 1, 2, 1]]), ([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1,
  0, 1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 2, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0,
  0, 1, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 2, 0, 0, 0, 1, 0, 1]]), ([1, 0, 0, 1, 1, 1, 1, -2,
  1], [[0, 0, 2, 0, 0, 1, 1, 1], [0, 0, 2, 0, 1, 1, 0, 1], [0, 0, 2, 1, 0, 1, 0, 1], [0, 2, 0, 0,
  0, 1, 1, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1, 0, 1, 0, 1]])]
theorem ok70 : FacetFamily.Ok 7 (A70.map fun a => (a, 1)) U70 ![28, 47, 47, 47, 51, 43, 60] 86 4
  S70 :=
  by decide +kernel
/-- The facet family of the class 70. -/
noncomputable def F70 : FacetFamily 7 := FacetFamily.ofCheck (A70.map fun a => (a, 1)) U70 _ _ 4
  S70 ok70
/-- The packed raises of the exponents. -/
def As70 : List ℕ := [(nat_lit 5017586445711756493057), (nat_lit 5312734352059358314753), (nat_lit
  4740885284606113218817), (nat_lit 5036033190953715040513), (nat_lit 4759332029848071766273),
  (nat_lit 296372884346718126354), (nat_lit 591520790694319948050), (nat_lit
  19671723241074852114), (nat_lit 314819629588676673810), (nat_lit 38118468483033399570), (nat_lit
  297525807024119480577), (nat_lit 20824645918476206337), (nat_lit 5017658504478338322688),
  (nat_lit 4740957343372695048448), (nat_lit 296444943113299955985), (nat_lit
  19743782007656681745), (nat_lit 5017518891717614370816), (nat_lit 5312666798065216192512),
  (nat_lit 4740817730611971096576), (nat_lit 5035965636959572918272), (nat_lit
  4759264475853929644032), (nat_lit 296305330352576004113), (nat_lit 591453236700177825809),
  (nat_lit 19604169246932729873), (nat_lit 314752075594534551569), (nat_lit 38050914488891277329),
  (nat_lit 297458253029977358336), (nat_lit 20757091924334084096), (nat_lit
  295224466441756479521), (nat_lit 590372372789358301217), (nat_lit 18523305336113205281),
  (nat_lit 313671211683715026977), (nat_lit 36970050578071752737), (nat_lit
  296377389119157833744), (nat_lit 19676228013514559504), (nat_lit 295296525208338309152),
  (nat_lit 18595364102695034912), (nat_lit 5017514669523974816002), (nat_lit
  5312662575871576637698), (nat_lit 4740813508418331541762), (nat_lit 5035961414765933363458),
  (nat_lit 4759260253660290089218), (nat_lit 296301108158936449299), (nat_lit
  591449014506538270995), (nat_lit 19599947053293175059), (nat_lit 314747853400894996755),
  (nat_lit 38046692295251722515), (nat_lit 297454030836337803522), (nat_lit 20752869730694529282),
  (nat_lit 4722438821942954823937), (nat_lit 5017586728290556645633), (nat_lit
  4740885567184913371393), (nat_lit 1225260577916457234), (nat_lit 296373166925518278930),
  (nat_lit 19672005819875004690), (nat_lit 2378183255317811457), (nat_lit 4722510880709536653568),
  (nat_lit 1297319344498286865), (nat_lit 4722371267948812701696), (nat_lit
  295152690253974802466), (nat_lit 5017519174296414523392), (nat_lit 590300596601576624162),
  (nat_lit 18451529148331528226), (nat_lit 4740818013190771249152), (nat_lit
  313599435495933349922), (nat_lit 36898274390290075682), (nat_lit 1157706583774334993), (nat_lit
  296305612931376156689), (nat_lit 19604451825732882449), (nat_lit 2310629261175689216), (nat_lit
  76842672954810401), (nat_lit 295224749020556632097), (nat_lit 18523587914913357857), (nat_lit
  1229765350356164624), (nat_lit 148901439536640032), (nat_lit 5017514952102774968578), (nat_lit
  4740813790997131694338), (nat_lit 296301390737736601875), (nat_lit 19600229632093327635),
  (nat_lit 4722439104521754976513), (nat_lit 1225543156716609810), (nat_lit
  4722371550527612854272), (nat_lit 295152972832774955042), (nat_lit 18451811727131680802),
  (nat_lit 1157989162574487569), (nat_lit 77125251754962977)]
/-- The packed raises of all exponents. -/
def Es70 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 5017586445711756493057)), ((nat_lit 0), (nat_lit
  5312734352059358314753)), ((nat_lit 0), (nat_lit 4740885284606113218817)), ((nat_lit 0),
  (nat_lit 5036033190953715040513)), ((nat_lit 0), (nat_lit 4759332029848071766273)), ((nat_lit
  0), (nat_lit 296372884346718126354)), ((nat_lit 0), (nat_lit 591520790694319948050)), ((nat_lit
  0), (nat_lit 19671723241074852114)), ((nat_lit 0), (nat_lit 314819629588676673810)), ((nat_lit
  0), (nat_lit 38118468483033399570)), ((nat_lit 0), (nat_lit 297525807024119480577)), ((nat_lit
  0), (nat_lit 20824645918476206337)), ((nat_lit 0), (nat_lit 5017658504478338322688)), ((nat_lit
  0), (nat_lit 4740957343372695048448)), ((nat_lit 0), (nat_lit 296444943113299955985)), ((nat_lit
  0), (nat_lit 19743782007656681745)), ((nat_lit 0), (nat_lit 5017518891717614370816)), ((nat_lit
  0), (nat_lit 5312666798065216192512)), ((nat_lit 0), (nat_lit 4740817730611971096576)),
  ((nat_lit 0), (nat_lit 5035965636959572918272)), ((nat_lit 0), (nat_lit
  4759264475853929644032)), ((nat_lit 0), (nat_lit 296305330352576004113)), ((nat_lit 0), (nat_lit
  591453236700177825809)), ((nat_lit 0), (nat_lit 19604169246932729873)), ((nat_lit 0), (nat_lit
  314752075594534551569)), ((nat_lit 0), (nat_lit 38050914488891277329)), ((nat_lit 0), (nat_lit
  297458253029977358336)), ((nat_lit 0), (nat_lit 20757091924334084096)), ((nat_lit 0), (nat_lit
  295224466441756479521)), ((nat_lit 0), (nat_lit 590372372789358301217)), ((nat_lit 0), (nat_lit
  18523305336113205281)), ((nat_lit 0), (nat_lit 313671211683715026977)), ((nat_lit 0), (nat_lit
  36970050578071752737)), ((nat_lit 0), (nat_lit 296377389119157833744)), ((nat_lit 0), (nat_lit
  19676228013514559504)), ((nat_lit 0), (nat_lit 295296525208338309152)), ((nat_lit 0), (nat_lit
  18595364102695034912)), ((nat_lit 0), (nat_lit 5017514669523974816002)), ((nat_lit 0), (nat_lit
  5312662575871576637698)), ((nat_lit 0), (nat_lit 4740813508418331541762)), ((nat_lit 0),
  (nat_lit 5035961414765933363458)), ((nat_lit 0), (nat_lit 4759260253660290089218)), ((nat_lit
  0), (nat_lit 296301108158936449299)), ((nat_lit 0), (nat_lit 591449014506538270995)), ((nat_lit
  0), (nat_lit 19599947053293175059)), ((nat_lit 0), (nat_lit 314747853400894996755)), ((nat_lit
  0), (nat_lit 38046692295251722515)), ((nat_lit 0), (nat_lit 297454030836337803522)), ((nat_lit
  0), (nat_lit 20752869730694529282)), ((nat_lit 0), (nat_lit 4722438821942954823937)), ((nat_lit
  0), (nat_lit 5017586728290556645633)), ((nat_lit 0), (nat_lit 4740885567184913371393)),
  ((nat_lit 0), (nat_lit 1225260577916457234)), ((nat_lit 0), (nat_lit 296373166925518278930)),
  ((nat_lit 0), (nat_lit 19672005819875004690)), ((nat_lit 0), (nat_lit 2378183255317811457)),
  ((nat_lit 0), (nat_lit 4722510880709536653568)), ((nat_lit 0), (nat_lit 1297319344498286865)),
  ((nat_lit 0), (nat_lit 4722371267948812701696)), ((nat_lit 0), (nat_lit 295152690253974802466)),
  ((nat_lit 0), (nat_lit 5017519174296414523392)), ((nat_lit 0), (nat_lit 590300596601576624162)),
  ((nat_lit 0), (nat_lit 18451529148331528226)), ((nat_lit 0), (nat_lit 4740818013190771249152)),
  ((nat_lit 0), (nat_lit 313599435495933349922)), ((nat_lit 0), (nat_lit 36898274390290075682)),
  ((nat_lit 0), (nat_lit 1157706583774334993)), ((nat_lit 0), (nat_lit 296305612931376156689)),
  ((nat_lit 0), (nat_lit 19604451825732882449)), ((nat_lit 0), (nat_lit 2310629261175689216)),
  ((nat_lit 0), (nat_lit 76842672954810401)), ((nat_lit 0), (nat_lit 295224749020556632097)),
  ((nat_lit 0), (nat_lit 18523587914913357857)), ((nat_lit 0), (nat_lit 1229765350356164624)),
  ((nat_lit 0), (nat_lit 148901439536640032)), ((nat_lit 0), (nat_lit 5017514952102774968578)),
  ((nat_lit 0), (nat_lit 4740813790997131694338)), ((nat_lit 0), (nat_lit 296301390737736601875)),
  ((nat_lit 0), (nat_lit 19600229632093327635)), ((nat_lit 0), (nat_lit 4722439104521754976513)),
  ((nat_lit 0), (nat_lit 1225543156716609810)), ((nat_lit 0), (nat_lit 4722371550527612854272)),
  ((nat_lit 0), (nat_lit 295152972832774955042)), ((nat_lit 0), (nat_lit 18451811727131680802)),
  ((nat_lit 0), (nat_lit 1157989162574487569)), ((nat_lit 0), (nat_lit 77125251754962977)),
  ((nat_lit 268435456), (nat_lit 5017514388117987066114)), ((nat_lit 268435456), (nat_lit
  5312662294465588887810)), ((nat_lit 268435456), (nat_lit 4740813227012343791874)), ((nat_lit
  268435456), (nat_lit 5035961133359945613570)), ((nat_lit 268435456), (nat_lit
  4759259972254302339330)), ((nat_lit 268435456), (nat_lit 296300826752948699411)), ((nat_lit
  268435456), (nat_lit 591448733100550521107)), ((nat_lit 268435456), (nat_lit
  19599665647305425171)), ((nat_lit 268435456), (nat_lit 314747571994907246867)), ((nat_lit
  268435456), (nat_lit 38046410889263972627)), ((nat_lit 268435456), (nat_lit
  297453749430350053634)), ((nat_lit 268435456), (nat_lit 20752588324706779394)), ((nat_lit
  268435456), (nat_lit 4722438540536967074049)), ((nat_lit 268435456), (nat_lit
  295219962842129174819)), ((nat_lit 268435456), (nat_lit 5017586446884568895745)), ((nat_lit
  268435456), (nat_lit 590367869189730996515)), ((nat_lit 268435456), (nat_lit
  18518801736485900579)), ((nat_lit 268435456), (nat_lit 4740885285778925621505)), ((nat_lit
  268435456), (nat_lit 313666708084087722275)), ((nat_lit 268435456), (nat_lit
  36965546978444448035)), ((nat_lit 268435456), (nat_lit 1224979171928707346)), ((nat_lit
  268435456), (nat_lit 296372885519530529042)), ((nat_lit 268435456), (nat_lit
  19671724413887254802)), ((nat_lit 268435456), (nat_lit 2377901849330061569)), ((nat_lit
  268435456), (nat_lit 4722510599303548903680)), ((nat_lit 268435456), (nat_lit
  295292021608711004450)), ((nat_lit 268435456), (nat_lit 18590860503067730210)), ((nat_lit
  268435456), (nat_lit 1297037938510536977)), ((nat_lit 268435456), (nat_lit
  4722370986542824951808)), ((nat_lit 268435456), (nat_lit 295152408847987052578)), ((nat_lit
  268435456), (nat_lit 5017518892890426773504)), ((nat_lit 268435456), (nat_lit
  590300315195588874274)), ((nat_lit 268435456), (nat_lit 18451247742343778338)), ((nat_lit
  268435456), (nat_lit 4740817731784783499264)), ((nat_lit 268435456), (nat_lit
  313599154089945600034)), ((nat_lit 268435456), (nat_lit 36897992984302325794)), ((nat_lit
  268435456), (nat_lit 1157425177786585105)), ((nat_lit 268435456), (nat_lit
  296305331525388406801)), ((nat_lit 268435456), (nat_lit 19604170419745132561)), ((nat_lit
  268435456), (nat_lit 2310347855187939328)), ((nat_lit 268435456), (nat_lit 76561266967060513)),
  ((nat_lit 268435456), (nat_lit 295224467614568882209)), ((nat_lit 268435456), (nat_lit
  18523306508925607969)), ((nat_lit 268435456), (nat_lit 1229483944368414736)), ((nat_lit
  268435456), (nat_lit 148620033548890144)), ((nat_lit 268435456), (nat_lit
  4722366764349185396994)), ((nat_lit 268435456), (nat_lit 295148186654347497764)), ((nat_lit
  268435456), (nat_lit 5017514670696787218690)), ((nat_lit 268435456), (nat_lit
  590296093001949319460)), ((nat_lit 268435456), (nat_lit 18447025548704223524)), ((nat_lit
  268435456), (nat_lit 4740813509591143944450)), ((nat_lit 268435456), (nat_lit
  313594931896306045220)), ((nat_lit 268435456), (nat_lit 36893770790662770980)), ((nat_lit
  268435456), (nat_lit 1153202984147030291)), ((nat_lit 268435456), (nat_lit
  296301109331748851987)), ((nat_lit 268435456), (nat_lit 19599948226105577747)), ((nat_lit
  268435456), (nat_lit 2306125661548384514)), ((nat_lit 268435456), (nat_lit 72339073327505699)),
  ((nat_lit 268435456), (nat_lit 4722438823115767226625)), ((nat_lit 268435456), (nat_lit
  295220245420929327395)), ((nat_lit 268435456), (nat_lit 18519084315286053155)), ((nat_lit
  268435456), (nat_lit 1225261750728859922)), ((nat_lit 268435456), (nat_lit 144397839909335330)),
  ((nat_lit 268435456), (nat_lit 4785079185383458)), ((nat_lit 268435456), (nat_lit
  4722371269121625104384)), ((nat_lit 268435456), (nat_lit 295152691426787205154)), ((nat_lit
  268435456), (nat_lit 18451530321143930914)), ((nat_lit 268435456), (nat_lit
  1157707756586737681)), ((nat_lit 268435456), (nat_lit 76843845767213089)), ((nat_lit 268435456),
  (nat_lit 4722367046927985549570)), ((nat_lit 268435456), (nat_lit 295148469233147650340)),
  ((nat_lit 268435456), (nat_lit 18447308127504376100)), ((nat_lit 268435456), (nat_lit
  1153485562947182867)), ((nat_lit 268435456), (nat_lit 72621652127658275)), ((nat_lit 268435456),
  (nat_lit 5067657985536034)), ((nat_lit 536870912), (nat_lit 4722366482943197647106)), ((nat_lit
  536870912), (nat_lit 295147905248359747876)), ((nat_lit 536870912), (nat_lit
  5017514389290799468802)), ((nat_lit 536870912), (nat_lit 590295811595961569572)), ((nat_lit
  536870912), (nat_lit 18446744142716473636)), ((nat_lit 536870912), (nat_lit
  4740813228185156194562)), ((nat_lit 536870912), (nat_lit 313594650490318295332)), ((nat_lit
  536870912), (nat_lit 36893489384675021092)), ((nat_lit 536870912), (nat_lit
  1152921578159280403)), ((nat_lit 536870912), (nat_lit 296300827925761102099)), ((nat_lit
  536870912), (nat_lit 19599666820117827859)), ((nat_lit 536870912), (nat_lit
  2305844255560634626)), ((nat_lit 536870912), (nat_lit 4722438541709779476737)), ((nat_lit
  536870912), (nat_lit 295219964014941577507)), ((nat_lit 536870912), (nat_lit
  18518802909298303267)), ((nat_lit 536870912), (nat_lit 1224980344741110034)), ((nat_lit
  536870912), (nat_lit 4503673197633570)), ((nat_lit 536870912), (nat_lit
  4722370987715637354496)), ((nat_lit 536870912), (nat_lit 295152410020799455266)), ((nat_lit
  536870912), (nat_lit 18451248915156181026)), ((nat_lit 536870912), (nat_lit
  1157426350598987793)), ((nat_lit 536870912), (nat_lit 76562439779463201)), ((nat_lit 536870912),
  (nat_lit 281479558078756)), ((nat_lit 536870912), (nat_lit 4722366765521997799682)), ((nat_lit
  536870912), (nat_lit 295148187827159900452)), ((nat_lit 536870912), (nat_lit
  18447026721516626212)), ((nat_lit 536870912), (nat_lit 1153204156959432979)), ((nat_lit
  536870912), (nat_lit 72340246139908387)), ((nat_lit 536870912), (nat_lit 4786251997786146)),
  ((nat_lit 536870912), (nat_lit 564058358231332)), ((nat_lit 805306368), (nat_lit
  4722366484116010049794)), ((nat_lit 805306368), (nat_lit 295147906421172150564)), ((nat_lit
  805306368), (nat_lit 18446745315528876324)), ((nat_lit 805306368), (nat_lit
  1152922750971683091)), ((nat_lit 805306368), (nat_lit 4504846010036258)), ((nat_lit 805306368),
  (nat_lit 282652370481444))]
/-- The packed raises of the exponents of numerators. -/
def Et70 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 5017514388117987066114)), ((nat_lit
  268435456), (nat_lit
  5312662294465588887810)), ((nat_lit 268435456), (nat_lit 4740813227012343791874)), ((nat_lit
  268435456), (nat_lit 5035961133359945613570)), ((nat_lit 268435456), (nat_lit
  4759259972254302339330)), ((nat_lit 268435456), (nat_lit 296300826752948699411)), ((nat_lit
  268435456), (nat_lit 591448733100550521107)), ((nat_lit 268435456), (nat_lit
  19599665647305425171)), ((nat_lit 268435456), (nat_lit 314747571994907246867)), ((nat_lit
  268435456), (nat_lit 38046410889263972627)), ((nat_lit 268435456), (nat_lit
  297453749430350053634)), ((nat_lit 268435456), (nat_lit 20752588324706779394)), ((nat_lit
  268435456), (nat_lit 4722438540536967074049)), ((nat_lit 268435456), (nat_lit
  295219962842129174819)), ((nat_lit 268435456), (nat_lit 5017586446884568895745)), ((nat_lit
  268435456), (nat_lit 590367869189730996515)), ((nat_lit 268435456), (nat_lit
  18518801736485900579)), ((nat_lit 268435456), (nat_lit 4740885285778925621505)), ((nat_lit
  268435456), (nat_lit 313666708084087722275)), ((nat_lit 268435456), (nat_lit
  36965546978444448035)), ((nat_lit 268435456), (nat_lit 1224979171928707346)), ((nat_lit
  268435456), (nat_lit 296372885519530529042)), ((nat_lit 268435456), (nat_lit
  19671724413887254802)), ((nat_lit 268435456), (nat_lit 2377901849330061569)), ((nat_lit
  268435456), (nat_lit 4722510599303548903680)), ((nat_lit 268435456), (nat_lit
  295292021608711004450)), ((nat_lit 268435456), (nat_lit 18590860503067730210)), ((nat_lit
  268435456), (nat_lit 1297037938510536977)), ((nat_lit 268435456), (nat_lit
  4722370986542824951808)), ((nat_lit 268435456), (nat_lit 295152408847987052578)), ((nat_lit
  268435456), (nat_lit 5017518892890426773504)), ((nat_lit 268435456), (nat_lit
  590300315195588874274)), ((nat_lit 268435456), (nat_lit 18451247742343778338)), ((nat_lit
  268435456), (nat_lit 4740817731784783499264)), ((nat_lit 268435456), (nat_lit
  313599154089945600034)), ((nat_lit 268435456), (nat_lit 36897992984302325794)), ((nat_lit
  268435456), (nat_lit 1157425177786585105)), ((nat_lit 268435456), (nat_lit
  296305331525388406801)), ((nat_lit 268435456), (nat_lit 19604170419745132561)), ((nat_lit
  268435456), (nat_lit 2310347855187939328)), ((nat_lit 268435456), (nat_lit 76561266967060513)),
  ((nat_lit 268435456), (nat_lit 295224467614568882209)), ((nat_lit 268435456), (nat_lit
  18523306508925607969)), ((nat_lit 268435456), (nat_lit 1229483944368414736)), ((nat_lit
  268435456), (nat_lit 148620033548890144)), ((nat_lit 268435456), (nat_lit
  4722366764349185396994)), ((nat_lit 268435456), (nat_lit 295148186654347497764)), ((nat_lit
  268435456), (nat_lit 5017514670696787218690)), ((nat_lit 268435456), (nat_lit
  590296093001949319460)), ((nat_lit 268435456), (nat_lit 18447025548704223524)), ((nat_lit
  268435456), (nat_lit 4740813509591143944450)), ((nat_lit 268435456), (nat_lit
  313594931896306045220)), ((nat_lit 268435456), (nat_lit 36893770790662770980)), ((nat_lit
  268435456), (nat_lit 1153202984147030291)), ((nat_lit 268435456), (nat_lit
  296301109331748851987)), ((nat_lit 268435456), (nat_lit 19599948226105577747)), ((nat_lit
  268435456), (nat_lit 2306125661548384514)), ((nat_lit 268435456), (nat_lit 72339073327505699)),
  ((nat_lit 268435456), (nat_lit 4722438823115767226625)), ((nat_lit 268435456), (nat_lit
  295220245420929327395)), ((nat_lit 268435456), (nat_lit 18519084315286053155)), ((nat_lit
  268435456), (nat_lit 1225261750728859922)), ((nat_lit 268435456), (nat_lit 144397839909335330)),
  ((nat_lit 268435456), (nat_lit 4785079185383458)), ((nat_lit 268435456), (nat_lit
  4722371269121625104384)), ((nat_lit 268435456), (nat_lit 295152691426787205154)), ((nat_lit
  268435456), (nat_lit 18451530321143930914)), ((nat_lit 268435456), (nat_lit
  1157707756586737681)), ((nat_lit 268435456), (nat_lit 76843845767213089)), ((nat_lit 268435456),
  (nat_lit 4722367046927985549570)), ((nat_lit 268435456), (nat_lit 295148469233147650340)),
  ((nat_lit 268435456), (nat_lit 18447308127504376100)), ((nat_lit 268435456), (nat_lit
  1153485562947182867)), ((nat_lit 268435456), (nat_lit 72621652127658275)), ((nat_lit 268435456),
  (nat_lit 5067657985536034)), ((nat_lit 536870912), (nat_lit 4722366482943197647106)), ((nat_lit
  536870912), (nat_lit 295147905248359747876)), ((nat_lit 536870912), (nat_lit
  5017514389290799468802)), ((nat_lit 536870912), (nat_lit 590295811595961569572)), ((nat_lit
  536870912), (nat_lit 18446744142716473636)), ((nat_lit 536870912), (nat_lit
  4740813228185156194562)), ((nat_lit 536870912), (nat_lit 313594650490318295332)), ((nat_lit
  536870912), (nat_lit 36893489384675021092)), ((nat_lit 536870912), (nat_lit
  1152921578159280403)), ((nat_lit 536870912), (nat_lit 296300827925761102099)), ((nat_lit
  536870912), (nat_lit 19599666820117827859)), ((nat_lit 536870912), (nat_lit
  2305844255560634626)), ((nat_lit 536870912), (nat_lit 4722438541709779476737)), ((nat_lit
  536870912), (nat_lit 295219964014941577507)), ((nat_lit 536870912), (nat_lit
  18518802909298303267)), ((nat_lit 536870912), (nat_lit 1224980344741110034)), ((nat_lit
  536870912), (nat_lit 4503673197633570)), ((nat_lit 536870912), (nat_lit
  4722370987715637354496)), ((nat_lit 536870912), (nat_lit 295152410020799455266)), ((nat_lit
  536870912), (nat_lit 18451248915156181026)), ((nat_lit 536870912), (nat_lit
  1157426350598987793)), ((nat_lit 536870912), (nat_lit 76562439779463201)), ((nat_lit 536870912),
  (nat_lit 281479558078756)), ((nat_lit 536870912), (nat_lit 4722366765521997799682)), ((nat_lit
  536870912), (nat_lit 295148187827159900452)), ((nat_lit 536870912), (nat_lit
  18447026721516626212)), ((nat_lit 536870912), (nat_lit 1153204156959432979)), ((nat_lit
  536870912), (nat_lit 72340246139908387)), ((nat_lit 536870912), (nat_lit 4786251997786146)),
  ((nat_lit 536870912), (nat_lit 564058358231332)), ((nat_lit 805306368), (nat_lit
  4722366484116010049794)), ((nat_lit 805306368), (nat_lit 295147906421172150564)), ((nat_lit
  805306368), (nat_lit 18446745315528876324)), ((nat_lit 805306368), (nat_lit
  1152922750971683091)), ((nat_lit 805306368), (nat_lit 4504846010036258)), ((nat_lit 805306368),
  (nat_lit 282652370481444))]
/-- The rows as pairs of natural numbers. -/
def V70 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 4)], [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 2),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C70 : Cols := ⟨[(nat_lit 1532495540865888858357050221825425850637623616289634302), (nat_lit
  1496577676626844586943767942608035573825326469349376), (nat_lit
  1461501637330901621398358739278044717307477884928), (nat_lit
  1427247692704663075733402636468379630488779775), (nat_lit
  1393796573611358621461469973351704876285951), (nat_lit
  1361128170878428970521671361626765262846), (nat_lit 1327931189222091321198613167268167680),
  (nat_lit 5188491428435029831745470955784196), (nat_lit 1268889750375080065623287398400)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 4722366484042439720926), (nat_lit 295147906347601821696),
  (nat_lit 18446745241958547456), (nat_lit 1152922677401354223), (nat_lit 72058766581829631),
  (nat_lit 4504772439707390), (nat_lit 282578800152576), (nat_lit 0), (nat_lit 1172812402688)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3444866879196), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
