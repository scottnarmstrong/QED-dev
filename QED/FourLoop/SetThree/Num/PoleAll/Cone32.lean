/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 65 to 65 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 65: 7 lines -/

/-- The exponents of the class 65. -/
noncomputable def A65 : List (List ℕ) := [(nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864),
  (nat_lit 1049089), (nat_lit 1049104),
  (nat_lit 1052673), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052929), (nat_lit 1052944),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114144),
  (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118208),
  (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 16777473), (nat_lit 16777488),
  (nat_lit 16777504), (nat_lit 16777729), (nat_lit 16777744), (nat_lit 16781313), (nat_lit
  16781328), (nat_lit 16781344), (nat_lit 16781569), (nat_lit 16781584), (nat_lit 16785409),
  (nat_lit 16785424), (nat_lit 16842753), (nat_lit 16842768), (nat_lit 16842784), (nat_lit
  16843008), (nat_lit 16843009), (nat_lit 16843024), (nat_lit 16843264), (nat_lit 16846848),
  (nat_lit 16846849), (nat_lit 16846864), (nat_lit 16847104), (nat_lit 16850944), (nat_lit
  16908289), (nat_lit 16908304), (nat_lit 16908544), (nat_lit 16912384), (nat_lit 17826048),
  (nat_lit 17826064), (nat_lit 17826304), (nat_lit 17829888), (nat_lit 17829904), (nat_lit
  17830144), (nat_lit 17833984), (nat_lit 17891328), (nat_lit 17891344), (nat_lit 17891584),
  (nat_lit 17895424), (nat_lit 17956864), (nat_lit 33554689), (nat_lit 33554704), (nat_lit
  33558529), (nat_lit 33558544), (nat_lit 33619969), (nat_lit 33619984), (nat_lit 33620224),
  (nat_lit 33624064), (nat_lit 34603264), (nat_lit 34607104), (nat_lit 34668544)].map (digsK 7)
/-- The exponents of the class 65 with the total power of the variables off the face, packed. -/
def tE65 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1048833) (nat_lit 0)
  .leaf) (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1049089) (nat_lit 0) .leaf) (nat_lit 1049104) (nat_lit 0) .leaf)) (nat_lit 1052673)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052704)
  (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0) (.node (.node .leaf (nat_lit 1052944) (nat_lit
  0) .leaf) (nat_lit 1056769) (nat_lit 0) .leaf))) (nat_lit 1056784) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) .leaf)
  (nat_lit 1114144) (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit
  1114369) (nat_lit 0) .leaf)) (nat_lit 1114384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1114624) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf))))
  (nat_lit 1122304) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1179649)
  (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) .leaf))
  (nat_lit 16777488) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf)
  (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit 16777744) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781313) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) .leaf))) (nat_lit 16781344)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16781569) (nat_lit 0) .leaf) (nat_lit
  16781584) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node (.node .leaf (nat_lit
  16785424) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) .leaf)) (nat_lit 16842768) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit
  0) .leaf) (nat_lit 16843009) (nat_lit 0) (.node (.node .leaf (nat_lit 16843024) (nat_lit 0)
  .leaf) (nat_lit 16843264) (nat_lit 0) .leaf))))) (nat_lit 16846848) (nat_lit 0) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf) (nat_lit 16846864)
  (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) (.node (.node .leaf (nat_lit 16850944)
  (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) .leaf)) (nat_lit 16908304) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf) (nat_lit 16912384) (nat_lit 0) .leaf)
  (nat_lit 17826048) (nat_lit 0) (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf)
  (nat_lit 17826304) (nat_lit 0) .leaf))) (nat_lit 17829888) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) .leaf)
  (nat_lit 17833984) (nat_lit 0) (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf)
  (nat_lit 17891344) (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit 33554689)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554704) (nat_lit 0) .leaf) (nat_lit 33558529)
  (nat_lit 0) .leaf)))) (nat_lit 33558544) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33620224)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 34603264)
  (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34668544)
  (nat_lit 0) .leaf) (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435728) (nat_lit 0) (.node
  (.node .leaf (nat_lit 268435744) (nat_lit 0) .leaf) (nat_lit 268435969) (nat_lit 0) .leaf)))
  (nat_lit 268435984) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 268439553) (nat_lit
  0) .leaf) (nat_lit 268439568) (nat_lit 0) .leaf) (nat_lit 268439584) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268439809) (nat_lit 0) .leaf) (nat_lit 268439824) (nat_lit 0) .leaf)) (nat_lit
  268443649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268443664) (nat_lit 0) .leaf)
  (nat_lit 268500993) (nat_lit 0) .leaf) (nat_lit 268501008) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268501024) (nat_lit 0) .leaf) (nat_lit 268501248) (nat_lit 0) .leaf)))))) (nat_lit
  268501249) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  268501264) (nat_lit 0) .leaf) (nat_lit 268501504) (nat_lit 0) .leaf) (nat_lit 268505088)
  (nat_lit 0) (.node (.node .leaf (nat_lit 268505089) (nat_lit 0) .leaf) (nat_lit 268505104)
  (nat_lit 0) .leaf)) (nat_lit 268505344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  268509184) (nat_lit 0) .leaf) (nat_lit 268566529) (nat_lit 0) .leaf) (nat_lit 268566544)
  (nat_lit 0) (.node (.node .leaf (nat_lit 268566784) (nat_lit 0) .leaf) (nat_lit 268570624)
  (nat_lit 0) .leaf))) (nat_lit 269484033) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  269484048) (nat_lit 0) .leaf) (nat_lit 269484064) (nat_lit 0) .leaf) (nat_lit 269484288)
  (nat_lit 0) (.node (.node .leaf (nat_lit 269484289) (nat_lit 0) .leaf) (nat_lit 269484304)
  (nat_lit 0) .leaf)) (nat_lit 269484544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  269488128) (nat_lit 0) .leaf) (nat_lit 269488129) (nat_lit 0) .leaf) (nat_lit 269488144)
  (nat_lit 0) (.node (.node .leaf (nat_lit 269488384) (nat_lit 0) .leaf) (nat_lit 269492224)
  (nat_lit 0) .leaf)))) (nat_lit 269549568) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 269549569) (nat_lit 0) .leaf) (nat_lit 269549584) (nat_lit 0) .leaf) (nat_lit
  269549824) (nat_lit 0) (.node (.node .leaf (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit
  269615104) (nat_lit 0) .leaf)) (nat_lit 285212673) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 285212688) (nat_lit 0) .leaf) (nat_lit 285212704) (nat_lit 0) .leaf) (nat_lit
  285212928) (nat_lit 0) (.node (.node .leaf (nat_lit 285212929) (nat_lit 0) .leaf) (nat_lit
  285212944) (nat_lit 0) .leaf))) (nat_lit 285213184) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 285216768) (nat_lit 0) .leaf) (nat_lit 285216769) (nat_lit 0) .leaf) (nat_lit
  285216784) (nat_lit 0) (.node (.node .leaf (nat_lit 285217024) (nat_lit 0) .leaf) (nat_lit
  285220864) (nat_lit 0) .leaf)) (nat_lit 285278208) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 285278209) (nat_lit 0) .leaf) (nat_lit 285278224) (nat_lit 0) .leaf) (nat_lit
  285278464) (nat_lit 0) (.node (.node .leaf (nat_lit 285282304) (nat_lit 0) .leaf) (nat_lit
  285343744) (nat_lit 0) .leaf))))) (nat_lit 286261248) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 286261264) (nat_lit 0) .leaf) (nat_lit 286261504) (nat_lit 0)
  .leaf) (nat_lit 286265344) (nat_lit 0) (.node (.node .leaf (nat_lit 286326784) (nat_lit 0)
  .leaf) (nat_lit 301989889) (nat_lit 0) .leaf)) (nat_lit 301989904) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 301990144) (nat_lit 0) .leaf) (nat_lit 301993984) (nat_lit 0) .leaf)
  (nat_lit 302055424) (nat_lit 0) (.node (.node .leaf (nat_lit 303038464) (nat_lit 0) .leaf)
  (nat_lit 536870913) (nat_lit 0) .leaf))) (nat_lit 536870928) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 536870944) (nat_lit 0) .leaf) (nat_lit 536871168) (nat_lit 0) .leaf)
  (nat_lit 536871169) (nat_lit 0) (.node (.node .leaf (nat_lit 536871184) (nat_lit 0) .leaf)
  (nat_lit 536871424) (nat_lit 0) .leaf)) (nat_lit 536875008) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536875009) (nat_lit 0) .leaf) (nat_lit 536875024) (nat_lit 0) .leaf) (nat_lit
  536875264) (nat_lit 0) (.node (.node .leaf (nat_lit 536879104) (nat_lit 0) .leaf) (nat_lit
  536936448) (nat_lit 0) .leaf)))) (nat_lit 536936449) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 536936464) (nat_lit 0) .leaf) (nat_lit 536936704) (nat_lit 0) .leaf)
  (nat_lit 536940544) (nat_lit 0) (.node (.node .leaf (nat_lit 537001984) (nat_lit 0) .leaf)
  (nat_lit 537919488) (nat_lit 0) .leaf)) (nat_lit 537919489) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 537919504) (nat_lit 0) .leaf) (nat_lit 537919744) (nat_lit 0) .leaf) (nat_lit
  537923584) (nat_lit 0) (.node (.node .leaf (nat_lit 537985024) (nat_lit 0) .leaf) (nat_lit
  553648128) (nat_lit 0) .leaf))) (nat_lit 553648129) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 553648144) (nat_lit 0) .leaf) (nat_lit 553648384) (nat_lit 0) .leaf) (nat_lit
  553652224) (nat_lit 0) (.node (.node .leaf (nat_lit 553713664) (nat_lit 0) .leaf) (nat_lit
  554696704) (nat_lit 0) .leaf)) (nat_lit 570425344) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 805306369) (nat_lit 0) .leaf) (nat_lit 805306384) (nat_lit 0) .leaf) (nat_lit
  805371904) (nat_lit 0) (.node (.node .leaf (nat_lit 806354944) (nat_lit 0) .leaf) (nat_lit
  822083584) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E65 : List (List ℕ) := (keysK tE65).map (digsK 8)
/-- The rows of the class 65, with the losses. -/
def U65 : List (List ℤ) := [[-2, -1, 0, 0, 0, -2, -1, 4], [-2, -1, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0,
  0, -1, 0, 1], [0, 0, 0,
  0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 1, 0, 0, -1, 1], [1, 1, 0, 0, 1, 1, 0, -1, 1], [1, 1, 0, 0, 1,
  1, 1, -2, 1], [1, 1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0,
  0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 65. -/
def S65 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 0,
  3, 1, 0, 1], [0, 0, 0, 3, 0, 1, 0, 1], [0, 0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 0, 0, 1, 0, 1], [3,
  0, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0,
  3, 0, 1, 1], [0, 0, 0, 3, 0, 0, 1, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0, 3, 0, 0, 0, 0, 1, 1], [3,
  0, 0, 0, 0, 0, 1, 1]]), ([1, 1, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 0,
  1, 0, 3, 1], [0, 0, 0, 2, 1, 0, 1, 1], [0, 0, 2, 0, 1, 0, 1, 1], [0, 1, 0, 0, 0, 0, 1, 1], [0,
  1, 0, 0, 0, 0, 3, 1], [0, 1, 0, 2, 0, 0, 1, 1], [0, 1, 2, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 0, 1,
  1], [1, 0, 0, 0, 0, 0, 3, 1], [1, 0, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 0, 0, 1, 1]]), ([1, 1, 0,
  0, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 2, 0, 1, 1,
  1], [0, 0, 0, 2, 1, 1, 0, 1], [0, 0, 2, 0, 0, 1, 1, 1], [0, 0, 2, 0, 1, 1, 0, 1], [0, 1, 0, 0,
  0, 1, 0, 1], [0, 1, 0, 2, 0, 1, 0, 1], [0, 1, 2, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 0, 1], [1,
  0, 0, 2, 0, 1, 0, 1], [1, 0, 2, 0, 0, 1, 0, 1]]), ([1, 1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1,
  1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0, 0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 0, 1, 0, 1, 1], [0,
  0, 1, 0, 1, 0, 2, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 1, 0, 0, 2, 0, 1, 1], [1, 0, 0, 0, 2, 0, 1,
  1]]), ([1, 1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 0, 2, 1, 1, 1], [0, 0, 0, 1, 1, 1, 0, 1], [0, 0,
  0, 1, 2, 1, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 1, 0, 2, 1, 0, 1], [0, 1, 0, 0, 2, 1, 0, 1],
  [1, 0, 0, 0, 2, 1, 0, 1]]), ([-2, -1, 0, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 0, 1, 1], [0, 2, 0, 0,
  0, 0, 2, 1], [0, 2, 0, 0, 0, 1, 0, 1], [0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 0, 1, 0, 1, 1], [0,
  2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1, 0, 0, 1, 1], [0, 2, 0, 1, 0, 1, 0, 1], [0, 2, 1, 0, 0, 0, 1,
  1], [0, 2, 1, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 2, 1]]), ([-2, -1, 0, 0, 0, -2, -1, 4], [[0, 0,
  0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 0, 1, 1, 2, 8, 3],
  [0, 0, 1, 0, 0, 1, 2, 1], [0, 0, 1, 0, 1, 2, 8, 3], [1, 0, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1, 0,
  2, 1], [1, 0, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 0, 0, 2, 1], [2, 0, 0, 1, 1, 0, 8, 3], [2, 0, 1,
  0, 1, 0, 8, 3]]), ([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 0, 1,
  1, 1], [0, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 0, 0, 2, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0,
  0, 1, 1, 0, 1], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 0, 1, 1],
  [0, 1, 1, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 0, 0,
  1, 1], [1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1]]), ([1, 1,
  1, 1, 1, 1, 0, -2, 1], [[0, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 0,
  2, 1], [0, 1, 1, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1, 2, 2, 2], [1, 0, 0, 1, 0, 2, 2, 2], [1, 0, 1,
  0, 0, 2, 2, 2], [1, 2, 0, 0, 0, 1, 2, 2], [2, 0, 0, 0, 1, 1, 2, 2], [2, 0, 0, 1, 0, 1, 2, 2],
  [2, 0, 1, 0, 0, 1, 2, 2]]), ([0, 0, 1, 1, 1, 0, 0, -1, 1], [])]
theorem ok65 : FacetFamily.Ok 7 (A65.map fun a => (a, 1)) U65 ![21, 36, 42, 42, 51, 43, 62] 79 4
  S65 :=
  by decide +kernel
/-- The facet family of the class 65. -/
noncomputable def F65 : FacetFamily 7 := FacetFamily.ofCheck (A65.map fun a => (a, 1)) U65 _ _ 4
  S65 ok65
/-- The packed raises of the exponents. -/
def As65 : List ℕ := [(nat_lit 296301108232488747008), (nat_lit 19599947126845472785), (nat_lit
  38046692373367357440), (nat_lit 297454030909890166784), (nat_lit 20752869804246892561), (nat_lit
  295220244321919827968), (nat_lit 18519083216276553745), (nat_lit 36965828462798438400), (nat_lit
  296373166999321247744), (nat_lit 19672005893677973521), (nat_lit 295292303088752328704),
  (nat_lit 18591141983109054481), (nat_lit 295152690322963693568), (nat_lit 18451529217320419345),
  (nat_lit 36898274463842304000), (nat_lit 1157706648199954466), (nat_lit 296305613000365113344),
  (nat_lit 19604451894721839121), (nat_lit 2310629325601374242), (nat_lit 76842737631035426),
  (nat_lit 295224749089796194304), (nat_lit 18523587984152920081), (nat_lit 1229765415032455202),
  (nat_lit 148901504463536162), (nat_lit 295157195090840059904), (nat_lit 18456033985196785681),
  (nat_lit 1162211416076320802), (nat_lit 81347505507401762), (nat_lit 5018667309558168289537),
  (nat_lit 4741966148452525015314), (nat_lit 4760412893699046899969), (nat_lit
  5019820232235569709313), (nat_lit 4743119071129926435090), (nat_lit 5017586445647599370497),
  (nat_lit 4740885284541956096274), (nat_lit 4759332029788477980929), (nat_lit
  5018739368325000790273), (nat_lit 4742038207219357516050), (nat_lit 5017658504414431871233),
  (nat_lit 4740957343308788597010), (nat_lit 5017518891648643236097), (nat_lit
  4740817730542999961874), (nat_lit 4759264475789521846529), (nat_lit 4723523907973879496995),
  (nat_lit 5018671814326044655873), (nat_lit 4741970653220401381650), (nat_lit
  4724676830651280916771), (nat_lit 4722443044063310577955), (nat_lit 5017590950415475736833),
  (nat_lit 4740889789309832462610), (nat_lit 4723595966740711997731), (nat_lit
  4722515102830143078691), (nat_lit 5017523396416519602433), (nat_lit 4740822235310876328210),
  (nat_lit 4723528412741755863331), (nat_lit 4722447548831186944291), (nat_lit
  4723519685853792178209), (nat_lit 4741966431100314062864), (nat_lit 4724672608531193597985),
  (nat_lit 4722438821943223259169), (nat_lit 4740885567189745143824), (nat_lit
  4723591744620624678945), (nat_lit 4722510880710055759905), (nat_lit 4722371267944267124769),
  (nat_lit 4740818013190789009424), (nat_lit 4723524190621668544545), (nat_lit
  4722443326711099625505), (nat_lit 4722375772712143491105), (nat_lit 9741033793531636879616),
  (nat_lit 9464332632425993605393), (nat_lit 9739952929621067960576), (nat_lit
  9463251768515424686353), (nat_lit 9739885375622111826176), (nat_lit 9463184214516468551953),
  (nat_lit 9445890391947348087074), (nat_lit 9444809528036779168034), (nat_lit
  9445886169827260768288), (nat_lit 9444805305916691849248), (nat_lit 9444737751917735714848)]
/-- The packed raises of all exponents. -/
def Es65 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 296301108232488747008)), ((nat_lit 0), (nat_lit
  19599947126845472785)),
  ((nat_lit 0), (nat_lit 38046692373367357440)), ((nat_lit 0), (nat_lit 297454030909890166784)),
  ((nat_lit 0), (nat_lit 20752869804246892561)), ((nat_lit 0), (nat_lit 295220244321919827968)),
  ((nat_lit 0), (nat_lit 18519083216276553745)), ((nat_lit 0), (nat_lit 36965828462798438400)),
  ((nat_lit 0), (nat_lit 296373166999321247744)), ((nat_lit 0), (nat_lit 19672005893677973521)),
  ((nat_lit 0), (nat_lit 295292303088752328704)), ((nat_lit 0), (nat_lit 18591141983109054481)),
  ((nat_lit 0), (nat_lit 295152690322963693568)), ((nat_lit 0), (nat_lit 18451529217320419345)),
  ((nat_lit 0), (nat_lit 36898274463842304000)), ((nat_lit 0), (nat_lit 1157706648199954466)),
  ((nat_lit 0), (nat_lit 296305613000365113344)), ((nat_lit 0), (nat_lit 19604451894721839121)),
  ((nat_lit 0), (nat_lit 2310629325601374242)), ((nat_lit 0), (nat_lit 76842737631035426)),
  ((nat_lit 0), (nat_lit 295224749089796194304)), ((nat_lit 0), (nat_lit 18523587984152920081)),
  ((nat_lit 0), (nat_lit 1229765415032455202)), ((nat_lit 0), (nat_lit 148901504463536162)),
  ((nat_lit 0), (nat_lit 295157195090840059904)), ((nat_lit 0), (nat_lit 18456033985196785681)),
  ((nat_lit 0), (nat_lit 1162211416076320802)), ((nat_lit 0), (nat_lit 81347505507401762)),
  ((nat_lit 0), (nat_lit 5018667309558168289537)), ((nat_lit 0), (nat_lit
  4741966148452525015314)), ((nat_lit 0), (nat_lit 4760412893699046899969)), ((nat_lit 0),
  (nat_lit 5019820232235569709313)), ((nat_lit 0), (nat_lit 4743119071129926435090)), ((nat_lit
  0), (nat_lit 5017586445647599370497)), ((nat_lit 0), (nat_lit 4740885284541956096274)),
  ((nat_lit 0), (nat_lit 4759332029788477980929)), ((nat_lit 0), (nat_lit
  5018739368325000790273)), ((nat_lit 0), (nat_lit 4742038207219357516050)), ((nat_lit 0),
  (nat_lit 5017658504414431871233)), ((nat_lit 0), (nat_lit 4740957343308788597010)), ((nat_lit
  0), (nat_lit 5017518891648643236097)), ((nat_lit 0), (nat_lit 4740817730542999961874)),
  ((nat_lit 0), (nat_lit 4759264475789521846529)), ((nat_lit 0), (nat_lit
  4723523907973879496995)), ((nat_lit 0), (nat_lit 5018671814326044655873)), ((nat_lit 0),
  (nat_lit 4741970653220401381650)), ((nat_lit 0), (nat_lit 4724676830651280916771)), ((nat_lit
  0), (nat_lit 4722443044063310577955)), ((nat_lit 0), (nat_lit 5017590950415475736833)),
  ((nat_lit 0), (nat_lit 4740889789309832462610)), ((nat_lit 0), (nat_lit
  4723595966740711997731)), ((nat_lit 0), (nat_lit 4722515102830143078691)), ((nat_lit 0),
  (nat_lit 5017523396416519602433)), ((nat_lit 0), (nat_lit 4740822235310876328210)), ((nat_lit
  0), (nat_lit 4723528412741755863331)), ((nat_lit 0), (nat_lit 4722447548831186944291)),
  ((nat_lit 0), (nat_lit 4723519685853792178209)), ((nat_lit 0), (nat_lit
  4741966431100314062864)), ((nat_lit 0), (nat_lit 4724672608531193597985)), ((nat_lit 0),
  (nat_lit 4722438821943223259169)), ((nat_lit 0), (nat_lit 4740885567189745143824)), ((nat_lit
  0), (nat_lit 4723591744620624678945)), ((nat_lit 0), (nat_lit 4722510880710055759905)),
  ((nat_lit 0), (nat_lit 4722371267944267124769)), ((nat_lit 0), (nat_lit
  4740818013190789009424)), ((nat_lit 0), (nat_lit 4723524190621668544545)), ((nat_lit 0),
  (nat_lit 4722443326711099625505)), ((nat_lit 0), (nat_lit 4722375772712143491105)), ((nat_lit
  0), (nat_lit 9741033793531636879616)), ((nat_lit 0), (nat_lit 9464332632425993605393)),
  ((nat_lit 0), (nat_lit 9739952929621067960576)), ((nat_lit 0), (nat_lit
  9463251768515424686353)), ((nat_lit 0), (nat_lit 9739885375622111826176)), ((nat_lit 0),
  (nat_lit 9463184214516468551953)), ((nat_lit 0), (nat_lit 9445890391947348087074)), ((nat_lit
  0), (nat_lit 9444809528036779168034)), ((nat_lit 0), (nat_lit 9445886169827260768288)),
  ((nat_lit 0), (nat_lit 9444805305916691849248)), ((nat_lit 0), (nat_lit
  9444737751917735714848)), ((nat_lit 268435456), (nat_lit 296300826757512102146)), ((nat_lit
  268435456), (nat_lit 19599665651868827923)), ((nat_lit 268435456), (nat_lit
  38046410898390712578)), ((nat_lit 268435456), (nat_lit 297453749434913521922)), ((nat_lit
  268435456), (nat_lit 20752588329270247699)), ((nat_lit 268435456), (nat_lit
  295219962846943183106)), ((nat_lit 268435456), (nat_lit 18518801741299908883)), ((nat_lit
  268435456), (nat_lit 36965546987821793538)), ((nat_lit 268435456), (nat_lit
  296372885524344602882)), ((nat_lit 268435456), (nat_lit 19671724418701328659)), ((nat_lit
  268435456), (nat_lit 295292021613775683842)), ((nat_lit 268435456), (nat_lit
  18590860508132409619)), ((nat_lit 268435456), (nat_lit 295152408847987048706)), ((nat_lit
  268435456), (nat_lit 18451247742343774483)), ((nat_lit 268435456), (nat_lit
  36897992988865659138)), ((nat_lit 268435456), (nat_lit 1157425173223309604)), ((nat_lit
  268435456), (nat_lit 296305331525388468482)), ((nat_lit 268435456), (nat_lit
  19604170419745194259)), ((nat_lit 268435456), (nat_lit 2310347850624729380)), ((nat_lit
  268435456), (nat_lit 76561262654390564)), ((nat_lit 268435456), (nat_lit
  295224467614819549442)), ((nat_lit 268435456), (nat_lit 18523306509176275219)), ((nat_lit
  268435456), (nat_lit 1229483940055810340)), ((nat_lit 268435456), (nat_lit 148620029486891300)),
  ((nat_lit 268435456), (nat_lit 295156913615863415042)), ((nat_lit 268435456), (nat_lit
  18455752510220140819)), ((nat_lit 268435456), (nat_lit 1161929941099675940)), ((nat_lit
  268435456), (nat_lit 81066030530756900)), ((nat_lit 268435456), (nat_lit
  295148186727899729920)), ((nat_lit 268435456), (nat_lit 18447025622256455697)), ((nat_lit
  268435456), (nat_lit 36893770868778340352)), ((nat_lit 268435456), (nat_lit
  1153203053135990818)), ((nat_lit 268435456), (nat_lit 296301109405301149696)), ((nat_lit
  268435456), (nat_lit 19599948299657875473)), ((nat_lit 268435456), (nat_lit
  2306125730537410594)), ((nat_lit 268435456), (nat_lit 72339142567071778)), ((nat_lit 268435456),
  (nat_lit 295220245494732230656)), ((nat_lit 268435456), (nat_lit 18519084389088956433)),
  ((nat_lit 268435456), (nat_lit 1225261819968491554)), ((nat_lit 268435456), (nat_lit
  144397909399572514)), ((nat_lit 268435456), (nat_lit 4785143610937378)), ((nat_lit 268435456),
  (nat_lit 295152691495776096256)), ((nat_lit 268435456), (nat_lit 18451530390132822033)),
  ((nat_lit 268435456), (nat_lit 1157707821012357154)), ((nat_lit 268435456), (nat_lit
  76843910443438114)), ((nat_lit 268435456), (nat_lit 9289911487303714)), ((nat_lit 268435456),
  (nat_lit 5017514388053579272449)), ((nat_lit 268435456), (nat_lit 4740813226947935998226)),
  ((nat_lit 268435456), (nat_lit 4759259972194457882881)), ((nat_lit 268435456), (nat_lit
  4723519404378815533347)), ((nat_lit 268435456), (nat_lit 5018667310730980692225)), ((nat_lit
  268435456), (nat_lit 4741966149625337418002)), ((nat_lit 268435456), (nat_lit
  4724672327056216953123)), ((nat_lit 268435456), (nat_lit 4722438540468246614307)), ((nat_lit
  268435456), (nat_lit 5017586446820411773185)), ((nat_lit 268435456), (nat_lit
  4740885285714768498962)), ((nat_lit 268435456), (nat_lit 4723591463145648034083)), ((nat_lit
  268435456), (nat_lit 4722510599235079115043)), ((nat_lit 268435456), (nat_lit
  4722370986469290479907)), ((nat_lit 268435456), (nat_lit 5017518892821455638785)), ((nat_lit
  268435456), (nat_lit 4740817731715812364562)), ((nat_lit 268435456), (nat_lit
  4723523909146691899683)), ((nat_lit 268435456), (nat_lit 4722443045236122980643)), ((nat_lit
  268435456), (nat_lit 4722375491237166846243)), ((nat_lit 268435456), (nat_lit
  4722366764349203161121)), ((nat_lit 268435456), (nat_lit 4740813509595725045776)), ((nat_lit
  268435456), (nat_lit 4723519687026604580897)), ((nat_lit 268435456), (nat_lit
  4722438823116035661857)), ((nat_lit 268435456), (nat_lit 4722371269117079527457)), ((nat_lit
  268435456), (nat_lit 9739880872027047862528)), ((nat_lit 268435456), (nat_lit
  9463179710921404588305)), ((nat_lit 268435456), (nat_lit 9445885888352284123426)), ((nat_lit
  268435456), (nat_lit 9444805024441715204386)), ((nat_lit 268435456), (nat_lit
  9444737470442759069986)), ((nat_lit 268435456), (nat_lit 9444733248322671751200)), ((nat_lit
  536870912), (nat_lit 295147905252923085058)), ((nat_lit 536870912), (nat_lit
  18446744147279810835)), ((nat_lit 536870912), (nat_lit 36893489393801695490)), ((nat_lit
  536870912), (nat_lit 1152921578159345956)), ((nat_lit 536870912), (nat_lit
  296300827930324504834)), ((nat_lit 536870912), (nat_lit 19599666824681230611)), ((nat_lit
  536870912), (nat_lit 2305844255560765732)), ((nat_lit 536870912), (nat_lit 72057667590426916)),
  ((nat_lit 536870912), (nat_lit 295219964019755585794)), ((nat_lit 536870912), (nat_lit
  18518802914112311571)), ((nat_lit 536870912), (nat_lit 1224980344991846692)), ((nat_lit
  536870912), (nat_lit 144116434422927652)), ((nat_lit 536870912), (nat_lit 4503668634292516)),
  ((nat_lit 536870912), (nat_lit 295152410020799451394)), ((nat_lit 536870912), (nat_lit
  18451248915156177171)), ((nat_lit 536870912), (nat_lit 1157426346035712292)), ((nat_lit
  536870912), (nat_lit 76562435466793252)), ((nat_lit 536870912), (nat_lit 9008436510658852)),
  ((nat_lit 536870912), (nat_lit 281548546973730)), ((nat_lit 536870912), (nat_lit
  295148187900712132608)), ((nat_lit 536870912), (nat_lit 18447026795068858385)), ((nat_lit
  536870912), (nat_lit 1153204225948393506)), ((nat_lit 536870912), (nat_lit 72340315379474466)),
  ((nat_lit 536870912), (nat_lit 4786316423340066)), ((nat_lit 536870912), (nat_lit
  4722366482874226516259)), ((nat_lit 536870912), (nat_lit 5017514389226391675137)), ((nat_lit
  536870912), (nat_lit 4740813228120748400914)), ((nat_lit 536870912), (nat_lit
  4723519405551627936035)), ((nat_lit 536870912), (nat_lit 4722438541641059016995)), ((nat_lit
  536870912), (nat_lit 4722370987642102882595)), ((nat_lit 536870912), (nat_lit
  4722366765522015563809)), ((nat_lit 536870912), (nat_lit 9444732966847695106338)), ((nat_lit
  805306368), (nat_lit 295147906425735487746)), ((nat_lit 805306368), (nat_lit
  18446745320092213523)), ((nat_lit 805306368), (nat_lit 4504841446695204)), ((nat_lit 805306368),
  (nat_lit 282721359376418)), ((nat_lit 805306368), (nat_lit 4722366484047038918947))]
/-- The packed raises of the exponents of numerators. -/
def Et65 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 296300826757512102146)), ((nat_lit
  268435456), (nat_lit
  19599665651868827923)), ((nat_lit 268435456), (nat_lit 38046410898390712578)), ((nat_lit
  268435456), (nat_lit 297453749434913521922)), ((nat_lit 268435456), (nat_lit
  20752588329270247699)), ((nat_lit 268435456), (nat_lit 295219962846943183106)), ((nat_lit
  268435456), (nat_lit 18518801741299908883)), ((nat_lit 268435456), (nat_lit
  36965546987821793538)), ((nat_lit 268435456), (nat_lit 296372885524344602882)), ((nat_lit
  268435456), (nat_lit 19671724418701328659)), ((nat_lit 268435456), (nat_lit
  295292021613775683842)), ((nat_lit 268435456), (nat_lit 18590860508132409619)), ((nat_lit
  268435456), (nat_lit 295152408847987048706)), ((nat_lit 268435456), (nat_lit
  18451247742343774483)), ((nat_lit 268435456), (nat_lit 36897992988865659138)), ((nat_lit
  268435456), (nat_lit 1157425173223309604)), ((nat_lit 268435456), (nat_lit
  296305331525388468482)), ((nat_lit 268435456), (nat_lit 19604170419745194259)), ((nat_lit
  268435456), (nat_lit 2310347850624729380)), ((nat_lit 268435456), (nat_lit 76561262654390564)),
  ((nat_lit 268435456), (nat_lit 295224467614819549442)), ((nat_lit 268435456), (nat_lit
  18523306509176275219)), ((nat_lit 268435456), (nat_lit 1229483940055810340)), ((nat_lit
  268435456), (nat_lit 148620029486891300)), ((nat_lit 268435456), (nat_lit
  295156913615863415042)), ((nat_lit 268435456), (nat_lit 18455752510220140819)), ((nat_lit
  268435456), (nat_lit 1161929941099675940)), ((nat_lit 268435456), (nat_lit 81066030530756900)),
  ((nat_lit 268435456), (nat_lit 295148186727899729920)), ((nat_lit 268435456), (nat_lit
  18447025622256455697)), ((nat_lit 268435456), (nat_lit 36893770868778340352)), ((nat_lit
  268435456), (nat_lit 1153203053135990818)), ((nat_lit 268435456), (nat_lit
  296301109405301149696)), ((nat_lit 268435456), (nat_lit 19599948299657875473)), ((nat_lit
  268435456), (nat_lit 2306125730537410594)), ((nat_lit 268435456), (nat_lit 72339142567071778)),
  ((nat_lit 268435456), (nat_lit 295220245494732230656)), ((nat_lit 268435456), (nat_lit
  18519084389088956433)), ((nat_lit 268435456), (nat_lit 1225261819968491554)), ((nat_lit
  268435456), (nat_lit 144397909399572514)), ((nat_lit 268435456), (nat_lit 4785143610937378)),
  ((nat_lit 268435456), (nat_lit 295152691495776096256)), ((nat_lit 268435456), (nat_lit
  18451530390132822033)), ((nat_lit 268435456), (nat_lit 1157707821012357154)), ((nat_lit
  268435456), (nat_lit 76843910443438114)), ((nat_lit 268435456), (nat_lit 9289911487303714)),
  ((nat_lit 268435456), (nat_lit 5017514388053579272449)), ((nat_lit 268435456), (nat_lit
  4740813226947935998226)), ((nat_lit 268435456), (nat_lit 4759259972194457882881)), ((nat_lit
  268435456), (nat_lit 4723519404378815533347)), ((nat_lit 268435456), (nat_lit
  5018667310730980692225)), ((nat_lit 268435456), (nat_lit 4741966149625337418002)), ((nat_lit
  268435456), (nat_lit 4724672327056216953123)), ((nat_lit 268435456), (nat_lit
  4722438540468246614307)), ((nat_lit 268435456), (nat_lit 5017586446820411773185)), ((nat_lit
  268435456), (nat_lit 4740885285714768498962)), ((nat_lit 268435456), (nat_lit
  4723591463145648034083)), ((nat_lit 268435456), (nat_lit 4722510599235079115043)), ((nat_lit
  268435456), (nat_lit 4722370986469290479907)), ((nat_lit 268435456), (nat_lit
  5017518892821455638785)), ((nat_lit 268435456), (nat_lit 4740817731715812364562)), ((nat_lit
  268435456), (nat_lit 4723523909146691899683)), ((nat_lit 268435456), (nat_lit
  4722443045236122980643)), ((nat_lit 268435456), (nat_lit 4722375491237166846243)), ((nat_lit
  268435456), (nat_lit 4722366764349203161121)), ((nat_lit 268435456), (nat_lit
  4740813509595725045776)), ((nat_lit 268435456), (nat_lit 4723519687026604580897)), ((nat_lit
  268435456), (nat_lit 4722438823116035661857)), ((nat_lit 268435456), (nat_lit
  4722371269117079527457)), ((nat_lit 268435456), (nat_lit 9739880872027047862528)), ((nat_lit
  268435456), (nat_lit 9463179710921404588305)), ((nat_lit 268435456), (nat_lit
  9445885888352284123426)), ((nat_lit 268435456), (nat_lit 9444805024441715204386)), ((nat_lit
  268435456), (nat_lit 9444737470442759069986)), ((nat_lit 268435456), (nat_lit
  9444733248322671751200)), ((nat_lit 536870912), (nat_lit 295147905252923085058)), ((nat_lit
  536870912), (nat_lit 18446744147279810835)), ((nat_lit 536870912), (nat_lit
  36893489393801695490)), ((nat_lit 536870912), (nat_lit 1152921578159345956)), ((nat_lit
  536870912), (nat_lit 296300827930324504834)), ((nat_lit 536870912), (nat_lit
  19599666824681230611)), ((nat_lit 536870912), (nat_lit 2305844255560765732)), ((nat_lit
  536870912), (nat_lit 72057667590426916)), ((nat_lit 536870912), (nat_lit
  295219964019755585794)), ((nat_lit 536870912), (nat_lit 18518802914112311571)), ((nat_lit
  536870912), (nat_lit 1224980344991846692)), ((nat_lit 536870912), (nat_lit 144116434422927652)),
  ((nat_lit 536870912), (nat_lit 4503668634292516)), ((nat_lit 536870912), (nat_lit
  295152410020799451394)), ((nat_lit 536870912), (nat_lit 18451248915156177171)), ((nat_lit
  536870912), (nat_lit 1157426346035712292)), ((nat_lit 536870912), (nat_lit 76562435466793252)),
  ((nat_lit 536870912), (nat_lit 9008436510658852)), ((nat_lit 536870912), (nat_lit
  281548546973730)), ((nat_lit 536870912), (nat_lit 295148187900712132608)), ((nat_lit 536870912),
  (nat_lit 18447026795068858385)), ((nat_lit 536870912), (nat_lit 1153204225948393506)), ((nat_lit
  536870912), (nat_lit 72340315379474466)), ((nat_lit 536870912), (nat_lit 4786316423340066)),
  ((nat_lit 536870912), (nat_lit 4722366482874226516259)), ((nat_lit 536870912), (nat_lit
  5017514389226391675137)), ((nat_lit 536870912), (nat_lit 4740813228120748400914)), ((nat_lit
  536870912), (nat_lit 4723519405551627936035)), ((nat_lit 536870912), (nat_lit
  4722438541641059016995)), ((nat_lit 536870912), (nat_lit 4722370987642102882595)), ((nat_lit
  536870912), (nat_lit 4722366765522015563809)), ((nat_lit 536870912), (nat_lit
  9444732966847695106338)), ((nat_lit 805306368), (nat_lit 295147906425735487746)), ((nat_lit
  805306368), (nat_lit 18446745320092213523)), ((nat_lit 805306368), (nat_lit 4504841446695204)),
  ((nat_lit 805306368), (nat_lit 282721359376418)), ((nat_lit 805306368), (nat_lit
  4722366484047038918947))]
/-- The rows as pairs of natural numbers. -/
def V65 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 4)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2),
  (nat_lit 1), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)),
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
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C65 : Cols := ⟨[(nat_lit 1496577676626844586943767943818141985059573543729150), (nat_lit
  1461501637330901621398359949384455951554552265727), (nat_lit
  1427247692704663075733402636468380730000408576), (nat_lit
  1393796573611358621462649410926116211785728), (nat_lit
  1361128170878427760415260127378618187776), (nat_lit 1327931190460032541076738959972761598),
  (nat_lit 1532495540865888858357050220587484631913544129659797503), (nat_lit
  5188491428435029831745470955784196), (nat_lit 1268889750375080065623287398400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 295147906352165158878), (nat_lit 18446745246521884655), (nat_lit
  1152922677401419776), (nat_lit 72058766832500736), (nat_lit 4504767876366336), (nat_lit
  282647789047550), (nat_lit 4722366483973468590079), (nat_lit 0), (nat_lit 1172812402688)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3444866879196), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
