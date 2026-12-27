/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 66 to 66 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 66: 7 lines -/

/-- The exponents of the class 66. -/
noncomputable def A66 : List (List ℕ) := [(nat_lit 1048833), (nat_lit 1048834), (nat_lit 1048848),
  (nat_lit 1048849), (nat_lit 1048864),
  (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128),
  (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384),
  (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 16777473), (nat_lit 16777474),
  (nat_lit 16777488), (nat_lit 16777489), (nat_lit 16777504), (nat_lit 16781313), (nat_lit
  16781314), (nat_lit 16781328), (nat_lit 16781329), (nat_lit 16781344), (nat_lit 16785409),
  (nat_lit 16785424), (nat_lit 16842753), (nat_lit 16842754), (nat_lit 16842768), (nat_lit
  16842769), (nat_lit 16842784), (nat_lit 16843008), (nat_lit 16843009), (nat_lit 16843024),
  (nat_lit 16846848), (nat_lit 16846849), (nat_lit 16846864), (nat_lit 16850944), (nat_lit
  16908289), (nat_lit 16908304), (nat_lit 16908544), (nat_lit 16912384), (nat_lit 17826048),
  (nat_lit 17826049), (nat_lit 17826064), (nat_lit 17829888), (nat_lit 17829889), (nat_lit
  17829904), (nat_lit 17833984), (nat_lit 17891328), (nat_lit 17891329), (nat_lit 17891344),
  (nat_lit 17891584), (nat_lit 17895424), (nat_lit 17956864), (nat_lit 33554689), (nat_lit
  33554704), (nat_lit 33558529), (nat_lit 33558544), (nat_lit 33619969), (nat_lit 33619984),
  (nat_lit 33620224), (nat_lit 33624064), (nat_lit 34603264), (nat_lit 34607104), (nat_lit
  34668544)].map (digsK 7)
/-- The exponents of the class 66 with the total power of the variables off the face, packed. -/
def tE66 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1048833) (nat_lit 0)
  .leaf) (nat_lit 1048834) (nat_lit 0) (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf)) (nat_lit
  1048849) (nat_lit 0) (.node (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1052673)
  (nat_lit 0) .leaf)) (nat_lit 1052674) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) .leaf)))
  (nat_lit 1114113) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1114114) (nat_lit 0)
  .leaf) (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf)) (nat_lit 1114369)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1118208)
  (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node (.node .leaf (nat_lit 1118224) (nat_lit
  0) .leaf) (nat_lit 1122304) (nat_lit 0) .leaf)))) (nat_lit 1179649) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0)
  .leaf) (nat_lit 1183744) (nat_lit 0) (.node (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf)
  (nat_lit 16777474) (nat_lit 0) .leaf)) (nat_lit 16777488) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16777489) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) .leaf) (nat_lit 16781313)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16781314) (nat_lit 0) .leaf) (nat_lit 16781328)
  (nat_lit 0) .leaf))) (nat_lit 16781329) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16781344) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) .leaf) (nat_lit 16785424) (nat_lit
  0) (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842754) (nat_lit 0)
  .leaf)) (nat_lit 16842768) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842769) (nat_lit 0)
  .leaf) (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0) .leaf))))) (nat_lit
  16846848) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16846849)
  (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) .leaf))
  (nat_lit 16908544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf)
  (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) .leaf))) (nat_lit 17829889)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit
  17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) (.node (.node .leaf (nat_lit
  17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit
  0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node (.node .leaf (nat_lit 33554704) (nat_lit 0)
  .leaf) (nat_lit 33558529) (nat_lit 0) .leaf)))) (nat_lit 33558544) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0)
  .leaf) (nat_lit 33620224) (nat_lit 0) (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf)
  (nat_lit 34603264) (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 34668544) (nat_lit 0) .leaf) (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435714)
  (nat_lit 0) (.node (.node .leaf (nat_lit 268435728) (nat_lit 0) .leaf) (nat_lit 268435729)
  (nat_lit 0) .leaf))) (nat_lit 268435744) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  268439553) (nat_lit 0) .leaf) (nat_lit 268439554) (nat_lit 0) .leaf) (nat_lit 268439568)
  (nat_lit 0) (.node (.node .leaf (nat_lit 268439569) (nat_lit 0) .leaf) (nat_lit 268439584)
  (nat_lit 0) .leaf)) (nat_lit 268443649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  268443664) (nat_lit 0) .leaf) (nat_lit 268500993) (nat_lit 0) .leaf) (nat_lit 268500994)
  (nat_lit 0) (.node (.node .leaf (nat_lit 268501008) (nat_lit 0) .leaf) (nat_lit 268501009)
  (nat_lit 0) .leaf)))))) (nat_lit 268501024) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 268501248) (nat_lit 0) .leaf) (nat_lit 268501249) (nat_lit 0)
  (.node .leaf (nat_lit 268501264) (nat_lit 0) .leaf)) (nat_lit 268505088) (nat_lit 0) (.node
  (.node .leaf (nat_lit 268505089) (nat_lit 0) .leaf) (nat_lit 268505104) (nat_lit 0) .leaf))
  (nat_lit 268509184) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268566529) (nat_lit 0)
  .leaf) (nat_lit 268566544) (nat_lit 0) .leaf) (nat_lit 268566784) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268570624) (nat_lit 0) .leaf) (nat_lit 269484033) (nat_lit 0) .leaf))) (nat_lit
  269484034) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 269484048) (nat_lit 0) .leaf)
  (nat_lit 269484049) (nat_lit 0) .leaf) (nat_lit 269484064) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269484288) (nat_lit 0) .leaf) (nat_lit 269484289) (nat_lit 0) .leaf)) (nat_lit
  269484304) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269488128) (nat_lit 0) .leaf)
  (nat_lit 269488129) (nat_lit 0) .leaf) (nat_lit 269488144) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269492224) (nat_lit 0) .leaf) (nat_lit 269549568) (nat_lit 0) .leaf)))) (nat_lit
  269549569) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 269549584) (nat_lit 0)
  .leaf) (nat_lit 269549824) (nat_lit 0) .leaf) (nat_lit 269553664) (nat_lit 0) (.node (.node
  .leaf (nat_lit 269615104) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) .leaf)) (nat_lit
  285212674) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285212688) (nat_lit 0) .leaf)
  (nat_lit 285212689) (nat_lit 0) .leaf) (nat_lit 285212704) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285212928) (nat_lit 0) .leaf) (nat_lit 285212929) (nat_lit 0) .leaf))) (nat_lit
  285212944) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 285216768) (nat_lit 0) .leaf)
  (nat_lit 285216769) (nat_lit 0) .leaf) (nat_lit 285216784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285220864) (nat_lit 0) .leaf) (nat_lit 285278208) (nat_lit 0) .leaf)) (nat_lit
  285278209) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285278224) (nat_lit 0) .leaf)
  (nat_lit 285278464) (nat_lit 0) .leaf) (nat_lit 285282304) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285343744) (nat_lit 0) .leaf) (nat_lit 286261248) (nat_lit 0) .leaf))))) (nat_lit
  286261249) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 286261264)
  (nat_lit 0) .leaf) (nat_lit 286261504) (nat_lit 0) .leaf) (nat_lit 286265344) (nat_lit 0) (.node
  (.node .leaf (nat_lit 286326784) (nat_lit 0) .leaf) (nat_lit 301989889) (nat_lit 0) .leaf))
  (nat_lit 301989904) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 301990144) (nat_lit 0)
  .leaf) (nat_lit 301993984) (nat_lit 0) .leaf) (nat_lit 302055424) (nat_lit 0) (.node (.node
  .leaf (nat_lit 303038464) (nat_lit 0) .leaf) (nat_lit 536870913) (nat_lit 0) .leaf))) (nat_lit
  536870914) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 536870928) (nat_lit 0) .leaf)
  (nat_lit 536870929) (nat_lit 0) .leaf) (nat_lit 536870944) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536871168) (nat_lit 0) .leaf) (nat_lit 536871169) (nat_lit 0) .leaf)) (nat_lit
  536871184) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 536875008) (nat_lit 0) .leaf)
  (nat_lit 536875009) (nat_lit 0) .leaf) (nat_lit 536875024) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536879104) (nat_lit 0) .leaf) (nat_lit 536936448) (nat_lit 0) .leaf)))) (nat_lit
  536936449) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 536936464) (nat_lit 0)
  .leaf) (nat_lit 536936704) (nat_lit 0) .leaf) (nat_lit 536940544) (nat_lit 0) (.node (.node
  .leaf (nat_lit 537001984) (nat_lit 0) .leaf) (nat_lit 537919488) (nat_lit 0) .leaf)) (nat_lit
  537919489) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 537919504) (nat_lit 0) .leaf)
  (nat_lit 537919744) (nat_lit 0) .leaf) (nat_lit 537923584) (nat_lit 0) (.node (.node .leaf
  (nat_lit 537985024) (nat_lit 0) .leaf) (nat_lit 553648128) (nat_lit 0) .leaf))) (nat_lit
  553648129) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 553648144) (nat_lit 0) .leaf)
  (nat_lit 553648384) (nat_lit 0) .leaf) (nat_lit 553652224) (nat_lit 0) (.node (.node .leaf
  (nat_lit 553713664) (nat_lit 0) .leaf) (nat_lit 554696704) (nat_lit 0) .leaf)) (nat_lit
  570425344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 805306369) (nat_lit 0) .leaf)
  (nat_lit 805306384) (nat_lit 0) .leaf) (nat_lit 805371904) (nat_lit 0) (.node (.node .leaf
  (nat_lit 806354944) (nat_lit 0) .leaf) (nat_lit 822083584) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E66 : List (List ℕ) := (keysK tE66).map (digsK 8)
/-- The rows of the class 66, with the losses. -/
def U66 : List (List ℤ) := [[0, 0, -2, -1, 0, 0, 0, 2], [0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 0,
  1, 1, -1, 1], [0, 0, 1,
  1, 1, 0, 0, -1, 1], [1, 1, 0, 0, 1, 1, 0, -1, 1], [1, 1, 0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0,
  1, 0, -1, 1], [1, 1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1,
  -3, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0,
  0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0,
  0], [0, 0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 66. -/
def S66 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 0, 1, 0, 1],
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
  [1, 0, 0, 0, 2, 1, 0, 1]]), ([0, 0, -2, -1, 0, 0, 0, 2], [[0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0,
  0, 1, 2, 1], [0, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 2, 1], [0, 1, 1, 0, 0, 1, 0, 1], [0,
  2, 1, 0, 0, 0, 1, 1], [0, 2, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 2,
  1], [1, 0, 1, 0, 0, 1, 0, 1], [2, 0, 1, 0, 0, 0, 1, 1], [2, 0, 1, 0, 0, 1, 0, 1]]), ([1, 1, 1,
  1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 0, 1, 1,
  1], [0, 1, 0, 0, 0, 0, 2, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 1,
  0, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 2, 0, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 1, 0, 1], [1,
  0, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 0, 0, 1,
  1], [1, 0, 0, 1, 0, 1, 0, 1], [2, 0, 0, 0, 0, 0, 1, 1], [2, 0, 0, 0, 0, 1, 0, 1]]), ([1, 1, 1,
  1, 1, 1, 0, -2, 1], [[0, 0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 1, 0, 0, 0, 1, 1,
  1], [0, 1, 0, 0, 0, 1, 2, 1], [0, 1, 0, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 0, 2, 1], [0, 2, 0, 0,
  0, 0, 2, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 1, 0, 2, 1], [1,
  0, 0, 1, 0, 0, 2, 1], [2, 0, 0, 0, 0, 0, 2, 1]]), ([0, 0, 1, 1, 1, 0, 0, -1, 1], [[0, 2, 0, 0,
  1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1, 0, 0, 1, 1], [0, 2, 0, 1, 0, 1, 0, 1], [2,
  0, 0, 0, 1, 0, 1, 1], [2, 0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 1, 0, 0, 1, 1], [2, 0, 0, 1, 0, 1, 0,
  1]])]
theorem ok66 : FacetFamily.Ok 7 (A66.map fun a => (a, 1)) U66 ![38, 38, 26, 40, 52, 44, 63] 80 4
  S66 :=
  by decide +kernel
/-- The facet family of the class 66. -/
noncomputable def F66 : FacetFamily 7 := FacetFamily.ofCheck (A66.map fun a => (a, 1)) U66 _ _ 4
  S66 ok66
/-- The packed raises of the exponents. -/
def As66 : List ℕ := [(nat_lit 18518819264530546688), (nat_lit 36965563411540869120), (nat_lit
  1224996695427842048),
  (nat_lit 19671740842438164480), (nat_lit 2377918273335459840), (nat_lit 18451265270119989249),
  (nat_lit 36898009417130311681), (nat_lit 1157442701017284609), (nat_lit 19604186848027607041),
  (nat_lit 2310364278924902401), (nat_lit 18455768943047020544), (nat_lit 1161946373944315904),
  (nat_lit 18447043145185230850), (nat_lit 36893787292195553282), (nat_lit 1153220576082526210),
  (nat_lit 19599964723092848642), (nat_lit 2306142153990144002), (nat_lit 72356665512497152),
  (nat_lit 18519100812522819584), (nat_lit 1225278243420114944), (nat_lit 4802671101939713),
  (nat_lit 18451546818112262145), (nat_lit 1157724249009557505), (nat_lit 9306344028971008),
  (nat_lit 18447324693177503746), (nat_lit 1153502124074799106), (nat_lit 72638213504770048),
  (nat_lit 5084219094212609), (nat_lit 313666706847385518096), (nat_lit 332113450994395840528),
  (nat_lit 296372884278282813456), (nat_lit 314819628425293135888), (nat_lit
  297525805856190431248), (nat_lit 313599152852974960657), (nat_lit 332045896999985283089),
  (nat_lit 296305330283872256017), (nat_lit 314752074430882578449), (nat_lit
  297458251861779873809), (nat_lit 313603656525901991952), (nat_lit 296309833956799287312),
  (nat_lit 313594930728040202258), (nat_lit 332041674875050524690), (nat_lit
  296301108158937497618), (nat_lit 314747852305947820050), (nat_lit 297454029736845115410),
  (nat_lit 295220244248367468560), (nat_lit 313666988395377790992), (nat_lit
  296373165826275086352), (nat_lit 295152690253956911121), (nat_lit 313599434400967233553),
  (nat_lit 296305611831864528913), (nat_lit 295157193926883942416), (nat_lit
  313595212276032475154), (nat_lit 296301389706929770514), (nat_lit 295220525796359741456),
  (nat_lit 295152971801949184017), (nat_lit 295219980365862011136), (nat_lit
  313666724512872333568), (nat_lit 296372901943769628928), (nat_lit 295152426371451453697),
  (nat_lit 313599170518461776129), (nat_lit 296305347949359071489), (nat_lit
  295156930044378484992), (nat_lit 295148204246516695298), (nat_lit 313594948393527017730),
  (nat_lit 296301125824424313090), (nat_lit 295220261913854284032), (nat_lit
  295152707919443726593), (nat_lit 295148485794508968194), (nat_lit 608814612095727304976),
  (nat_lit 591520789526624600336), (nat_lit 608747058101316747537), (nat_lit
  591453235532214042897), (nat_lit 608742835976381989138), (nat_lit 591449013407279284498),
  (nat_lit 590368149496709255440), (nat_lit 590300595502298698001), (nat_lit
  590367885614203798016), (nat_lit 590300331619793240577), (nat_lit 590296109494858482178)]
/-- The packed raises of all exponents. -/
def Es66 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18518819264530546688)), ((nat_lit 0), (nat_lit
  36965563411540869120)),
  ((nat_lit 0), (nat_lit 1224996695427842048)), ((nat_lit 0), (nat_lit 19671740842438164480)),
  ((nat_lit 0), (nat_lit 2377918273335459840)), ((nat_lit 0), (nat_lit 18451265270119989249)),
  ((nat_lit 0), (nat_lit 36898009417130311681)), ((nat_lit 0), (nat_lit 1157442701017284609)),
  ((nat_lit 0), (nat_lit 19604186848027607041)), ((nat_lit 0), (nat_lit 2310364278924902401)),
  ((nat_lit 0), (nat_lit 18455768943047020544)), ((nat_lit 0), (nat_lit 1161946373944315904)),
  ((nat_lit 0), (nat_lit 18447043145185230850)), ((nat_lit 0), (nat_lit 36893787292195553282)),
  ((nat_lit 0), (nat_lit 1153220576082526210)), ((nat_lit 0), (nat_lit 19599964723092848642)),
  ((nat_lit 0), (nat_lit 2306142153990144002)), ((nat_lit 0), (nat_lit 72356665512497152)),
  ((nat_lit 0), (nat_lit 18519100812522819584)), ((nat_lit 0), (nat_lit 1225278243420114944)),
  ((nat_lit 0), (nat_lit 4802671101939713)), ((nat_lit 0), (nat_lit 18451546818112262145)),
  ((nat_lit 0), (nat_lit 1157724249009557505)), ((nat_lit 0), (nat_lit 9306344028971008)),
  ((nat_lit 0), (nat_lit 18447324693177503746)), ((nat_lit 0), (nat_lit 1153502124074799106)),
  ((nat_lit 0), (nat_lit 72638213504770048)), ((nat_lit 0), (nat_lit 5084219094212609)), ((nat_lit
  0), (nat_lit 313666706847385518096)), ((nat_lit 0), (nat_lit 332113450994395840528)), ((nat_lit
  0), (nat_lit 296372884278282813456)), ((nat_lit 0), (nat_lit 314819628425293135888)), ((nat_lit
  0), (nat_lit 297525805856190431248)), ((nat_lit 0), (nat_lit 313599152852974960657)), ((nat_lit
  0), (nat_lit 332045896999985283089)), ((nat_lit 0), (nat_lit 296305330283872256017)), ((nat_lit
  0), (nat_lit 314752074430882578449)), ((nat_lit 0), (nat_lit 297458251861779873809)), ((nat_lit
  0), (nat_lit 313603656525901991952)), ((nat_lit 0), (nat_lit 296309833956799287312)), ((nat_lit
  0), (nat_lit 313594930728040202258)), ((nat_lit 0), (nat_lit 332041674875050524690)), ((nat_lit
  0), (nat_lit 296301108158937497618)), ((nat_lit 0), (nat_lit 314747852305947820050)), ((nat_lit
  0), (nat_lit 297454029736845115410)), ((nat_lit 0), (nat_lit 295220244248367468560)), ((nat_lit
  0), (nat_lit 313666988395377790992)), ((nat_lit 0), (nat_lit 296373165826275086352)), ((nat_lit
  0), (nat_lit 295152690253956911121)), ((nat_lit 0), (nat_lit 313599434400967233553)), ((nat_lit
  0), (nat_lit 296305611831864528913)), ((nat_lit 0), (nat_lit 295157193926883942416)), ((nat_lit
  0), (nat_lit 313595212276032475154)), ((nat_lit 0), (nat_lit 296301389706929770514)), ((nat_lit
  0), (nat_lit 295220525796359741456)), ((nat_lit 0), (nat_lit 295152971801949184017)), ((nat_lit
  0), (nat_lit 295219980365862011136)), ((nat_lit 0), (nat_lit 313666724512872333568)), ((nat_lit
  0), (nat_lit 296372901943769628928)), ((nat_lit 0), (nat_lit 295152426371451453697)), ((nat_lit
  0), (nat_lit 313599170518461776129)), ((nat_lit 0), (nat_lit 296305347949359071489)), ((nat_lit
  0), (nat_lit 295156930044378484992)), ((nat_lit 0), (nat_lit 295148204246516695298)), ((nat_lit
  0), (nat_lit 313594948393527017730)), ((nat_lit 0), (nat_lit 296301125824424313090)), ((nat_lit
  0), (nat_lit 295220261913854284032)), ((nat_lit 0), (nat_lit 295152707919443726593)), ((nat_lit
  0), (nat_lit 295148485794508968194)), ((nat_lit 0), (nat_lit 608814612095727304976)), ((nat_lit
  0), (nat_lit 591520789526624600336)), ((nat_lit 0), (nat_lit 608747058101316747537)), ((nat_lit
  0), (nat_lit 591453235532214042897)), ((nat_lit 0), (nat_lit 608742835976381989138)), ((nat_lit
  0), (nat_lit 591449013407279284498)), ((nat_lit 0), (nat_lit 590368149496709255440)), ((nat_lit
  0), (nat_lit 590300595502298698001)), ((nat_lit 0), (nat_lit 590367885614203798016)), ((nat_lit
  0), (nat_lit 590300331619793240577)), ((nat_lit 0), (nat_lit 590296109494858482178)), ((nat_lit
  268435456), (nat_lit 18518801672344506384)), ((nat_lit 268435456), (nat_lit
  36965545819354828816)), ((nat_lit 268435456), (nat_lit 1224979103241801744)), ((nat_lit
  268435456), (nat_lit 19671723250252124176)), ((nat_lit 268435456), (nat_lit
  2377900681149419536)), ((nat_lit 268435456), (nat_lit 18451247677933948945)), ((nat_lit
  268435456), (nat_lit 36897991824944271377)), ((nat_lit 268435456), (nat_lit
  1157425108831244305)), ((nat_lit 268435456), (nat_lit 19604169255841566737)), ((nat_lit
  268435456), (nat_lit 2310346686738862097)), ((nat_lit 268435456), (nat_lit
  18455751350860980240)), ((nat_lit 268435456), (nat_lit 1161928781758275600)), ((nat_lit
  268435456), (nat_lit 18447025552999190546)), ((nat_lit 268435456), (nat_lit
  36893769700009512978)), ((nat_lit 268435456), (nat_lit 1153202983896485906)), ((nat_lit
  268435456), (nat_lit 19599947130906808338)), ((nat_lit 268435456), (nat_lit
  2306124561804103698)), ((nat_lit 268435456), (nat_lit 72339073326456848)), ((nat_lit 268435456),
  (nat_lit 18519083220336779280)), ((nat_lit 268435456), (nat_lit 1225260651234074640)), ((nat_lit
  268435456), (nat_lit 4785078915899409)), ((nat_lit 268435456), (nat_lit 18451529225926221841)),
  ((nat_lit 268435456), (nat_lit 1157706656823517201)), ((nat_lit 268435456), (nat_lit
  9288751842930704)), ((nat_lit 268435456), (nat_lit 18447307100991463442)), ((nat_lit 268435456),
  (nat_lit 1153484531888758802)), ((nat_lit 268435456), (nat_lit 72620621318729744)), ((nat_lit
  268435456), (nat_lit 5066626908172305)), ((nat_lit 268435456), (nat_lit 18446761670493733122)),
  ((nat_lit 268435456), (nat_lit 36893505817504055554)), ((nat_lit 268435456), (nat_lit
  1152939101391028482)), ((nat_lit 268435456), (nat_lit 19599683248401350914)), ((nat_lit
  268435456), (nat_lit 2305860679298646274)), ((nat_lit 268435456), (nat_lit 72075190820999424)),
  ((nat_lit 268435456), (nat_lit 18518819337831321856)), ((nat_lit 268435456), (nat_lit
  1224996768728617216)), ((nat_lit 268435456), (nat_lit 4521196410441985)), ((nat_lit 268435456),
  (nat_lit 18451265343420764417)), ((nat_lit 268435456), (nat_lit 1157442774318059777)), ((nat_lit
  268435456), (nat_lit 9024869337473280)), ((nat_lit 268435456), (nat_lit 299071475683586)),
  ((nat_lit 268435456), (nat_lit 18447043218486006018)), ((nat_lit 268435456), (nat_lit
  1153220649383301378)), ((nat_lit 268435456), (nat_lit 72356738813272320)), ((nat_lit 268435456),
  (nat_lit 4802744402714881)), ((nat_lit 268435456), (nat_lit 580619467956482)), ((nat_lit
  268435456), (nat_lit 313594649253348704530)), ((nat_lit 268435456), (nat_lit
  332041393400359026962)), ((nat_lit 268435456), (nat_lit 296300826684245999890)), ((nat_lit
  268435456), (nat_lit 314747570831256322322)), ((nat_lit 268435456), (nat_lit
  297453748262153617682)), ((nat_lit 268435456), (nat_lit 295219962773675970832)), ((nat_lit
  268435456), (nat_lit 313666706920686293264)), ((nat_lit 268435456), (nat_lit
  296372884351583588624)), ((nat_lit 268435456), (nat_lit 295152408779265413393)), ((nat_lit
  268435456), (nat_lit 313599152926275735825)), ((nat_lit 268435456), (nat_lit
  296305330357173031185)), ((nat_lit 268435456), (nat_lit 295156912452192444688)), ((nat_lit
  268435456), (nat_lit 295148186654330654994)), ((nat_lit 268435456), (nat_lit
  313594930801340977426)), ((nat_lit 268435456), (nat_lit 296301108232238272786)), ((nat_lit
  268435456), (nat_lit 295220244321668243728)), ((nat_lit 268435456), (nat_lit
  295152690327257686289)), ((nat_lit 268435456), (nat_lit 295148468202322927890)), ((nat_lit
  268435456), (nat_lit 295147922771825197570)), ((nat_lit 268435456), (nat_lit
  313594666918835520002)), ((nat_lit 268435456), (nat_lit 296300844349732815362)), ((nat_lit
  268435456), (nat_lit 295219980439162786304)), ((nat_lit 268435456), (nat_lit
  295152426444752228865)), ((nat_lit 268435456), (nat_lit 295148204319817470466)), ((nat_lit
  268435456), (nat_lit 608742554501690491410)), ((nat_lit 268435456), (nat_lit
  591448731932587786770)), ((nat_lit 268435456), (nat_lit 590367868022017757712)), ((nat_lit
  268435456), (nat_lit 590300314027607200273)), ((nat_lit 268435456), (nat_lit
  590296091902672441874)), ((nat_lit 268435456), (nat_lit 590295828020166984450)), ((nat_lit
  536870912), (nat_lit 18446744078307692818)), ((nat_lit 536870912), (nat_lit
  36893488225318015250)), ((nat_lit 536870912), (nat_lit 1152921509204988178)), ((nat_lit
  536870912), (nat_lit 19599665656215310610)), ((nat_lit 536870912), (nat_lit
  2305843087112605970)), ((nat_lit 536870912), (nat_lit 72057598634959120)), ((nat_lit 536870912),
  (nat_lit 18518801745645281552)), ((nat_lit 536870912), (nat_lit 1224979176542576912)), ((nat_lit
  536870912), (nat_lit 4503604224401681)), ((nat_lit 536870912), (nat_lit 18451247751234724113)),
  ((nat_lit 536870912), (nat_lit 1157425182132019473)), ((nat_lit 536870912), (nat_lit
  9007277151432976)), ((nat_lit 536870912), (nat_lit 281479289643282)), ((nat_lit 536870912),
  (nat_lit 18447025626299965714)), ((nat_lit 536870912), (nat_lit 1153203057197261074)), ((nat_lit
  536870912), (nat_lit 72339146627232016)), ((nat_lit 536870912), (nat_lit 4785152216674577)),
  ((nat_lit 536870912), (nat_lit 563027281916178)), ((nat_lit 536870912), (nat_lit
  17596784185858)), ((nat_lit 536870912), (nat_lit 18446761743794508290)), ((nat_lit 536870912),
  (nat_lit 1152939174691803650)), ((nat_lit 536870912), (nat_lit 72075264121774592)), ((nat_lit
  536870912), (nat_lit 4521269711217153)), ((nat_lit 536870912), (nat_lit 299144776458754)),
  ((nat_lit 536870912), (nat_lit 295147905179639157266)), ((nat_lit 536870912), (nat_lit
  313594649326649479698)), ((nat_lit 536870912), (nat_lit 296300826757546775058)), ((nat_lit
  536870912), (nat_lit 295219962846976746000)), ((nat_lit 536870912), (nat_lit
  295152408852566188561)), ((nat_lit 536870912), (nat_lit 295148186727631430162)), ((nat_lit
  536870912), (nat_lit 295147922845125972738)), ((nat_lit 536870912), (nat_lit
  590295810427980944146)), ((nat_lit 805306368), (nat_lit 18446744151608467986)), ((nat_lit
  805306368), (nat_lit 1152921582505763346)), ((nat_lit 805306368), (nat_lit 281552590418450)),
  ((nat_lit 805306368), (nat_lit 17670084961026)), ((nat_lit 805306368), (nat_lit
  295147905252939932434))]
/-- The packed raises of the exponents of numerators. -/
def Et66 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 18518801672344506384)), ((nat_lit
  268435456), (nat_lit
  36965545819354828816)), ((nat_lit 268435456), (nat_lit 1224979103241801744)), ((nat_lit
  268435456), (nat_lit 19671723250252124176)), ((nat_lit 268435456), (nat_lit
  2377900681149419536)), ((nat_lit 268435456), (nat_lit 18451247677933948945)), ((nat_lit
  268435456), (nat_lit 36897991824944271377)), ((nat_lit 268435456), (nat_lit
  1157425108831244305)), ((nat_lit 268435456), (nat_lit 19604169255841566737)), ((nat_lit
  268435456), (nat_lit 2310346686738862097)), ((nat_lit 268435456), (nat_lit
  18455751350860980240)), ((nat_lit 268435456), (nat_lit 1161928781758275600)), ((nat_lit
  268435456), (nat_lit 18447025552999190546)), ((nat_lit 268435456), (nat_lit
  36893769700009512978)), ((nat_lit 268435456), (nat_lit 1153202983896485906)), ((nat_lit
  268435456), (nat_lit 19599947130906808338)), ((nat_lit 268435456), (nat_lit
  2306124561804103698)), ((nat_lit 268435456), (nat_lit 72339073326456848)), ((nat_lit 268435456),
  (nat_lit 18519083220336779280)), ((nat_lit 268435456), (nat_lit 1225260651234074640)), ((nat_lit
  268435456), (nat_lit 4785078915899409)), ((nat_lit 268435456), (nat_lit 18451529225926221841)),
  ((nat_lit 268435456), (nat_lit 1157706656823517201)), ((nat_lit 268435456), (nat_lit
  9288751842930704)), ((nat_lit 268435456), (nat_lit 18447307100991463442)), ((nat_lit 268435456),
  (nat_lit 1153484531888758802)), ((nat_lit 268435456), (nat_lit 72620621318729744)), ((nat_lit
  268435456), (nat_lit 5066626908172305)), ((nat_lit 268435456), (nat_lit 18446761670493733122)),
  ((nat_lit 268435456), (nat_lit 36893505817504055554)), ((nat_lit 268435456), (nat_lit
  1152939101391028482)), ((nat_lit 268435456), (nat_lit 19599683248401350914)), ((nat_lit
  268435456), (nat_lit 2305860679298646274)), ((nat_lit 268435456), (nat_lit 72075190820999424)),
  ((nat_lit 268435456), (nat_lit 18518819337831321856)), ((nat_lit 268435456), (nat_lit
  1224996768728617216)), ((nat_lit 268435456), (nat_lit 4521196410441985)), ((nat_lit 268435456),
  (nat_lit 18451265343420764417)), ((nat_lit 268435456), (nat_lit 1157442774318059777)), ((nat_lit
  268435456), (nat_lit 9024869337473280)), ((nat_lit 268435456), (nat_lit 299071475683586)),
  ((nat_lit 268435456), (nat_lit 18447043218486006018)), ((nat_lit 268435456), (nat_lit
  1153220649383301378)), ((nat_lit 268435456), (nat_lit 72356738813272320)), ((nat_lit 268435456),
  (nat_lit 4802744402714881)), ((nat_lit 268435456), (nat_lit 580619467956482)), ((nat_lit
  268435456), (nat_lit 313594649253348704530)), ((nat_lit 268435456), (nat_lit
  332041393400359026962)), ((nat_lit 268435456), (nat_lit 296300826684245999890)), ((nat_lit
  268435456), (nat_lit 314747570831256322322)), ((nat_lit 268435456), (nat_lit
  297453748262153617682)), ((nat_lit 268435456), (nat_lit 295219962773675970832)), ((nat_lit
  268435456), (nat_lit 313666706920686293264)), ((nat_lit 268435456), (nat_lit
  296372884351583588624)), ((nat_lit 268435456), (nat_lit 295152408779265413393)), ((nat_lit
  268435456), (nat_lit 313599152926275735825)), ((nat_lit 268435456), (nat_lit
  296305330357173031185)), ((nat_lit 268435456), (nat_lit 295156912452192444688)), ((nat_lit
  268435456), (nat_lit 295148186654330654994)), ((nat_lit 268435456), (nat_lit
  313594930801340977426)), ((nat_lit 268435456), (nat_lit 296301108232238272786)), ((nat_lit
  268435456), (nat_lit 295220244321668243728)), ((nat_lit 268435456), (nat_lit
  295152690327257686289)), ((nat_lit 268435456), (nat_lit 295148468202322927890)), ((nat_lit
  268435456), (nat_lit 295147922771825197570)), ((nat_lit 268435456), (nat_lit
  313594666918835520002)), ((nat_lit 268435456), (nat_lit 296300844349732815362)), ((nat_lit
  268435456), (nat_lit 295219980439162786304)), ((nat_lit 268435456), (nat_lit
  295152426444752228865)), ((nat_lit 268435456), (nat_lit 295148204319817470466)), ((nat_lit
  268435456), (nat_lit 608742554501690491410)), ((nat_lit 268435456), (nat_lit
  591448731932587786770)), ((nat_lit 268435456), (nat_lit 590367868022017757712)), ((nat_lit
  268435456), (nat_lit 590300314027607200273)), ((nat_lit 268435456), (nat_lit
  590296091902672441874)), ((nat_lit 268435456), (nat_lit 590295828020166984450)), ((nat_lit
  536870912), (nat_lit 18446744078307692818)), ((nat_lit 536870912), (nat_lit
  36893488225318015250)), ((nat_lit 536870912), (nat_lit 1152921509204988178)), ((nat_lit
  536870912), (nat_lit 19599665656215310610)), ((nat_lit 536870912), (nat_lit
  2305843087112605970)), ((nat_lit 536870912), (nat_lit 72057598634959120)), ((nat_lit 536870912),
  (nat_lit 18518801745645281552)), ((nat_lit 536870912), (nat_lit 1224979176542576912)), ((nat_lit
  536870912), (nat_lit 4503604224401681)), ((nat_lit 536870912), (nat_lit 18451247751234724113)),
  ((nat_lit 536870912), (nat_lit 1157425182132019473)), ((nat_lit 536870912), (nat_lit
  9007277151432976)), ((nat_lit 536870912), (nat_lit 281479289643282)), ((nat_lit 536870912),
  (nat_lit 18447025626299965714)), ((nat_lit 536870912), (nat_lit 1153203057197261074)), ((nat_lit
  536870912), (nat_lit 72339146627232016)), ((nat_lit 536870912), (nat_lit 4785152216674577)),
  ((nat_lit 536870912), (nat_lit 563027281916178)), ((nat_lit 536870912), (nat_lit
  17596784185858)), ((nat_lit 536870912), (nat_lit 18446761743794508290)), ((nat_lit 536870912),
  (nat_lit 1152939174691803650)), ((nat_lit 536870912), (nat_lit 72075264121774592)), ((nat_lit
  536870912), (nat_lit 4521269711217153)), ((nat_lit 536870912), (nat_lit 299144776458754)),
  ((nat_lit 536870912), (nat_lit 295147905179639157266)), ((nat_lit 536870912), (nat_lit
  313594649326649479698)), ((nat_lit 536870912), (nat_lit 296300826757546775058)), ((nat_lit
  536870912), (nat_lit 295219962846976746000)), ((nat_lit 536870912), (nat_lit
  295152408852566188561)), ((nat_lit 536870912), (nat_lit 295148186727631430162)), ((nat_lit
  536870912), (nat_lit 295147922845125972738)), ((nat_lit 536870912), (nat_lit
  590295810427980944146)), ((nat_lit 805306368), (nat_lit 18446744151608467986)), ((nat_lit
  805306368), (nat_lit 1152921582505763346)), ((nat_lit 805306368), (nat_lit 281552590418450)),
  ((nat_lit 805306368), (nat_lit 17670084961026)), ((nat_lit 805306368), (nat_lit
  295147905252939932434))]
/-- The rows as pairs of natural numbers. -/
def V66 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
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
def C66 : Cols := ⟨[(nat_lit 1461501637330902916937273382634904282284739788800), (nat_lit
  1427247692705958614646835888070757765189992448), (nat_lit
  1393796574906897534895901012176153056641022), (nat_lit
  1361129466417342403772118565357535363071), (nat_lit 1329226729373464609780527468143181824),
  (nat_lit 1296807803183625528395252890598400), (nat_lit
  1496577676626844588239306856042465460853070439120896), (nat_lit
  5066886160581083820063936480258), (nat_lit 1239150146850664126585241600)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 18446744147010322432), (nat_lit 1152921577907617792), (nat_lit
  72057667337588734), (nat_lit 4503672927031295), (nat_lit 281547992272896), (nat_lit
  17665486815472), (nat_lit 295147905248341786880), (nat_lit 0), (nat_lit 73300775168)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  215304179950), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
