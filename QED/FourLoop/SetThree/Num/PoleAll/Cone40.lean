/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 73 to 73 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 73: 7 lines -/

/-- The exponents of the class 73. -/
noncomputable def A73 : List (List ℕ) := [(nat_lit 1048833), (nat_lit 1048834), (nat_lit 1048848),
  (nat_lit 1048849), (nat_lit 1048864),
  (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128),
  (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384),
  (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424),
  (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784), (nat_lit 16777473), (nat_lit 16777474), (nat_lit 16777488), (nat_lit
  16777489), (nat_lit 16777504), (nat_lit 16781313), (nat_lit 16781314), (nat_lit 16781328),
  (nat_lit 16781329), (nat_lit 16781344), (nat_lit 16785409), (nat_lit 16785424), (nat_lit
  16842753), (nat_lit 16842754), (nat_lit 16842768), (nat_lit 16842769), (nat_lit 16842784),
  (nat_lit 16843008), (nat_lit 16843009), (nat_lit 16843024), (nat_lit 16846848), (nat_lit
  16846849), (nat_lit 16846864), (nat_lit 16850944), (nat_lit 16908289), (nat_lit 16908304),
  (nat_lit 16908544), (nat_lit 16912384), (nat_lit 17826048), (nat_lit 17826049), (nat_lit
  17826064), (nat_lit 17829888), (nat_lit 17829889), (nat_lit 17829904), (nat_lit 17833984),
  (nat_lit 17891328), (nat_lit 17891329), (nat_lit 17891344), (nat_lit 17891584), (nat_lit
  17895424), (nat_lit 17956864), (nat_lit 18874624), (nat_lit 18878464), (nat_lit 18939904),
  (nat_lit 33554689), (nat_lit 33554704), (nat_lit 33558529), (nat_lit 33558544), (nat_lit
  33619969), (nat_lit 33619984), (nat_lit 33620224), (nat_lit 33624064), (nat_lit 34603264),
  (nat_lit 34607104), (nat_lit 34668544)].map (digsK 7)
/-- The exponents of the class 73 with the total power of the variables off the face, packed. -/
def tE73 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1048833) (nat_lit 0)
  .leaf) (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) .leaf)) (nat_lit 1052673)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf) (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) (.node (.node .leaf (nat_lit 1052704) (nat_lit
  0) .leaf) (nat_lit 1056769) (nat_lit 0) .leaf))) (nat_lit 1056784) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114) (nat_lit 0) .leaf)
  (nat_lit 1114128) (nat_lit 0) (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit
  1114144) (nat_lit 0) .leaf)) (nat_lit 1114368) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf))))
  (nat_lit 1122304) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1179649)
  (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) .leaf)) (nat_lit
  2097424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit
  2101264) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) .leaf))) (nat_lit 2166784) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit 16777474) (nat_lit 0)
  .leaf) (nat_lit 16777488) (nat_lit 0) (.node (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf)
  (nat_lit 16777504) (nat_lit 0) .leaf)) (nat_lit 16781313) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16781314) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit 16781329)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit 16785409)
  (nat_lit 0) .leaf))))) (nat_lit 16785424) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842754) (nat_lit 0) .leaf) (nat_lit
  16842768) (nat_lit 0) (.node (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit
  16842784) (nat_lit 0) .leaf)) (nat_lit 16843008) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16843009) (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16846848) (nat_lit
  0) (.node (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0)
  .leaf))) (nat_lit 16850944) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16908289)
  (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit 0) .leaf))
  (nat_lit 17826049) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf)
  (nat_lit 17829888) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) .leaf)))) (nat_lit
  17891328) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 17891329) (nat_lit 0)
  .leaf) (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit 0) .leaf)) (nat_lit 18874624)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904)
  (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node (.node .leaf (nat_lit 33554704)
  (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) .leaf))) (nat_lit 33558544) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0)
  .leaf) (nat_lit 33620224) (nat_lit 0) (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf)
  (nat_lit 34603264) (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 34668544) (nat_lit 0) .leaf) (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435714)
  (nat_lit 0) (.node (.node .leaf (nat_lit 268435728) (nat_lit 0) .leaf) (nat_lit 268435729)
  (nat_lit 0) .leaf)))))) (nat_lit 268435744) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 268439553) (nat_lit 0) .leaf) (nat_lit 268439554) (nat_lit 0)
  .leaf) (nat_lit 268439568) (nat_lit 0) (.node (.node .leaf (nat_lit 268439569) (nat_lit 0)
  .leaf) (nat_lit 268439584) (nat_lit 0) .leaf)) (nat_lit 268443649) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 268443664) (nat_lit 0) .leaf) (nat_lit 268500993) (nat_lit 0) .leaf)
  (nat_lit 268500994) (nat_lit 0) (.node (.node .leaf (nat_lit 268501008) (nat_lit 0) .leaf)
  (nat_lit 268501009) (nat_lit 0) .leaf))) (nat_lit 268501024) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 268501248) (nat_lit 0) .leaf) (nat_lit 268501249) (nat_lit 0) .leaf)
  (nat_lit 268501264) (nat_lit 0) (.node (.node .leaf (nat_lit 268505088) (nat_lit 0) .leaf)
  (nat_lit 268505089) (nat_lit 0) .leaf)) (nat_lit 268505104) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 268509184) (nat_lit 0) .leaf) (nat_lit 268566529) (nat_lit 0) .leaf) (nat_lit
  268566544) (nat_lit 0) (.node (.node .leaf (nat_lit 268566784) (nat_lit 0) .leaf) (nat_lit
  268570624) (nat_lit 0) .leaf)))) (nat_lit 269484033) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 269484034) (nat_lit 0) .leaf) (nat_lit 269484048) (nat_lit 0) .leaf)
  (nat_lit 269484049) (nat_lit 0) (.node (.node .leaf (nat_lit 269484064) (nat_lit 0) .leaf)
  (nat_lit 269484288) (nat_lit 0) .leaf)) (nat_lit 269484289) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 269484304) (nat_lit 0) .leaf) (nat_lit 269488128) (nat_lit 0) .leaf) (nat_lit
  269488129) (nat_lit 0) (.node (.node .leaf (nat_lit 269488144) (nat_lit 0) .leaf) (nat_lit
  269492224) (nat_lit 0) .leaf))) (nat_lit 269549568) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 269549569) (nat_lit 0) .leaf) (nat_lit 269549584) (nat_lit 0) .leaf) (nat_lit
  269549824) (nat_lit 0) (.node (.node .leaf (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit
  269615104) (nat_lit 0) .leaf)) (nat_lit 270532609) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 270532624) (nat_lit 0) .leaf) (nat_lit 270532864) (nat_lit 0) .leaf) (nat_lit
  270536704) (nat_lit 0) (.node (.node .leaf (nat_lit 270598144) (nat_lit 0) .leaf) (nat_lit
  285212673) (nat_lit 0) .leaf))))) (nat_lit 285212674) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 285212688) (nat_lit 0) .leaf) (nat_lit 285212689) (nat_lit 0)
  .leaf) (nat_lit 285212704) (nat_lit 0) (.node (.node .leaf (nat_lit 285212928) (nat_lit 0)
  .leaf) (nat_lit 285212929) (nat_lit 0) .leaf)) (nat_lit 285212944) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 285216768) (nat_lit 0) .leaf) (nat_lit 285216769) (nat_lit 0) .leaf)
  (nat_lit 285216784) (nat_lit 0) (.node (.node .leaf (nat_lit 285220864) (nat_lit 0) .leaf)
  (nat_lit 285278208) (nat_lit 0) .leaf))) (nat_lit 285278209) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 285278224) (nat_lit 0) .leaf) (nat_lit 285278464) (nat_lit 0) .leaf)
  (nat_lit 285282304) (nat_lit 0) (.node (.node .leaf (nat_lit 285343744) (nat_lit 0) .leaf)
  (nat_lit 286261248) (nat_lit 0) .leaf)) (nat_lit 286261249) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 286261264) (nat_lit 0) .leaf) (nat_lit 286265344) (nat_lit 0) .leaf) (nat_lit
  286326784) (nat_lit 0) (.node (.node .leaf (nat_lit 287309824) (nat_lit 0) .leaf) (nat_lit
  301989889) (nat_lit 0) .leaf)))) (nat_lit 301989904) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 301990144) (nat_lit 0) .leaf) (nat_lit 301993984) (nat_lit 0) .leaf)
  (nat_lit 302055424) (nat_lit 0) (.node (.node .leaf (nat_lit 303038464) (nat_lit 0) .leaf)
  (nat_lit 536870913) (nat_lit 0) .leaf)) (nat_lit 536870914) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536870928) (nat_lit 0) .leaf) (nat_lit 536870929) (nat_lit 0) .leaf) (nat_lit
  536870944) (nat_lit 0) (.node (.node .leaf (nat_lit 536936448) (nat_lit 0) .leaf) (nat_lit
  536936449) (nat_lit 0) .leaf))) (nat_lit 536936464) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 537001984) (nat_lit 0) .leaf) (nat_lit 537919488) (nat_lit 0) .leaf) (nat_lit
  537919489) (nat_lit 0) (.node (.node .leaf (nat_lit 537919504) (nat_lit 0) .leaf) (nat_lit
  537985024) (nat_lit 0) .leaf)) (nat_lit 538968064) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 553648128) (nat_lit 0) .leaf) (nat_lit 553648129) (nat_lit 0) .leaf) (nat_lit
  553648144) (nat_lit 0) (.node (.node .leaf (nat_lit 553713664) (nat_lit 0) .leaf) (nat_lit
  570425344) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E73 : List (List ℕ) := (keysK tE73).map (digsK 8)
/-- The rows of the class 73, with the losses. -/
def U73 : List (List ℤ) := [[0, 0, -2, -1, 0, 0, 0, 2], [0, 0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1,
  1, 0, 0, -1, 1], [1, 1,
  0, 0, 1, 0, 1, -1, 1], [1, 1, 0, 0, 1, 1, 0, -1, 1], [1, 1, 0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1,
  0, 0, 1, -1, 1], [1, 1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0,
  1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1,
  -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0,
  1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 73. -/
def S73 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 0, 3,
  1], [0, 0, 0, 0, 0, 3, 0, 1], [0, 0, 0,
  0, 3, 0, 0, 1], [0, 0, 0, 3, 0, 0, 0, 1], [0, 0, 3, 0, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 0, 1],
  [3, 0, 0, 0, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 0, 2, 1], [0, 0, 0,
  0, 1, 2, 0, 1], [0, 0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 0, 2, 2, 0, 1], [0, 0, 0, 2, 1, 0, 0, 1],
  [0, 0, 0, 2, 2, 0, 0, 1], [0, 0, 2, 0, 1, 0, 0, 1], [0, 0, 2, 0, 2, 0, 0, 1], [0, 2, 0, 0, 1, 0,
  0, 1], [0, 2, 0, 0, 2, 0, 0, 1], [2, 0, 0, 0, 1, 0, 0, 1], [2, 0, 0, 0, 2, 0, 0, 1]]), ([1, 1,
  1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 0, 1, 1,
  1, 1], [0, 0, 0, 1, 1, 1, 0, 1], [0, 0, 0, 2, 0, 1, 0, 1], [0, 0, 0, 2, 0, 2, 0, 1], [0, 0, 1,
  0, 1, 1, 0, 1], [0, 0, 2, 0, 0, 1, 0, 1], [0, 0, 2, 0, 0, 2, 0, 1], [0, 1, 0, 0, 1, 1, 0, 1],
  [0, 2, 0, 0, 0, 1, 0, 1], [0, 2, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 0, 0, 1,
  0, 1], [2, 0, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 2, 1, 1], [0,
  0, 0, 0, 2, 1, 1, 1], [0, 0, 0, 1, 1, 2, 0, 1], [0, 0, 0, 1, 2, 1, 0, 1], [0, 0, 1, 0, 1, 2, 0,
  1], [0, 0, 1, 0, 2, 1, 0, 1], [0, 1, 0, 0, 1, 2, 0, 1], [0, 1, 0, 0, 2, 1, 0, 1], [1, 0, 0, 0,
  1, 2, 0, 1], [1, 0, 0, 0, 2, 1, 0, 1]]), ([1, 1, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 0, 0, 1, 3,
  1], [0, 0, 0, 1, 0, 0, 2, 1], [0, 0, 0, 1, 0, 0, 3, 1], [0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1,
  2, 0, 1, 1], [0, 0, 1, 0, 0, 0, 2, 1], [0, 0, 1, 0, 0, 0, 3, 1], [0, 0, 1, 0, 1, 0, 1, 1], [0,
  0, 1, 0, 2, 0, 1, 1], [0, 1, 0, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 0, 3, 1], [0, 1, 0, 0, 1, 0, 1,
  1], [0, 1, 0, 0, 2, 0, 1, 1], [1, 0, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0,
  1, 0, 1, 1], [1, 0, 0, 0, 2, 0, 1, 1]]), ([1, 1, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 0, 2,
  1], [0, 0, 0, 3, 0, 1, 0, 1], [0, 0, 0, 3, 1, 0, 0, 1], [0, 0, 1, 0, 1, 0, 2, 1], [0, 0, 3, 0,
  0, 1, 0, 1], [0, 0, 3, 0, 1, 0, 0, 1], [0, 1, 0, 2, 0, 0, 0, 1], [0, 1, 0, 3, 0, 0, 0, 1], [0,
  1, 2, 0, 0, 0, 0, 1], [0, 1, 3, 0, 0, 0, 0, 1], [1, 0, 0, 2, 0, 0, 0, 1], [1, 0, 0, 3, 0, 0, 0,
  1], [1, 0, 2, 0, 0, 0, 0, 1], [1, 0, 3, 0, 0, 0, 0, 1]]), ([1, 1, 0, 0, 1, 0, 1, -1, 1], [[0, 0,
  0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 1, 0, 0, 1, 1, 1],
  [0, 0, 1, 0, 0, 2, 1, 1], [0, 0, 2, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2,
  0, 1], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 2, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 0,
  1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 1, 0, -2,
  1], [[0, 0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 0,
  0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 2, 1], [0,
  1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 2, 1], [0, 2, 0, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 0, 2,
  1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 0, 2, 1], [1, 0, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1,
  0, 0, 2, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 2, 1], [2, 0, 0, 0, 0, 0, 1, 1], [2,
  0, 0, 0, 0, 0, 2, 1]]), ([0, 0, 1, 1, 1, 0, 0, -1, 1], [[0, 2, 0, 1, 0, 0, 0, 1], [0, 2, 1, 0,
  0, 0, 0, 1], [0, 3, 0, 0, 1, 0, 0, 1], [0, 3, 0, 1, 0, 0, 0, 1], [0, 3, 1, 0, 0, 0, 0, 1], [2,
  0, 0, 1, 0, 0, 0, 1], [2, 0, 1, 0, 0, 0, 0, 1], [3, 0, 0, 0, 1, 0, 0, 1], [3, 0, 0, 1, 0, 0, 0,
  1], [3, 0, 1, 0, 0, 0, 0, 1]]), ([0, 0, -2, -1, 0, 0, 0, 2], [[0, 0, 0, 2, 1, 0, 1, 1], [0, 0,
  0, 2, 1, 1, 0, 1], [0, 1, 0, 2, 0, 0, 1, 1], [0, 1, 0, 2, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0, 0, 1],
  [0, 1, 1, 0, 2, 0, 0, 1], [0, 2, 0, 2, 0, 0, 0, 1], [1, 0, 0, 2, 0, 0, 1, 1], [1, 0, 0, 2, 0, 1,
  0, 1], [1, 0, 1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 0, 0, 1], [2, 0, 0, 2, 0, 0, 0, 1]]), ([1, 1,
  0, 0, 1, 1, 1, -2, 1], [[0, 1, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 1, 0, 0, 1]]), ([0, 0, 0, 0, 0,
  1, 1, -1, 1], [[0, 2, 0, 0, 1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1, 0, 0, 1, 1], [0,
  2, 0, 1, 0, 1, 0, 1], [0, 2, 1, 0, 0, 0, 1, 1], [0, 2, 1, 0, 0, 1, 0, 1], [2, 0, 0, 0, 1, 0, 1,
  1], [2, 0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 1, 0, 0, 1, 1], [2, 0, 0, 1, 0, 1, 0, 1], [2, 0, 1, 0,
  0, 0, 1, 1], [2, 0, 1, 0, 0, 1, 0, 1]])]
theorem ok73 : FacetFamily.Ok 7 (A73.map fun a => (a, 1)) U73 ![41, 41, 30, 44, 57, 66, 66] 91 4
  S73 :=
  by decide +kernel
/-- The facet family of the class 73. -/
noncomputable def F73 : FacetFamily 7 := FacetFamily.ofCheck (A73.map fun a => (a, 1)) U73 _ _ 4
  S73 ok73
/-- The packed raises of the exponents. -/
def As73 : List ℕ := [(nat_lit 75853083689792074481664), (nat_lit 151410947434471396347904),
  (nat_lit
  5017586446747396276224), (nat_lit 80575450191426718142464), (nat_lit 9739952948382039937024),
  (nat_lit 75576382528686431207425), (nat_lit 151134246273365753073665), (nat_lit
  4740885285641753001985), (nat_lit 80298749030321074868225), (nat_lit 9463251787276396662785),
  (nat_lit 75594829291525138088192), (nat_lit 4759332048480459882752), (nat_lit
  75559088706112749441026), (nat_lit 151116952450792071307266), (nat_lit 4723591463068071235586),
  (nat_lit 80281455207747393101826), (nat_lit 9445957964702714896386), (nat_lit
  296372885377777729792), (nat_lit 75854236630057099596032), (nat_lit 5018739387012421390592),
  (nat_lit 19671724272134455553), (nat_lit 75577535468951456321793), (nat_lit
  4742038225906778116353), (nat_lit 38118487110841336320), (nat_lit 75560241646377774555394),
  (nat_lit 4724744403333096349954), (nat_lit 297525825642802844160), (nat_lit
  20824664537159569921), (nat_lit 75853155766082374598672), (nat_lit 5017658523037696393232),
  (nat_lit 75576454604976731324433), (nat_lit 4740957361932053118993), (nat_lit
  75559160782403049558034), (nat_lit 4723663539358371352594), (nat_lit 296444961668077846800),
  (nat_lit 19743800562434572561), (nat_lit 75853016134766620053504), (nat_lit
  151410879879445941919744), (nat_lit 5017518891721941848064), (nat_lit 80575382636401263714304),
  (nat_lit 9739885393356585508864), (nat_lit 75576314973660976779265), (nat_lit
  151134178718340298645505), (nat_lit 4740817730616298573825), (nat_lit 80298681475295620440065),
  (nat_lit 9463184232250942234625), (nat_lit 75594761736499683660032), (nat_lit
  4759264493455005454592), (nat_lit 75559021151087295012866), (nat_lit 151116884895766616879106),
  (nat_lit 4723523908042616807426), (nat_lit 80281387652721938673666), (nat_lit
  9445890409677260468226), (nat_lit 296305330352323301632), (nat_lit 75854169075031645167872),
  (nat_lit 5018671831986966962432), (nat_lit 19604169246680027393), (nat_lit
  75577467913926001893633), (nat_lit 4741970670881323688193), (nat_lit 38050932085386908160),
  (nat_lit 75560174091352320127234), (nat_lit 4724676848307641921794), (nat_lit
  297458270617348416000), (nat_lit 20757109511705141761), (nat_lit 295224466377598304272),
  (nat_lit 75853088211056920170512), (nat_lit 5017590968012241965072), (nat_lit
  18523305271955030033), (nat_lit 75576387049951276896273), (nat_lit 4740889806906598690833),
  (nat_lit 36970068110661910800), (nat_lit 1229482698273263634), (nat_lit
  75559093227377595129874), (nat_lit 4723595984332916924434), (nat_lit 296377406642623418640),
  (nat_lit 19676245536980144401), (nat_lit 2382422963298378002), (nat_lit 295296542667898421280),
  (nat_lit 18595381562255147041), (nat_lit 1301558988573380642), (nat_lit
  75853020656031465742352), (nat_lit 5017523412986787536912), (nat_lit 75576319494925822468113),
  (nat_lit 4740822251881144262673), (nat_lit 75559025672352140701714), (nat_lit
  4723528429307462496274), (nat_lit 296309851617168990480), (nat_lit 19608690511525716241),
  (nat_lit 295228987642443993120), (nat_lit 18527826536800718881), (nat_lit 1234003963118952482)]
/-- The packed raises of all exponents. -/
def Es73 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 75853083689792074481664)), ((nat_lit 0),
  (nat_lit
  151410947434471396347904)), ((nat_lit 0), (nat_lit 5017586446747396276224)), ((nat_lit 0),
  (nat_lit 80575450191426718142464)), ((nat_lit 0), (nat_lit 9739952948382039937024)), ((nat_lit
  0), (nat_lit 75576382528686431207425)), ((nat_lit 0), (nat_lit 151134246273365753073665)),
  ((nat_lit 0), (nat_lit 4740885285641753001985)), ((nat_lit 0), (nat_lit
  80298749030321074868225)), ((nat_lit 0), (nat_lit 9463251787276396662785)), ((nat_lit 0),
  (nat_lit 75594829291525138088192)), ((nat_lit 0), (nat_lit 4759332048480459882752)), ((nat_lit
  0), (nat_lit 75559088706112749441026)), ((nat_lit 0), (nat_lit 151116952450792071307266)),
  ((nat_lit 0), (nat_lit 4723591463068071235586)), ((nat_lit 0), (nat_lit
  80281455207747393101826)), ((nat_lit 0), (nat_lit 9445957964702714896386)), ((nat_lit 0),
  (nat_lit 296372885377777729792)), ((nat_lit 0), (nat_lit 75854236630057099596032)), ((nat_lit
  0), (nat_lit 5018739387012421390592)), ((nat_lit 0), (nat_lit 19671724272134455553)), ((nat_lit
  0), (nat_lit 75577535468951456321793)), ((nat_lit 0), (nat_lit 4742038225906778116353)),
  ((nat_lit 0), (nat_lit 38118487110841336320)), ((nat_lit 0), (nat_lit 75560241646377774555394)),
  ((nat_lit 0), (nat_lit 4724744403333096349954)), ((nat_lit 0), (nat_lit 297525825642802844160)),
  ((nat_lit 0), (nat_lit 20824664537159569921)), ((nat_lit 0), (nat_lit 75853155766082374598672)),
  ((nat_lit 0), (nat_lit 5017658523037696393232)), ((nat_lit 0), (nat_lit
  75576454604976731324433)), ((nat_lit 0), (nat_lit 4740957361932053118993)), ((nat_lit 0),
  (nat_lit 75559160782403049558034)), ((nat_lit 0), (nat_lit 4723663539358371352594)), ((nat_lit
  0), (nat_lit 296444961668077846800)), ((nat_lit 0), (nat_lit 19743800562434572561)), ((nat_lit
  0), (nat_lit 75853016134766620053504)), ((nat_lit 0), (nat_lit 151410879879445941919744)),
  ((nat_lit 0), (nat_lit 5017518891721941848064)), ((nat_lit 0), (nat_lit
  80575382636401263714304)), ((nat_lit 0), (nat_lit 9739885393356585508864)), ((nat_lit 0),
  (nat_lit 75576314973660976779265)), ((nat_lit 0), (nat_lit 151134178718340298645505)), ((nat_lit
  0), (nat_lit 4740817730616298573825)), ((nat_lit 0), (nat_lit 80298681475295620440065)),
  ((nat_lit 0), (nat_lit 9463184232250942234625)), ((nat_lit 0), (nat_lit
  75594761736499683660032)), ((nat_lit 0), (nat_lit 4759264493455005454592)), ((nat_lit 0),
  (nat_lit 75559021151087295012866)), ((nat_lit 0), (nat_lit 151116884895766616879106)), ((nat_lit
  0), (nat_lit 4723523908042616807426)), ((nat_lit 0), (nat_lit 80281387652721938673666)),
  ((nat_lit 0), (nat_lit 9445890409677260468226)), ((nat_lit 0), (nat_lit 296305330352323301632)),
  ((nat_lit 0), (nat_lit 75854169075031645167872)), ((nat_lit 0), (nat_lit
  5018671831986966962432)), ((nat_lit 0), (nat_lit 19604169246680027393)), ((nat_lit 0), (nat_lit
  75577467913926001893633)), ((nat_lit 0), (nat_lit 4741970670881323688193)), ((nat_lit 0),
  (nat_lit 38050932085386908160)), ((nat_lit 0), (nat_lit 75560174091352320127234)), ((nat_lit 0),
  (nat_lit 4724676848307641921794)), ((nat_lit 0), (nat_lit 297458270617348416000)), ((nat_lit 0),
  (nat_lit 20757109511705141761)), ((nat_lit 0), (nat_lit 295224466377598304272)), ((nat_lit 0),
  (nat_lit 75853088211056920170512)), ((nat_lit 0), (nat_lit 5017590968012241965072)), ((nat_lit
  0), (nat_lit 18523305271955030033)), ((nat_lit 0), (nat_lit 75576387049951276896273)), ((nat_lit
  0), (nat_lit 4740889806906598690833)), ((nat_lit 0), (nat_lit 36970068110661910800)), ((nat_lit
  0), (nat_lit 1229482698273263634)), ((nat_lit 0), (nat_lit 75559093227377595129874)), ((nat_lit
  0), (nat_lit 4723595984332916924434)), ((nat_lit 0), (nat_lit 296377406642623418640)), ((nat_lit
  0), (nat_lit 19676245536980144401)), ((nat_lit 0), (nat_lit 2382422963298378002)), ((nat_lit 0),
  (nat_lit 295296542667898421280)), ((nat_lit 0), (nat_lit 18595381562255147041)), ((nat_lit 0),
  (nat_lit 1301558988573380642)), ((nat_lit 0), (nat_lit 75853020656031465742352)), ((nat_lit 0),
  (nat_lit 5017523412986787536912)), ((nat_lit 0), (nat_lit 75576319494925822468113)), ((nat_lit
  0), (nat_lit 4740822251881144262673)), ((nat_lit 0), (nat_lit 75559025672352140701714)),
  ((nat_lit 0), (nat_lit 4723528429307462496274)), ((nat_lit 0), (nat_lit 296309851617168990480)),
  ((nat_lit 0), (nat_lit 19608690511525716241)), ((nat_lit 0), (nat_lit 295228987642443993120)),
  ((nat_lit 0), (nat_lit 18527826536800718881)), ((nat_lit 0), (nat_lit 1234003963118952482)),
  ((nat_lit 268435456), (nat_lit 75853011632266772812032)), ((nat_lit 268435456), (nat_lit
  151410875376946094678272)), ((nat_lit 268435456), (nat_lit 5017514389222094606592)), ((nat_lit
  268435456), (nat_lit 80575378133901416472832)), ((nat_lit 268435456), (nat_lit
  9739880890856738267392)), ((nat_lit 268435456), (nat_lit 75576310471161129537793)), ((nat_lit
  268435456), (nat_lit 151134174215840451404033)), ((nat_lit 268435456), (nat_lit
  4740813228116451332353)), ((nat_lit 268435456), (nat_lit 80298676972795773198593)), ((nat_lit
  268435456), (nat_lit 9463179729751094993153)), ((nat_lit 268435456), (nat_lit
  75594757233999836418560)), ((nat_lit 268435456), (nat_lit 4759259990955158213120)), ((nat_lit
  268435456), (nat_lit 75559016648587447771394)), ((nat_lit 268435456), (nat_lit
  151116880393266769637634)), ((nat_lit 268435456), (nat_lit 4723519405542769565954)), ((nat_lit
  268435456), (nat_lit 80281383150222091432194)), ((nat_lit 268435456), (nat_lit
  9445885907177413226754)), ((nat_lit 268435456), (nat_lit 296300827852476060160)), ((nat_lit
  268435456), (nat_lit 75854164572531797926400)), ((nat_lit 268435456), (nat_lit
  5018667329487119720960)), ((nat_lit 268435456), (nat_lit 19599666746832785921)), ((nat_lit
  268435456), (nat_lit 75577463411426154652161)), ((nat_lit 268435456), (nat_lit
  4741966168381476446721)), ((nat_lit 268435456), (nat_lit 38046429585539666688)), ((nat_lit
  268435456), (nat_lit 75560169588852472885762)), ((nat_lit 268435456), (nat_lit
  4724672345807794680322)), ((nat_lit 268435456), (nat_lit 297453768117501174528)), ((nat_lit
  268435456), (nat_lit 20752607011857900289)), ((nat_lit 268435456), (nat_lit
  75557935784612722774034)), ((nat_lit 268435456), (nat_lit 151115799529292044640274)), ((nat_lit
  268435456), (nat_lit 4722438541568044568594)), ((nat_lit 268435456), (nat_lit
  80280302286247366434834)), ((nat_lit 268435456), (nat_lit 9444805043202688229394)), ((nat_lit
  268435456), (nat_lit 295219963877751062800)), ((nat_lit 268435456), (nat_lit
  75853083708557072929040)), ((nat_lit 268435456), (nat_lit 5017586465512394723600)), ((nat_lit
  268435456), (nat_lit 18518802772107788561)), ((nat_lit 268435456), (nat_lit
  75576382547451429654801)), ((nat_lit 268435456), (nat_lit 4740885304406751449361)), ((nat_lit
  268435456), (nat_lit 36965565610814669328)), ((nat_lit 268435456), (nat_lit
  1224980198426022162)), ((nat_lit 268435456), (nat_lit 75559088724877747888402)), ((nat_lit
  268435456), (nat_lit 4723591481833069682962)), ((nat_lit 268435456), (nat_lit
  296372904142776177168)), ((nat_lit 268435456), (nat_lit 19671743037132902929)), ((nat_lit
  268435456), (nat_lit 2377920463451136530)), ((nat_lit 268435456), (nat_lit
  75558007860903022891042)), ((nat_lit 268435456), (nat_lit 4722510617858344685602)), ((nat_lit
  268435456), (nat_lit 295292040168051179808)), ((nat_lit 268435456), (nat_lit
  18590879062407905569)), ((nat_lit 268435456), (nat_lit 1297056488726139170)), ((nat_lit
  268435456), (nat_lit 75557868229587268345874)), ((nat_lit 268435456), (nat_lit
  151115731974266590212114)), ((nat_lit 268435456), (nat_lit 4722370986542590140434)), ((nat_lit
  268435456), (nat_lit 80280234731221912006674)), ((nat_lit 268435456), (nat_lit
  9444737488177233801234)), ((nat_lit 268435456), (nat_lit 295152408852296634640)), ((nat_lit
  268435456), (nat_lit 75853016153531618500880)), ((nat_lit 268435456), (nat_lit
  5017518910486940295440)), ((nat_lit 268435456), (nat_lit 18451247746653360401)), ((nat_lit
  268435456), (nat_lit 75576314992425975226641)), ((nat_lit 268435456), (nat_lit
  4740817749381297021201)), ((nat_lit 268435456), (nat_lit 36898010585360241168)), ((nat_lit
  268435456), (nat_lit 1157425172971594002)), ((nat_lit 268435456), (nat_lit
  75559021169852293460242)), ((nat_lit 268435456), (nat_lit 4723523926807615254802)), ((nat_lit
  268435456), (nat_lit 296305349117321749008)), ((nat_lit 268435456), (nat_lit
  19604188011678474769)), ((nat_lit 268435456), (nat_lit 2310365437996708370)), ((nat_lit
  268435456), (nat_lit 76561198246596642)), ((nat_lit 268435456), (nat_lit
  75557940305877568462882)), ((nat_lit 268435456), (nat_lit 4722443062832890257442)), ((nat_lit
  268435456), (nat_lit 18523324036953477409)), ((nat_lit 268435456), (nat_lit
  1229501463271711010)), ((nat_lit 268435456), (nat_lit 148637488546713650)), ((nat_lit
  268435456), (nat_lit 75557872750852114034722)), ((nat_lit 268435456), (nat_lit
  4722375507807435829282)), ((nat_lit 268435456), (nat_lit 295156930117142323488)), ((nat_lit
  268435456), (nat_lit 18455769011499049249)), ((nat_lit 268435456), (nat_lit
  1161946437817282850)), ((nat_lit 268435456), (nat_lit 81082463092285490)), ((nat_lit 536870912),
  (nat_lit 75557863727087421104402)), ((nat_lit 536870912), (nat_lit 151115727471766742970642)),
  ((nat_lit 536870912), (nat_lit 4722366484042742898962)), ((nat_lit 536870912), (nat_lit
  80280230228722064765202)), ((nat_lit 536870912), (nat_lit 9444732985677386559762)), ((nat_lit
  536870912), (nat_lit 1152922673124352530)), ((nat_lit 536870912), (nat_lit
  75559016667352446218770)), ((nat_lit 536870912), (nat_lit 4723519424307768013330)), ((nat_lit
  536870912), (nat_lit 2305862938149466898)), ((nat_lit 536870912), (nat_lit 72058698399355170)),
  ((nat_lit 536870912), (nat_lit 75557935803377721221410)), ((nat_lit 536870912), (nat_lit
  4722438560333043015970)), ((nat_lit 536870912), (nat_lit 1224998963424469538)), ((nat_lit
  536870912), (nat_lit 144134988699472178)), ((nat_lit 536870912), (nat_lit 4503672944927010)),
  ((nat_lit 536870912), (nat_lit 75557868248352266793250)), ((nat_lit 536870912), (nat_lit
  4722371005307588587810)), ((nat_lit 536870912), (nat_lit 1157443937970041378)), ((nat_lit
  536870912), (nat_lit 9024937790615858))]
/-- The packed raises of the exponents of numerators. -/
def Et73 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 75853011632266772812032)), ((nat_lit
  268435456), (nat_lit
  151410875376946094678272)), ((nat_lit 268435456), (nat_lit 5017514389222094606592)), ((nat_lit
  268435456), (nat_lit 80575378133901416472832)), ((nat_lit 268435456), (nat_lit
  9739880890856738267392)), ((nat_lit 268435456), (nat_lit 75576310471161129537793)), ((nat_lit
  268435456), (nat_lit 151134174215840451404033)), ((nat_lit 268435456), (nat_lit
  4740813228116451332353)), ((nat_lit 268435456), (nat_lit 80298676972795773198593)), ((nat_lit
  268435456), (nat_lit 9463179729751094993153)), ((nat_lit 268435456), (nat_lit
  75594757233999836418560)), ((nat_lit 268435456), (nat_lit 4759259990955158213120)), ((nat_lit
  268435456), (nat_lit 75559016648587447771394)), ((nat_lit 268435456), (nat_lit
  151116880393266769637634)), ((nat_lit 268435456), (nat_lit 4723519405542769565954)), ((nat_lit
  268435456), (nat_lit 80281383150222091432194)), ((nat_lit 268435456), (nat_lit
  9445885907177413226754)), ((nat_lit 268435456), (nat_lit 296300827852476060160)), ((nat_lit
  268435456), (nat_lit 75854164572531797926400)), ((nat_lit 268435456), (nat_lit
  5018667329487119720960)), ((nat_lit 268435456), (nat_lit 19599666746832785921)), ((nat_lit
  268435456), (nat_lit 75577463411426154652161)), ((nat_lit 268435456), (nat_lit
  4741966168381476446721)), ((nat_lit 268435456), (nat_lit 38046429585539666688)), ((nat_lit
  268435456), (nat_lit 75560169588852472885762)), ((nat_lit 268435456), (nat_lit
  4724672345807794680322)), ((nat_lit 268435456), (nat_lit 297453768117501174528)), ((nat_lit
  268435456), (nat_lit 20752607011857900289)), ((nat_lit 268435456), (nat_lit
  75557935784612722774034)), ((nat_lit 268435456), (nat_lit 151115799529292044640274)), ((nat_lit
  268435456), (nat_lit 4722438541568044568594)), ((nat_lit 268435456), (nat_lit
  80280302286247366434834)), ((nat_lit 268435456), (nat_lit 9444805043202688229394)), ((nat_lit
  268435456), (nat_lit 295219963877751062800)), ((nat_lit 268435456), (nat_lit
  75853083708557072929040)), ((nat_lit 268435456), (nat_lit 5017586465512394723600)), ((nat_lit
  268435456), (nat_lit 18518802772107788561)), ((nat_lit 268435456), (nat_lit
  75576382547451429654801)), ((nat_lit 268435456), (nat_lit 4740885304406751449361)), ((nat_lit
  268435456), (nat_lit 36965565610814669328)), ((nat_lit 268435456), (nat_lit
  1224980198426022162)), ((nat_lit 268435456), (nat_lit 75559088724877747888402)), ((nat_lit
  268435456), (nat_lit 4723591481833069682962)), ((nat_lit 268435456), (nat_lit
  296372904142776177168)), ((nat_lit 268435456), (nat_lit 19671743037132902929)), ((nat_lit
  268435456), (nat_lit 2377920463451136530)), ((nat_lit 268435456), (nat_lit
  75558007860903022891042)), ((nat_lit 268435456), (nat_lit 4722510617858344685602)), ((nat_lit
  268435456), (nat_lit 295292040168051179808)), ((nat_lit 268435456), (nat_lit
  18590879062407905569)), ((nat_lit 268435456), (nat_lit 1297056488726139170)), ((nat_lit
  268435456), (nat_lit 75557868229587268345874)), ((nat_lit 268435456), (nat_lit
  151115731974266590212114)), ((nat_lit 268435456), (nat_lit 4722370986542590140434)), ((nat_lit
  268435456), (nat_lit 80280234731221912006674)), ((nat_lit 268435456), (nat_lit
  9444737488177233801234)), ((nat_lit 268435456), (nat_lit 295152408852296634640)), ((nat_lit
  268435456), (nat_lit 75853016153531618500880)), ((nat_lit 268435456), (nat_lit
  5017518910486940295440)), ((nat_lit 268435456), (nat_lit 18451247746653360401)), ((nat_lit
  268435456), (nat_lit 75576314992425975226641)), ((nat_lit 268435456), (nat_lit
  4740817749381297021201)), ((nat_lit 268435456), (nat_lit 36898010585360241168)), ((nat_lit
  268435456), (nat_lit 1157425172971594002)), ((nat_lit 268435456), (nat_lit
  75559021169852293460242)), ((nat_lit 268435456), (nat_lit 4723523926807615254802)), ((nat_lit
  268435456), (nat_lit 296305349117321749008)), ((nat_lit 268435456), (nat_lit
  19604188011678474769)), ((nat_lit 268435456), (nat_lit 2310365437996708370)), ((nat_lit
  268435456), (nat_lit 76561198246596642)), ((nat_lit 268435456), (nat_lit
  75557940305877568462882)), ((nat_lit 268435456), (nat_lit 4722443062832890257442)), ((nat_lit
  268435456), (nat_lit 18523324036953477409)), ((nat_lit 268435456), (nat_lit
  1229501463271711010)), ((nat_lit 268435456), (nat_lit 148637488546713650)), ((nat_lit
  268435456), (nat_lit 75557872750852114034722)), ((nat_lit 268435456), (nat_lit
  4722375507807435829282)), ((nat_lit 268435456), (nat_lit 295156930117142323488)), ((nat_lit
  268435456), (nat_lit 18455769011499049249)), ((nat_lit 268435456), (nat_lit
  1161946437817282850)), ((nat_lit 268435456), (nat_lit 81082463092285490)), ((nat_lit 536870912),
  (nat_lit 75557863727087421104402)), ((nat_lit 536870912), (nat_lit 151115727471766742970642)),
  ((nat_lit 536870912), (nat_lit 4722366484042742898962)), ((nat_lit 536870912), (nat_lit
  80280230228722064765202)), ((nat_lit 536870912), (nat_lit 9444732985677386559762)), ((nat_lit
  536870912), (nat_lit 1152922673124352530)), ((nat_lit 536870912), (nat_lit
  75559016667352446218770)), ((nat_lit 536870912), (nat_lit 4723519424307768013330)), ((nat_lit
  536870912), (nat_lit 2305862938149466898)), ((nat_lit 536870912), (nat_lit 72058698399355170)),
  ((nat_lit 536870912), (nat_lit 75557935803377721221410)), ((nat_lit 536870912), (nat_lit
  4722438560333043015970)), ((nat_lit 536870912), (nat_lit 1224998963424469538)), ((nat_lit
  536870912), (nat_lit 144134988699472178)), ((nat_lit 536870912), (nat_lit 4503672944927010)),
  ((nat_lit 536870912), (nat_lit 75557868248352266793250)), ((nat_lit 536870912), (nat_lit
  4722371005307588587810)), ((nat_lit 536870912), (nat_lit 1157443937970041378)), ((nat_lit
  536870912), (nat_lit 9024937790615858))]
/-- The rows as pairs of natural numbers. -/
def V73 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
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
def C73 : Cols := ⟨[(nat_lit 1569275433846670190957619427149236072234672252303097987072), (nat_lit
  1532495540865888857030418374469777392702130309272961024), (nat_lit
  1496577676626843260311920588169682894391861522202622), (nat_lit
  1461501637329574989551004300925365283842530738175), (nat_lit
  1427247691378031228376544070968729472280297472), (nat_lit
  1393795246979510027874151037129929103770624), (nat_lit
  1359801537763422720653760797600536069120), (nat_lit 5313015222716262802478242444902136834),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  75557863744679321866240), (nat_lit 4722366501634643660800), (nat_lit 295147923944350155006),
  (nat_lit 18446762838706880767), (nat_lit 1152940265025114368), (nat_lit 72076290300117008),
  (nat_lit 4521264845688848), (nat_lit 0), (nat_lit 18764998447376)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 55121897656590),
  (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
