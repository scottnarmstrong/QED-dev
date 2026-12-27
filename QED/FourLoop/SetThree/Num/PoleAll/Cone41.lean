/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 74 to 74 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 74: 7 lines -/

/-- The exponents of the class 74. -/
noncomputable def A74 : List (List ℕ) := [(nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864),
  (nat_lit 1049089), (nat_lit 1049104),
  (nat_lit 1052673), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052929), (nat_lit 1052944),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114144),
  (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118208),
  (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424),
  (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784), (nat_lit 16777473), (nat_lit 16777488), (nat_lit 16777504), (nat_lit
  16777729), (nat_lit 16777744), (nat_lit 16781313), (nat_lit 16781328), (nat_lit 16781344),
  (nat_lit 16781569), (nat_lit 16781584), (nat_lit 16785409), (nat_lit 16785424), (nat_lit
  16842753), (nat_lit 16842768), (nat_lit 16842784), (nat_lit 16843008), (nat_lit 16843009),
  (nat_lit 16843024), (nat_lit 16843264), (nat_lit 16846848), (nat_lit 16846849), (nat_lit
  16846864), (nat_lit 16847104), (nat_lit 16850944), (nat_lit 16908289), (nat_lit 16908304),
  (nat_lit 16908544), (nat_lit 16912384), (nat_lit 17826048), (nat_lit 17826049), (nat_lit
  17826064), (nat_lit 17826304), (nat_lit 17829888), (nat_lit 17829889), (nat_lit 17829904),
  (nat_lit 17830144), (nat_lit 17833984), (nat_lit 17891328), (nat_lit 17891329), (nat_lit
  17891344), (nat_lit 17891584), (nat_lit 17895424), (nat_lit 17956864), (nat_lit 18874624),
  (nat_lit 18878464), (nat_lit 18939904), (nat_lit 33554689), (nat_lit 33554704), (nat_lit
  33558529), (nat_lit 33558544), (nat_lit 33619969), (nat_lit 33619984), (nat_lit 33620224),
  (nat_lit 33624064), (nat_lit 34603264), (nat_lit 34607104), (nat_lit 34668544)].map (digsK 7)
/-- The exponents of the class 74 with the total power of the variables off the face, packed. -/
def tE74 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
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
  (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf)))) (nat_lit 1118464) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0)
  .leaf) (nat_lit 1179664) (nat_lit 0) (.node (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)
  (nat_lit 1183744) (nat_lit 0) .leaf)) (nat_lit 2097409) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit
  0) .leaf))) (nat_lit 2162944) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2166784)
  (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf) (nat_lit 16777729) (nat_lit 0) .leaf))
  (nat_lit 16777744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf)
  (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node .leaf (nat_lit
  16781569) (nat_lit 0) .leaf))))) (nat_lit 16781584) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 16785409) (nat_lit 0) .leaf) (nat_lit 16785424) (nat_lit 0) .leaf)
  (nat_lit 16842753) (nat_lit 0) (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf)
  (nat_lit 16842784) (nat_lit 0) .leaf)) (nat_lit 16843008) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16843264)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849)
  (nat_lit 0) .leaf))) (nat_lit 16846864) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16847104) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit
  0) (.node (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0)
  .leaf)) (nat_lit 16912384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826048) (nat_lit 0)
  .leaf) (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) (.node .leaf
  (nat_lit 17826304) (nat_lit 0) .leaf)))) (nat_lit 17829888) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) .leaf)
  (nat_lit 17830144) (nat_lit 0) (.node (.node .leaf (nat_lit 17833984) (nat_lit 0) .leaf)
  (nat_lit 17891328) (nat_lit 0) .leaf)) (nat_lit 17891329) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) .leaf) (nat_lit 17895424)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit 18874624)
  (nat_lit 0) .leaf))) (nat_lit 18878464) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  18939904) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33554704) (nat_lit
  0) (.node (.node .leaf (nat_lit 33558529) (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0)
  .leaf)) (nat_lit 33619969) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33619984) (nat_lit 0)
  .leaf) (nat_lit 33620224) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit 0) (.node .leaf
  (nat_lit 34603264) (nat_lit 0) .leaf)))))) (nat_lit 34607104) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf) (nat_lit 268435713)
  (nat_lit 0) .leaf) (nat_lit 268435728) (nat_lit 0) (.node (.node .leaf (nat_lit 268435744)
  (nat_lit 0) .leaf) (nat_lit 268435969) (nat_lit 0) .leaf)) (nat_lit 268435984) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 268439553) (nat_lit 0) .leaf) (nat_lit 268439568) (nat_lit
  0) .leaf) (nat_lit 268439584) (nat_lit 0) (.node (.node .leaf (nat_lit 268439809) (nat_lit 0)
  .leaf) (nat_lit 268439824) (nat_lit 0) .leaf))) (nat_lit 268443649) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 268443664) (nat_lit 0) .leaf) (nat_lit 268500993) (nat_lit 0)
  .leaf) (nat_lit 268501008) (nat_lit 0) (.node (.node .leaf (nat_lit 268501024) (nat_lit 0)
  .leaf) (nat_lit 268501248) (nat_lit 0) .leaf)) (nat_lit 268501249) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 268501264) (nat_lit 0) .leaf) (nat_lit 268501504) (nat_lit 0) .leaf)
  (nat_lit 268505088) (nat_lit 0) (.node .leaf (nat_lit 268505089) (nat_lit 0) .leaf)))) (nat_lit
  268505104) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 268505344) (nat_lit 0)
  .leaf) (nat_lit 268509184) (nat_lit 0) .leaf) (nat_lit 268566529) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268566544) (nat_lit 0) .leaf) (nat_lit 268566784) (nat_lit 0) .leaf)) (nat_lit
  268570624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269484033) (nat_lit 0) .leaf)
  (nat_lit 269484048) (nat_lit 0) .leaf) (nat_lit 269484064) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269484288) (nat_lit 0) .leaf) (nat_lit 269484289) (nat_lit 0) .leaf))) (nat_lit
  269484304) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 269484544) (nat_lit 0) .leaf)
  (nat_lit 269488128) (nat_lit 0) .leaf) (nat_lit 269488129) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269488144) (nat_lit 0) .leaf) (nat_lit 269488384) (nat_lit 0) .leaf)) (nat_lit
  269492224) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269549568) (nat_lit 0) .leaf)
  (nat_lit 269549569) (nat_lit 0) .leaf) (nat_lit 269549584) (nat_lit 0) (.node .leaf (nat_lit
  269549824) (nat_lit 0) .leaf))))) (nat_lit 269553664) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 269615104) (nat_lit 0) .leaf) (nat_lit 270532609) (nat_lit 0)
  .leaf) (nat_lit 270532624) (nat_lit 0) (.node (.node .leaf (nat_lit 270532864) (nat_lit 0)
  .leaf) (nat_lit 270536704) (nat_lit 0) .leaf)) (nat_lit 270598144) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 285212673) (nat_lit 0) .leaf) (nat_lit 285212688) (nat_lit 0) .leaf)
  (nat_lit 285212704) (nat_lit 0) (.node (.node .leaf (nat_lit 285212929) (nat_lit 0) .leaf)
  (nat_lit 285212944) (nat_lit 0) .leaf))) (nat_lit 285216769) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 285216784) (nat_lit 0) .leaf) (nat_lit 285278208) (nat_lit 0) .leaf)
  (nat_lit 285278209) (nat_lit 0) (.node (.node .leaf (nat_lit 285278224) (nat_lit 0) .leaf)
  (nat_lit 285278464) (nat_lit 0) .leaf)) (nat_lit 285282304) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 285343744) (nat_lit 0) .leaf) (nat_lit 286261248) (nat_lit 0) .leaf) (nat_lit
  286261249) (nat_lit 0) (.node .leaf (nat_lit 286261264) (nat_lit 0) .leaf)))) (nat_lit
  286261504) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 286265344) (nat_lit 0)
  .leaf) (nat_lit 286326784) (nat_lit 0) .leaf) (nat_lit 287309824) (nat_lit 0) (.node (.node
  .leaf (nat_lit 301989889) (nat_lit 0) .leaf) (nat_lit 301989904) (nat_lit 0) .leaf)) (nat_lit
  302055424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 303038464) (nat_lit 0) .leaf)
  (nat_lit 536870913) (nat_lit 0) .leaf) (nat_lit 536870928) (nat_lit 0) (.node .leaf (nat_lit
  536870944) (nat_lit 0) .leaf))) (nat_lit 536871169) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 536871184) (nat_lit 0) .leaf) (nat_lit 536936448) (nat_lit 0) .leaf) (nat_lit
  536936464) (nat_lit 0) (.node (.node .leaf (nat_lit 536936704) (nat_lit 0) .leaf) (nat_lit
  537001984) (nat_lit 0) .leaf)) (nat_lit 537919488) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 537919504) (nat_lit 0) .leaf) (nat_lit 537919744) (nat_lit 0) .leaf) (nat_lit
  537985024) (nat_lit 0) (.node .leaf (nat_lit 538968064) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E74 : List (List ℕ) := (keysK tE74).map (digsK 8)
/-- The rows of the class 74, with the losses. -/
def U74 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1,
  1, 0, 0, -1, 1], [1, 1,
  0, 0, 1, 0, 1, -1, 1], [1, 1, 0, 0, 1, 1, 0, -1], [1, 1, 0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0,
  0, 1, -1, 1], [1, 1, 1, 1, 0, 1, 0, -1, 1], [1, 1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, 1,
  -2, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, -1,
  4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1,
  0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 74. -/
def S74 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 0, 3,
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
  1, 0, 1, 1], [1, 0, 0, 0, 2, 0, 1, 1]]), ([1, 1, 0, 0, 1, 1, 0, -1], [[0, 0, 0, 1, 1, 0, 2, 1],
  [0, 0, 0, 3, 0, 1, 0, 1], [0, 0, 0, 3, 1, 0, 0, 1], [0, 0, 1, 0, 1, 0, 2, 1], [0, 0, 3, 0, 0, 1,
  0, 1], [0, 0, 3, 0, 1, 0, 0, 1], [0, 1, 0, 2, 0, 0, 0, 1], [0, 1, 0, 3, 0, 0, 0, 1], [0, 1, 2,
  0, 0, 0, 0, 1], [0, 1, 3, 0, 0, 0, 0, 1], [1, 0, 0, 2, 0, 0, 0, 1], [1, 0, 0, 3, 0, 0, 0, 1],
  [1, 0, 2, 0, 0, 0, 0, 1], [1, 0, 3, 0, 0, 0, 0, 1]]), ([1, 1, 0, 0, 1, 0, 1, -1, 1], [[0, 0, 0,
  1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 1, 0, 0, 1, 1, 1],
  [0, 0, 1, 0, 0, 2, 1, 1], [0, 0, 2, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2,
  0, 1], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 2, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 0,
  1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 1, 0, -2,
  1], [[0, 0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 0,
  0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 2, 1], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 2, 1], [0,
  1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 2, 1], [0, 2, 0, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 0, 2,
  1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 0, 2, 1], [1, 0, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1,
  0, 0, 2, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 2, 1], [2, 0, 0, 0, 0, 0, 1, 1], [2,
  0, 0, 0, 0, 0, 2, 1]]), ([-2, -1, 0, 0, 0, 0, 0, 2], [[0, 2, 0, 1, 0, 0, 0, 1], [0, 2, 0, 2, 0,
  0, 0, 1], [0, 2, 1, 0, 0, 0, 0, 1], [0, 2, 2, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1, 2, 1], [1, 0,
  0, 0, 0, 2, 1, 1], [1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 2, 0, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1],
  [1, 0, 1, 0, 2, 0, 0, 1]]), ([0, 0, 1, 1, 1, 0, 0, -1, 1], [[0, 2, 0, 0, 1, 0, 1, 1], [0, 2, 0,
  0, 1, 1, 0, 1], [0, 2, 0, 1, 0, 0, 1, 1], [0, 2, 0, 1, 0, 1, 0, 1], [0, 2, 1, 0, 0, 0, 1, 1],
  [0, 2, 1, 0, 0, 1, 0, 1]]), ([1, 1, 0, 0, 1, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 0, 1, 1], [0, 0, 0,
  2, 1, 1, 0, 1], [0, 0, 2, 0, 1, 0, 1, 1], [0, 0, 2, 0, 1, 1, 0, 1], [0, 1, 0, 1, 1, 0, 0, 1],
  [0, 1, 0, 2, 0, 0, 1, 1], [0, 1, 0, 2, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 2, 0, 0, 0,
  1, 1], [0, 1, 2, 0, 0, 1, 0, 1], [1, 0, 0, 2, 0, 0, 1, 1], [1, 0, 0, 2, 0, 1, 0, 1], [1, 0, 0,
  2, 1, 0, 0, 1], [1, 0, 2, 0, 0, 0, 1, 1], [1, 0, 2, 0, 0, 1, 0, 1], [1, 0, 2, 0, 1, 0, 0, 1]]),
  ([0, 0, 0, 0, 0, 1, 1, -1, 1], [])]
theorem ok74 : FacetFamily.Ok 7 (A74.map fun a => (a, 1)) U74 ![27, 39, 47, 47, 57, 68, 68] 93 4
  S74 :=
  by decide +kernel
/-- The facet family of the class 74. -/
noncomputable def F74 : FacetFamily 7 := FacetFamily.ofCheck (A74.map fun a => (a, 1)) U74 _ _ 4
  S74 ok74
/-- The packed raises of the exponents. -/
def As74 : List ℕ := [(nat_lit 75853083689792074481664), (nat_lit 5017586446747396276225), (nat_lit
  9739952948382039937024), (nat_lit 76148231613736424636672), (nat_lit 5312734370691746431233),
  (nat_lit 75576382528686431207424), (nat_lit 4740885285641753001985), (nat_lit
  9463251787276396662784), (nat_lit 75871530452630781362432), (nat_lit 5036033209586103156993),
  (nat_lit 75594829291525138088192), (nat_lit 4759332048480459882753), (nat_lit
  75559088706112749441024), (nat_lit 4723591463068071235585), (nat_lit 9445957964702714896384),
  (nat_lit 296372885377777729794), (nat_lit 75854236630057099596032), (nat_lit
  5018739387012421390593), (nat_lit 591520809322127884802), (nat_lit 19671724272134455554),
  (nat_lit 75577535468951456321792), (nat_lit 4742038225906778116353), (nat_lit
  314819648216484610562), (nat_lit 38118487110841336322), (nat_lit 75560241646377774555392),
  (nat_lit 4724744403333096349953), (nat_lit 297525825642802844162), (nat_lit
  20824664537159569922), (nat_lit 75853155766082374598672), (nat_lit 5017658523037696393233),
  (nat_lit 75576454604976731324432), (nat_lit 4740957361932053118993), (nat_lit
  75559160782403049558032), (nat_lit 4723663539358371352593), (nat_lit 296444961668077846802),
  (nat_lit 19743800562434572562), (nat_lit 75853016134766620053504), (nat_lit
  5017518891721941848065), (nat_lit 9739885393356585508864), (nat_lit 76148164058710970208512),
  (nat_lit 5312666815666292003073), (nat_lit 75576314973660976779264), (nat_lit
  4740817730616298573825), (nat_lit 9463184232250942234624), (nat_lit 75871462897605326934272),
  (nat_lit 5035965654560648728833), (nat_lit 75594761736499683660032), (nat_lit
  4759264493455005454593), (nat_lit 75559021151087295012864), (nat_lit 4723523908042616807425),
  (nat_lit 9445890409677260468224), (nat_lit 296305330352323301634), (nat_lit
  75854169075031645167872), (nat_lit 5018671831986966962433), (nat_lit 591453254296673456642),
  (nat_lit 19604169246680027394), (nat_lit 75577467913926001893632), (nat_lit
  4741970670881323688193), (nat_lit 314752093191030182402), (nat_lit 38050932085386908162),
  (nat_lit 75560174091352320127232), (nat_lit 4724676848307641921793), (nat_lit
  297458270617348416002), (nat_lit 20757109511705141762), (nat_lit 295224466377598304274),
  (nat_lit 75853088211056920170512), (nat_lit 5017590968012241965073), (nat_lit
  590372390321948459282), (nat_lit 18523305271955030034), (nat_lit 75576387049951276896272),
  (nat_lit 4740889806906598690833), (nat_lit 313671229216305185042), (nat_lit
  36970068110661910802), (nat_lit 1229482698273263634), (nat_lit 75559093227377595129872),
  (nat_lit 4723595984332916924433), (nat_lit 296377406642623418642), (nat_lit
  19676245536980144402), (nat_lit 2382422963298378002), (nat_lit 295296542667898421282), (nat_lit
  18595381562255147042), (nat_lit 1301558988573380642), (nat_lit 75853020656031465742352),
  (nat_lit 5017523412986787536913), (nat_lit 75576319494925822468112), (nat_lit
  4740822251881144262673), (nat_lit 75559025672352140701712), (nat_lit 4723528429307462496273),
  (nat_lit 296309851617168990482), (nat_lit 19608690511525716242), (nat_lit
  295228987642443993122), (nat_lit 18527826536800718882), (nat_lit 1234003963118952482)]
/-- The packed raises of all exponents. -/
def Es74 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 75853083689792074481664)), ((nat_lit 0),
  (nat_lit
  5017586446747396276225)), ((nat_lit 0), (nat_lit 9739952948382039937024)), ((nat_lit 0),
  (nat_lit 76148231613736424636672)), ((nat_lit 0), (nat_lit 5312734370691746431233)), ((nat_lit
  0), (nat_lit 75576382528686431207424)), ((nat_lit 0), (nat_lit 4740885285641753001985)),
  ((nat_lit 0), (nat_lit 9463251787276396662784)), ((nat_lit 0), (nat_lit
  75871530452630781362432)), ((nat_lit 0), (nat_lit 5036033209586103156993)), ((nat_lit 0),
  (nat_lit 75594829291525138088192)), ((nat_lit 0), (nat_lit 4759332048480459882753)), ((nat_lit
  0), (nat_lit 75559088706112749441024)), ((nat_lit 0), (nat_lit 4723591463068071235585)),
  ((nat_lit 0), (nat_lit 9445957964702714896384)), ((nat_lit 0), (nat_lit 296372885377777729794)),
  ((nat_lit 0), (nat_lit 75854236630057099596032)), ((nat_lit 0), (nat_lit
  5018739387012421390593)), ((nat_lit 0), (nat_lit 591520809322127884802)), ((nat_lit 0), (nat_lit
  19671724272134455554)), ((nat_lit 0), (nat_lit 75577535468951456321792)), ((nat_lit 0), (nat_lit
  4742038225906778116353)), ((nat_lit 0), (nat_lit 314819648216484610562)), ((nat_lit 0), (nat_lit
  38118487110841336322)), ((nat_lit 0), (nat_lit 75560241646377774555392)), ((nat_lit 0), (nat_lit
  4724744403333096349953)), ((nat_lit 0), (nat_lit 297525825642802844162)), ((nat_lit 0), (nat_lit
  20824664537159569922)), ((nat_lit 0), (nat_lit 75853155766082374598672)), ((nat_lit 0), (nat_lit
  5017658523037696393233)), ((nat_lit 0), (nat_lit 75576454604976731324432)), ((nat_lit 0),
  (nat_lit 4740957361932053118993)), ((nat_lit 0), (nat_lit 75559160782403049558032)), ((nat_lit
  0), (nat_lit 4723663539358371352593)), ((nat_lit 0), (nat_lit 296444961668077846802)), ((nat_lit
  0), (nat_lit 19743800562434572562)), ((nat_lit 0), (nat_lit 75853016134766620053504)), ((nat_lit
  0), (nat_lit 5017518891721941848065)), ((nat_lit 0), (nat_lit 9739885393356585508864)),
  ((nat_lit 0), (nat_lit 76148164058710970208512)), ((nat_lit 0), (nat_lit
  5312666815666292003073)), ((nat_lit 0), (nat_lit 75576314973660976779264)), ((nat_lit 0),
  (nat_lit 4740817730616298573825)), ((nat_lit 0), (nat_lit 9463184232250942234624)), ((nat_lit
  0), (nat_lit 75871462897605326934272)), ((nat_lit 0), (nat_lit 5035965654560648728833)),
  ((nat_lit 0), (nat_lit 75594761736499683660032)), ((nat_lit 0), (nat_lit
  4759264493455005454593)), ((nat_lit 0), (nat_lit 75559021151087295012864)), ((nat_lit 0),
  (nat_lit 4723523908042616807425)), ((nat_lit 0), (nat_lit 9445890409677260468224)), ((nat_lit
  0), (nat_lit 296305330352323301634)), ((nat_lit 0), (nat_lit 75854169075031645167872)),
  ((nat_lit 0), (nat_lit 5018671831986966962433)), ((nat_lit 0), (nat_lit 591453254296673456642)),
  ((nat_lit 0), (nat_lit 19604169246680027394)), ((nat_lit 0), (nat_lit 75577467913926001893632)),
  ((nat_lit 0), (nat_lit 4741970670881323688193)), ((nat_lit 0), (nat_lit 314752093191030182402)),
  ((nat_lit 0), (nat_lit 38050932085386908162)), ((nat_lit 0), (nat_lit 75560174091352320127232)),
  ((nat_lit 0), (nat_lit 4724676848307641921793)), ((nat_lit 0), (nat_lit 297458270617348416002)),
  ((nat_lit 0), (nat_lit 20757109511705141762)), ((nat_lit 0), (nat_lit 295224466377598304274)),
  ((nat_lit 0), (nat_lit 75853088211056920170512)), ((nat_lit 0), (nat_lit
  5017590968012241965073)), ((nat_lit 0), (nat_lit 590372390321948459282)), ((nat_lit 0), (nat_lit
  18523305271955030034)), ((nat_lit 0), (nat_lit 75576387049951276896272)), ((nat_lit 0), (nat_lit
  4740889806906598690833)), ((nat_lit 0), (nat_lit 313671229216305185042)), ((nat_lit 0), (nat_lit
  36970068110661910802)), ((nat_lit 0), (nat_lit 1229482698273263634)), ((nat_lit 0), (nat_lit
  75559093227377595129872)), ((nat_lit 0), (nat_lit 4723595984332916924433)), ((nat_lit 0),
  (nat_lit 296377406642623418642)), ((nat_lit 0), (nat_lit 19676245536980144402)), ((nat_lit 0),
  (nat_lit 2382422963298378002)), ((nat_lit 0), (nat_lit 295296542667898421282)), ((nat_lit 0),
  (nat_lit 18595381562255147042)), ((nat_lit 0), (nat_lit 1301558988573380642)), ((nat_lit 0),
  (nat_lit 75853020656031465742352)), ((nat_lit 0), (nat_lit 5017523412986787536913)), ((nat_lit
  0), (nat_lit 75576319494925822468112)), ((nat_lit 0), (nat_lit 4740822251881144262673)),
  ((nat_lit 0), (nat_lit 75559025672352140701712)), ((nat_lit 0), (nat_lit
  4723528429307462496273)), ((nat_lit 0), (nat_lit 296309851617168990482)), ((nat_lit 0), (nat_lit
  19608690511525716242)), ((nat_lit 0), (nat_lit 295228987642443993122)), ((nat_lit 0), (nat_lit
  18527826536800718882)), ((nat_lit 0), (nat_lit 1234003963118952482)), ((nat_lit 268435456),
  (nat_lit 75853011632266772746496)), ((nat_lit 268435456), (nat_lit 5017514389222094541057)),
  ((nat_lit 268435456), (nat_lit 9739880890856738201856)), ((nat_lit 268435456), (nat_lit
  76148159556211122901504)), ((nat_lit 268435456), (nat_lit 5312662313166444696065)), ((nat_lit
  268435456), (nat_lit 75576310471161129472256)), ((nat_lit 268435456), (nat_lit
  4740813228116451266817)), ((nat_lit 268435456), (nat_lit 9463179729751094927616)), ((nat_lit
  268435456), (nat_lit 75871458395105479627264)), ((nat_lit 268435456), (nat_lit
  5035961152060801421825)), ((nat_lit 268435456), (nat_lit 75594757233999836353024)), ((nat_lit
  268435456), (nat_lit 4759259990955158147585)), ((nat_lit 268435456), (nat_lit
  75559016648587447705856)), ((nat_lit 268435456), (nat_lit 4723519405542769500417)), ((nat_lit
  268435456), (nat_lit 9445885907177413161216)), ((nat_lit 268435456), (nat_lit
  296300827852475994626)), ((nat_lit 268435456), (nat_lit 75854164572531797860864)), ((nat_lit
  268435456), (nat_lit 5018667329487119655425)), ((nat_lit 268435456), (nat_lit
  591448751796826149634)), ((nat_lit 268435456), (nat_lit 19599666746832720386)), ((nat_lit
  268435456), (nat_lit 75577463411426154586624)), ((nat_lit 268435456), (nat_lit
  4741966168381476381185)), ((nat_lit 268435456), (nat_lit 314747590691182875394)), ((nat_lit
  268435456), (nat_lit 38046429585539601154)), ((nat_lit 268435456), (nat_lit
  75560169588852472820224)), ((nat_lit 268435456), (nat_lit 4724672345807794614785)), ((nat_lit
  268435456), (nat_lit 297453768117501108994)), ((nat_lit 268435456), (nat_lit
  20752607011857834754)), ((nat_lit 268435456), (nat_lit 75557935784612722708496)), ((nat_lit
  268435456), (nat_lit 4722438541568044503057)), ((nat_lit 268435456), (nat_lit
  9444805043202688163856)), ((nat_lit 268435456), (nat_lit 295219963877750997266)), ((nat_lit
  268435456), (nat_lit 75853083708557072863504)), ((nat_lit 268435456), (nat_lit
  5017586465512394658065)), ((nat_lit 268435456), (nat_lit 590367887822101152274)), ((nat_lit
  268435456), (nat_lit 18518802772107723026)), ((nat_lit 268435456), (nat_lit
  75576382547451429589264)), ((nat_lit 268435456), (nat_lit 4740885304406751383825)), ((nat_lit
  268435456), (nat_lit 313666726716457878034)), ((nat_lit 268435456), (nat_lit
  36965565610814603794)), ((nat_lit 268435456), (nat_lit 1224980198425956626)), ((nat_lit
  268435456), (nat_lit 75559088724877747822864)), ((nat_lit 268435456), (nat_lit
  4723591481833069617425)), ((nat_lit 268435456), (nat_lit 296372904142776111634)), ((nat_lit
  268435456), (nat_lit 19671743037132837394)), ((nat_lit 268435456), (nat_lit
  2377920463451070994)), ((nat_lit 268435456), (nat_lit 75558007860903022825504)), ((nat_lit
  268435456), (nat_lit 4722510617858344620065)), ((nat_lit 268435456), (nat_lit
  295292040168051114274)), ((nat_lit 268435456), (nat_lit 18590879062407840034)), ((nat_lit
  268435456), (nat_lit 1297056488726073634)), ((nat_lit 268435456), (nat_lit
  75557868229587268280336)), ((nat_lit 268435456), (nat_lit 4722370986542590074897)), ((nat_lit
  268435456), (nat_lit 9444737488177233735696)), ((nat_lit 268435456), (nat_lit
  75853016153531618435344)), ((nat_lit 268435456), (nat_lit 5017518910486940229905)), ((nat_lit
  268435456), (nat_lit 75576314992425975161104)), ((nat_lit 268435456), (nat_lit
  4740817749381296955665)), ((nat_lit 268435456), (nat_lit 1157425172971528466)), ((nat_lit
  268435456), (nat_lit 75559021169852293394704)), ((nat_lit 268435456), (nat_lit
  4723523926807615189265)), ((nat_lit 268435456), (nat_lit 296305349117321683474)), ((nat_lit
  268435456), (nat_lit 19604188011678409234)), ((nat_lit 268435456), (nat_lit
  2310365437996642834)), ((nat_lit 268435456), (nat_lit 76561198246531106)), ((nat_lit 268435456),
  (nat_lit 75557940305877568397344)), ((nat_lit 268435456), (nat_lit 4722443062832890191905)),
  ((nat_lit 268435456), (nat_lit 295224485142596686114)), ((nat_lit 268435456), (nat_lit
  18523324036953411874)), ((nat_lit 268435456), (nat_lit 1229501463271645474)), ((nat_lit
  268435456), (nat_lit 148637488546648114)), ((nat_lit 268435456), (nat_lit
  75557872750852113969184)), ((nat_lit 268435456), (nat_lit 4722375507807435763745)), ((nat_lit
  268435456), (nat_lit 1161946437817217314)), ((nat_lit 268435456), (nat_lit 81082463092219954)),
  ((nat_lit 536870912), (nat_lit 75557863727087420973328)), ((nat_lit 536870912), (nat_lit
  4722366484042742767889)), ((nat_lit 536870912), (nat_lit 9444732985677386428688)), ((nat_lit
  536870912), (nat_lit 75853011651031771128336)), ((nat_lit 536870912), (nat_lit
  5017514407987092922897)), ((nat_lit 536870912), (nat_lit 1152922673124221458)), ((nat_lit
  536870912), (nat_lit 4723519424307767882257)), ((nat_lit 536870912), (nat_lit
  296300846617474376466)), ((nat_lit 536870912), (nat_lit 2305862938149335826)), ((nat_lit
  536870912), (nat_lit 72058698399224098)), ((nat_lit 536870912), (nat_lit
  4722438560333042884897)), ((nat_lit 536870912), (nat_lit 295219982642749379106)), ((nat_lit
  536870912), (nat_lit 1224998963424338466)), ((nat_lit 536870912), (nat_lit 144134988699341106))]
/-- The packed raises of the exponents of numerators. -/
def Et74 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 75853011632266772746496)), ((nat_lit
  268435456), (nat_lit
  5017514389222094541057)), ((nat_lit 268435456), (nat_lit 9739880890856738201856)), ((nat_lit
  268435456), (nat_lit 76148159556211122901504)), ((nat_lit 268435456), (nat_lit
  5312662313166444696065)), ((nat_lit 268435456), (nat_lit 75576310471161129472256)), ((nat_lit
  268435456), (nat_lit 4740813228116451266817)), ((nat_lit 268435456), (nat_lit
  9463179729751094927616)), ((nat_lit 268435456), (nat_lit 75871458395105479627264)), ((nat_lit
  268435456), (nat_lit 5035961152060801421825)), ((nat_lit 268435456), (nat_lit
  75594757233999836353024)), ((nat_lit 268435456), (nat_lit 4759259990955158147585)), ((nat_lit
  268435456), (nat_lit 75559016648587447705856)), ((nat_lit 268435456), (nat_lit
  4723519405542769500417)), ((nat_lit 268435456), (nat_lit 9445885907177413161216)), ((nat_lit
  268435456), (nat_lit 296300827852475994626)), ((nat_lit 268435456), (nat_lit
  75854164572531797860864)), ((nat_lit 268435456), (nat_lit 5018667329487119655425)), ((nat_lit
  268435456), (nat_lit 591448751796826149634)), ((nat_lit 268435456), (nat_lit
  19599666746832720386)), ((nat_lit 268435456), (nat_lit 75577463411426154586624)), ((nat_lit
  268435456), (nat_lit 4741966168381476381185)), ((nat_lit 268435456), (nat_lit
  314747590691182875394)), ((nat_lit 268435456), (nat_lit 38046429585539601154)), ((nat_lit
  268435456), (nat_lit 75560169588852472820224)), ((nat_lit 268435456), (nat_lit
  4724672345807794614785)), ((nat_lit 268435456), (nat_lit 297453768117501108994)), ((nat_lit
  268435456), (nat_lit 20752607011857834754)), ((nat_lit 268435456), (nat_lit
  75557935784612722708496)), ((nat_lit 268435456), (nat_lit 4722438541568044503057)), ((nat_lit
  268435456), (nat_lit 9444805043202688163856)), ((nat_lit 268435456), (nat_lit
  295219963877750997266)), ((nat_lit 268435456), (nat_lit 75853083708557072863504)), ((nat_lit
  268435456), (nat_lit 5017586465512394658065)), ((nat_lit 268435456), (nat_lit
  590367887822101152274)), ((nat_lit 268435456), (nat_lit 18518802772107723026)), ((nat_lit
  268435456), (nat_lit 75576382547451429589264)), ((nat_lit 268435456), (nat_lit
  4740885304406751383825)), ((nat_lit 268435456), (nat_lit 313666726716457878034)), ((nat_lit
  268435456), (nat_lit 36965565610814603794)), ((nat_lit 268435456), (nat_lit
  1224980198425956626)), ((nat_lit 268435456), (nat_lit 75559088724877747822864)), ((nat_lit
  268435456), (nat_lit 4723591481833069617425)), ((nat_lit 268435456), (nat_lit
  296372904142776111634)), ((nat_lit 268435456), (nat_lit 19671743037132837394)), ((nat_lit
  268435456), (nat_lit 2377920463451070994)), ((nat_lit 268435456), (nat_lit
  75558007860903022825504)), ((nat_lit 268435456), (nat_lit 4722510617858344620065)), ((nat_lit
  268435456), (nat_lit 295292040168051114274)), ((nat_lit 268435456), (nat_lit
  18590879062407840034)), ((nat_lit 268435456), (nat_lit 1297056488726073634)), ((nat_lit
  268435456), (nat_lit 75557868229587268280336)), ((nat_lit 268435456), (nat_lit
  4722370986542590074897)), ((nat_lit 268435456), (nat_lit 9444737488177233735696)), ((nat_lit
  268435456), (nat_lit 75853016153531618435344)), ((nat_lit 268435456), (nat_lit
  5017518910486940229905)), ((nat_lit 268435456), (nat_lit 75576314992425975161104)), ((nat_lit
  268435456), (nat_lit 4740817749381296955665)), ((nat_lit 268435456), (nat_lit
  1157425172971528466)), ((nat_lit 268435456), (nat_lit 75559021169852293394704)), ((nat_lit
  268435456), (nat_lit 4723523926807615189265)), ((nat_lit 268435456), (nat_lit
  296305349117321683474)), ((nat_lit 268435456), (nat_lit 19604188011678409234)), ((nat_lit
  268435456), (nat_lit 2310365437996642834)), ((nat_lit 268435456), (nat_lit 76561198246531106)),
  ((nat_lit 268435456), (nat_lit 75557940305877568397344)), ((nat_lit 268435456), (nat_lit
  4722443062832890191905)), ((nat_lit 268435456), (nat_lit 295224485142596686114)), ((nat_lit
  268435456), (nat_lit 18523324036953411874)), ((nat_lit 268435456), (nat_lit
  1229501463271645474)), ((nat_lit 268435456), (nat_lit 148637488546648114)), ((nat_lit
  268435456), (nat_lit 75557872750852113969184)), ((nat_lit 268435456), (nat_lit
  4722375507807435763745)), ((nat_lit 268435456), (nat_lit 1161946437817217314)), ((nat_lit
  268435456), (nat_lit 81082463092219954)), ((nat_lit 536870912), (nat_lit
  75557863727087420973328)), ((nat_lit 536870912), (nat_lit 4722366484042742767889)), ((nat_lit
  536870912), (nat_lit 9444732985677386428688)), ((nat_lit 536870912), (nat_lit
  75853011651031771128336)), ((nat_lit 536870912), (nat_lit 5017514407987092922897)), ((nat_lit
  536870912), (nat_lit 1152922673124221458)), ((nat_lit 536870912), (nat_lit
  4723519424307767882257)), ((nat_lit 536870912), (nat_lit 296300846617474376466)), ((nat_lit
  536870912), (nat_lit 2305862938149335826)), ((nat_lit 536870912), (nat_lit 72058698399224098)),
  ((nat_lit 536870912), (nat_lit 4722438560333042884897)), ((nat_lit 536870912), (nat_lit
  295219982642749379106)), ((nat_lit 536870912), (nat_lit 1224998963424338466)), ((nat_lit
  536870912), (nat_lit 144134988699341106))]
/-- The rows as pairs of natural numbers. -/
def V74 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
  (nat_lit 0)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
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
def C74 : Cols := ⟨[(nat_lit 1569275433846670190957619427149236072234672252303097987070), (nat_lit
  1532495540865888857030418374469777392702130309272961023), (nat_lit
  1496577676626843260311920588169682894391861522202624), (nat_lit
  1461501637329574989551004300925365283842530738176), (nat_lit
  1427247691378031228376544070968729472280297472), (nat_lit
  1393795246979510027874151037129929103770624), (nat_lit
  1359801537763422720653760797600536069120), (nat_lit 5313015222716262802478242444902136834),
  (nat_lit 1299343104384081987197147859125248)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  75557863744679321866238), (nat_lit 4722366501634643660799), (nat_lit 295147923944350155008),
  (nat_lit 18446762838706880768), (nat_lit 1152940265025114368), (nat_lit 72076290300117008),
  (nat_lit 4521264845688848), (nat_lit 0), (nat_lit 18764998381840)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 55121897656590),
  (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
