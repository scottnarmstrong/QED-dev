/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 78 to 78 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 78: 7 lines -/

/-- The exponents of the class 78. -/
noncomputable def A78 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit
  65824), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 73984), (nat_lit 131329),
  (nat_lit 131344), (nat_lit 135424), (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688),
  (nat_lit 1052689), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944),
  (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114114),
  (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369),
  (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464),
  (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744),
  (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704),
  (nat_lit 2162944), (nat_lit 2166784), (nat_lit 16777473), (nat_lit 16777474), (nat_lit
  16777488), (nat_lit 16777489), (nat_lit 16777504), (nat_lit 16781313), (nat_lit 16781314),
  (nat_lit 16781328), (nat_lit 16781329), (nat_lit 16781344), (nat_lit 16781568), (nat_lit
  16781569), (nat_lit 16781584), (nat_lit 16785409), (nat_lit 16785424), (nat_lit 16785664),
  (nat_lit 16842753), (nat_lit 16842754), (nat_lit 16842768), (nat_lit 16842769), (nat_lit
  16842784), (nat_lit 16846848), (nat_lit 16846849), (nat_lit 16846864), (nat_lit 16850944),
  (nat_lit 16908289), (nat_lit 16908304), (nat_lit 16912384), (nat_lit 17825793), (nat_lit
  17825794), (nat_lit 17825808), (nat_lit 17825809), (nat_lit 17825824), (nat_lit 17826048),
  (nat_lit 17826049), (nat_lit 17826064), (nat_lit 17829889), (nat_lit 17829904), (nat_lit
  17830144), (nat_lit 17891328), (nat_lit 17891329), (nat_lit 17891344), (nat_lit 17895424),
  (nat_lit 17956864), (nat_lit 18874369), (nat_lit 18874384), (nat_lit 18874624), (nat_lit
  18939904)].map (digsK 7)
/-- The exponents of the class 78 with the total power of the variables off the face, packed. -/
def tE78 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 8449) (nat_lit 0)
  .leaf)) (nat_lit 8464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf)) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit 0)
  .leaf))) (nat_lit 69889) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 69904) (nat_lit
  0) .leaf) (nat_lit 73984) (nat_lit 0) (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf)) (nat_lit
  131344) (nat_lit 0) (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1052673)
  (nat_lit 0) .leaf)) (nat_lit 1052674) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) (.node .leaf (nat_lit 1052704) (nat_lit 0)
  .leaf)) (nat_lit 1052928) (nat_lit 0) (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf)
  (nat_lit 1052944) (nat_lit 0) .leaf)))) (nat_lit 1056769) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node
  .leaf (nat_lit 1114113) (nat_lit 0) .leaf)) (nat_lit 1114114) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit 0) .leaf)) (nat_lit 1114144)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf)) (nat_lit 1118208) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf)))
  (nat_lit 1118464) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1122304) (nat_lit 0)
  .leaf) (nat_lit 1179649) (nat_lit 0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)) (nat_lit
  1179904) (nat_lit 0) (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2101249)
  (nat_lit 0) .leaf)) (nat_lit 2101264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101504)
  (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node
  (.node .leaf (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) .leaf)))))
  (nat_lit 16777473) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  16777474) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit 0) (.node .leaf (nat_lit 16777489)
  (nat_lit 0) .leaf)) (nat_lit 16777504) (nat_lit 0) (.node (.node .leaf (nat_lit 16781313)
  (nat_lit 0) .leaf) (nat_lit 16781314) (nat_lit 0) .leaf)) (nat_lit 16781328) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16781329) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node
  .leaf (nat_lit 16781568) (nat_lit 0) .leaf)) (nat_lit 16781569) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) .leaf))) (nat_lit 16785424)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit
  16842753) (nat_lit 0) (.node .leaf (nat_lit 16842754) (nat_lit 0) .leaf)) (nat_lit 16842768)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit 16842784)
  (nat_lit 0) .leaf)) (nat_lit 16846848) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16846849)
  (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) .leaf))))
  (nat_lit 16912384) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 17825793)
  (nat_lit 0) .leaf) (nat_lit 17825794) (nat_lit 0) (.node .leaf (nat_lit 17825808) (nat_lit 0)
  .leaf)) (nat_lit 17825809) (nat_lit 0) (.node (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf)
  (nat_lit 17826048) (nat_lit 0) .leaf)) (nat_lit 17826049) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit
  17829904) (nat_lit 0) .leaf)) (nat_lit 17830144) (nat_lit 0) (.node (.node .leaf (nat_lit
  17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0) .leaf))) (nat_lit 17891344) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864)
  (nat_lit 0) (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf)) (nat_lit 18874384) (nat_lit 0)
  (.node (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) .leaf))
  (nat_lit 268435713) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268435714) (nat_lit 0)
  .leaf) (nat_lit 268435728) (nat_lit 0) .leaf) (nat_lit 268435729) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268435744) (nat_lit 0) .leaf) (nat_lit 268439553) (nat_lit 0) .leaf))))))
  (nat_lit 268439554) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  268439568) (nat_lit 0) .leaf) (nat_lit 268439569) (nat_lit 0) (.node .leaf (nat_lit 268439584)
  (nat_lit 0) .leaf)) (nat_lit 268439808) (nat_lit 0) (.node (.node .leaf (nat_lit 268439809)
  (nat_lit 0) .leaf) (nat_lit 268439824) (nat_lit 0) .leaf)) (nat_lit 268443649) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 268443664) (nat_lit 0) .leaf) (nat_lit 268443904) (nat_lit
  0) (.node .leaf (nat_lit 268500993) (nat_lit 0) .leaf)) (nat_lit 268500994) (nat_lit 0) (.node
  (.node .leaf (nat_lit 268501008) (nat_lit 0) .leaf) (nat_lit 268501009) (nat_lit 0) .leaf)))
  (nat_lit 268501024) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 268501248) (nat_lit
  0) .leaf) (nat_lit 268501249) (nat_lit 0) (.node .leaf (nat_lit 268501264) (nat_lit 0) .leaf))
  (nat_lit 268505088) (nat_lit 0) (.node (.node .leaf (nat_lit 268505089) (nat_lit 0) .leaf)
  (nat_lit 268505104) (nat_lit 0) .leaf)) (nat_lit 268505344) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 268509184) (nat_lit 0) .leaf) (nat_lit 268566529) (nat_lit 0) (.node .leaf
  (nat_lit 268566544) (nat_lit 0) .leaf)) (nat_lit 268566784) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268570624) (nat_lit 0) .leaf) (nat_lit 269484033) (nat_lit 0) .leaf)))) (nat_lit
  269484034) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 269484048) (nat_lit 0)
  .leaf) (nat_lit 269484049) (nat_lit 0) (.node .leaf (nat_lit 269484064) (nat_lit 0) .leaf))
  (nat_lit 269484288) (nat_lit 0) (.node (.node .leaf (nat_lit 269484289) (nat_lit 0) .leaf)
  (nat_lit 269484304) (nat_lit 0) .leaf)) (nat_lit 269488128) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 269488129) (nat_lit 0) .leaf) (nat_lit 269488144) (nat_lit 0) (.node .leaf
  (nat_lit 269488384) (nat_lit 0) .leaf)) (nat_lit 269492224) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269549568) (nat_lit 0) .leaf) (nat_lit 269549569) (nat_lit 0) .leaf))) (nat_lit
  269549584) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 269549824) (nat_lit 0) .leaf)
  (nat_lit 269553664) (nat_lit 0) (.node .leaf (nat_lit 269615104) (nat_lit 0) .leaf)) (nat_lit
  270532609) (nat_lit 0) (.node (.node .leaf (nat_lit 270532624) (nat_lit 0) .leaf) (nat_lit
  270532864) (nat_lit 0) .leaf)) (nat_lit 270536704) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 270598144) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) .leaf) (nat_lit
  285212674) (nat_lit 0) (.node (.node .leaf (nat_lit 285212688) (nat_lit 0) .leaf) (nat_lit
  285212689) (nat_lit 0) .leaf))))) (nat_lit 285212704) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 285212928) (nat_lit 0) .leaf) (nat_lit 285212929) (nat_lit 0)
  (.node .leaf (nat_lit 285216768) (nat_lit 0) .leaf)) (nat_lit 285216769) (nat_lit 0) (.node
  (.node .leaf (nat_lit 285216784) (nat_lit 0) .leaf) (nat_lit 285220864) (nat_lit 0) .leaf))
  (nat_lit 285278208) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285278209) (nat_lit 0)
  .leaf) (nat_lit 285278224) (nat_lit 0) (.node .leaf (nat_lit 285282304) (nat_lit 0) .leaf))
  (nat_lit 285343744) (nat_lit 0) (.node (.node .leaf (nat_lit 286261248) (nat_lit 0) .leaf)
  (nat_lit 286261249) (nat_lit 0) .leaf))) (nat_lit 286261264) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 286265344) (nat_lit 0) .leaf) (nat_lit 286326784) (nat_lit 0) (.node .leaf
  (nat_lit 287309824) (nat_lit 0) .leaf)) (nat_lit 536870913) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536870914) (nat_lit 0) .leaf) (nat_lit 536870928) (nat_lit 0) .leaf)) (nat_lit
  536870929) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 536870944) (nat_lit 0) .leaf)
  (nat_lit 536871168) (nat_lit 0) .leaf) (nat_lit 536871169) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536871184) (nat_lit 0) .leaf) (nat_lit 536875008) (nat_lit 0) .leaf)))) (nat_lit
  536875009) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 536875024) (nat_lit 0)
  .leaf) (nat_lit 536875264) (nat_lit 0) (.node .leaf (nat_lit 536879104) (nat_lit 0) .leaf))
  (nat_lit 536936448) (nat_lit 0) (.node (.node .leaf (nat_lit 536936449) (nat_lit 0) .leaf)
  (nat_lit 536936464) (nat_lit 0) .leaf)) (nat_lit 536936704) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536940544) (nat_lit 0) .leaf) (nat_lit 537001984) (nat_lit 0) (.node .leaf
  (nat_lit 537919488) (nat_lit 0) .leaf)) (nat_lit 537919489) (nat_lit 0) (.node (.node .leaf
  (nat_lit 537919504) (nat_lit 0) .leaf) (nat_lit 537919744) (nat_lit 0) .leaf))) (nat_lit
  537923584) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 537985024) (nat_lit 0) .leaf)
  (nat_lit 538968064) (nat_lit 0) (.node .leaf (nat_lit 553648129) (nat_lit 0) .leaf)) (nat_lit
  553648144) (nat_lit 0) (.node (.node .leaf (nat_lit 553652224) (nat_lit 0) .leaf) (nat_lit
  554696704) (nat_lit 0) .leaf)) (nat_lit 805306369) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 805306384) (nat_lit 0) .leaf) (nat_lit 805306624) (nat_lit 0) .leaf) (nat_lit
  805310464) (nat_lit 0) (.node (.node .leaf (nat_lit 805371904) (nat_lit 0) .leaf) (nat_lit
  806354944) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E78 : List (List ℕ) := (keysK tE78).map (digsK 8)
/-- The rows of the class 78, with the losses. -/
def U78 : List (List ℤ) := [[0, 0, -2, 0, -1, 0, -2, 4], [0, 0, -1, 0, 0, 0, 0, 1], [0, 0, 0, 0,
  0, 0, -1, 1], [0, 0, 0, 1,
  1, 0, 1, -1, 1], [0, 0, 1, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 1,
  0, -1, 1], [1, 1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, 1, -1,
  1], [1, 1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 1, 1, -3, 1],
  [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0,
  0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 78. -/
def S78 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 3, 1], [0, 0, 1, 0,
  0, 3, 0, 1], [0, 0, 1, 0, 3, 0, 0, 1], [0, 0, 1, 3, 0, 0, 0, 1], [0, 3, 1, 0, 0, 0, 0, 1], [3,
  0, 1, 0, 0, 0, 0, 1]]), ([0, 0, 1, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0,
  0, 1, 0, 1], [0, 0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 0, 3, 1, 0, 1], [0, 0, 0, 3, 0, 0, 1, 1], [0,
  0, 0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 0, 1], [3, 0, 0, 0, 0, 0, 1,
  1], [3, 0, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 0, 0, -1, 1], [[0, 0, 0, 0, 0, 3, 1, 1], [0, 0, 1,
  0, 0, 0, 1, 1], [0, 0, 1, 0, 0, 2, 1, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0, 1, 2, 0, 0, 1, 1],
  [0, 2, 1, 0, 0, 0, 1, 1], [2, 0, 1, 0, 0, 0, 1, 1]]), ([1, 1, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 0,
  1, 0, 1, 0, 1], [0, 0, 0, 1, 0, 3, 0, 1], [0, 0, 0, 1, 2, 1, 0, 1], [0, 1, 0, 0, 0, 1, 0, 1],
  [0, 1, 0, 0, 0, 3, 0, 1], [0, 1, 0, 0, 2, 1, 0, 1], [1, 0, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 3,
  0, 1], [1, 0, 0, 0, 2, 1, 0, 1]]), ([0, 0, -2, 0, -1, 0, -2, 4], [[0, 0, 0, 0, 2, 0, 1, 1], [0,
  0, 0, 0, 2, 1, 1, 1], [0, 0, 0, 1, 2, 0, 1, 1], [0, 0, 0, 1, 8, 1, 2, 3], [0, 0, 1, 0, 2, 0, 0,
  1], [0, 0, 1, 0, 2, 1, 0, 1], [0, 0, 1, 1, 2, 0, 0, 1], [0, 0, 2, 1, 8, 1, 0, 3], [0, 1, 0, 0,
  2, 0, 1, 1], [0, 1, 0, 0, 8, 1, 2, 3], [0, 1, 1, 0, 2, 0, 0, 1], [0, 1, 2, 0, 8, 1, 0, 3], [1,
  0, 0, 0, 2, 0, 1, 1], [1, 0, 0, 0, 8, 1, 2, 3], [1, 0, 1, 0, 2, 0, 0, 1], [1, 0, 2, 0, 8, 1, 0,
  3]]), ([1, 1, 1, 0, 1, 0, 0, -1, 1], [[0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 1, 2, 1, 1], [0, 0,
  0, 1, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 0, 1], [0, 0, 0, 2, 1, 0, 1, 1], [0, 0, 0, 2, 1, 1, 0, 1],
  [0, 1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 2, 1, 1], [0, 1, 0, 2, 0, 0, 1, 1], [0, 1, 0, 2, 0, 1,
  0, 1], [1, 0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 2, 1, 1], [1, 0, 0, 2, 0, 0, 1, 1], [1, 0, 0,
  2, 0, 1, 0, 1]]), ([1, 1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 0, 1, 0, 1], [0, 0, 1, 0, 1, 0,
  0, 1], [0, 0, 1, 2, 0, 1, 0, 1], [0, 0, 1, 2, 1, 0, 0, 1], [0, 1, 1, 0, 0, 0, 0, 1], [0, 1, 1,
  2, 0, 0, 0, 1], [1, 0, 1, 0, 0, 0, 0, 1], [1, 0, 1, 2, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, 1, -2,
  1], [[0, 0, 1, 0, 1, 2, 0, 1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1, 0, 2, 0, 1], [0, 1, 0, 0,
  1, 1, 0, 1], [0, 1, 0, 0, 1, 2, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1], [0,
  1, 1, 0, 0, 2, 0, 1], [0, 2, 0, 0, 0, 1, 0, 1], [0, 2, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 1, 1, 0,
  1], [1, 0, 0, 0, 1, 2, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 0, 1, 0, 2, 0, 1], [1, 0, 1, 0,
  0, 2, 0, 1], [2, 0, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 1, 1, -3,
  1], [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0,
  1, 1, 0, 1], [0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0, 1], [0, 1, 0, 0, 0, 1, 1, 1], [0,
  1, 0, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1, 1, 0, 0, 0,
  1], [0, 2, 0, 0, 0, 0, 1, 1], [0, 2, 1, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1,
  0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 1, 0, 0, 0, 1], [2,
  0, 0, 0, 0, 0, 1, 1], [2, 0, 1, 0, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 1, 0,
  2, 1, 2, 2], [0, 0, 1, 1, 2, 0, 2, 2], [0, 0, 2, 0, 2, 1, 1, 2], [0, 0, 2, 1, 2, 0, 1, 2], [0,
  1, 0, 0, 1, 0, 1, 1], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 0, 2, 0, 2, 2], [0, 1, 2, 0, 2, 0, 1,
  2], [1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 0, 2, 2], [1, 0, 2, 0,
  2, 0, 1, 2]]), ([1, 1, 0, 1, 0, 1, 0, -1, 1], []), ([0, 0, 0, 1, 1, 0, 1, -1, 1], [[0, 2, 0, 0,
  1, 1, 0, 1], [0, 2, 0, 1, 0, 1, 0, 1], [0, 2, 1, 0, 1, 0, 0, 1], [0, 2, 1, 1, 0, 0, 0, 1], [2,
  0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 1, 0, 1, 0, 1], [2, 0, 1, 0, 1, 0, 0, 1], [2, 0, 1, 1, 0, 0, 0,
  1]]), ([0, 0, 1, 1, 1, 1, 1, -2, 1], [[0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 0, 1, 0, 1, 1], [0, 2,
  0, 1, 0, 0, 1, 1], [2, 0, 0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 0, 1, 1], [2, 0, 0, 1, 0, 0, 1,
  1]])]
theorem ok78 : FacetFamily.Ok 7 (A78.map fun a => (a, 1)) U78 ![50, 50, 44, 64, 62, 66, 48] 102 4
  S78 :=
  by decide +kernel
/-- The facet family of the class 78. -/
noncomputable def F78 : FacetFamily 7 := FacetFamily.ofCheck (A78.map fun a => (a, 1)) U78 _ _ 4
  S78 ok78
/-- The packed raises of the exponents. -/
def As78 : List ℕ := [(nat_lit 1213943334021507594584322), (nat_lit 2422869153936376743330050),
  (nat_lit
  80575378132792743297282), (nat_lit 1289501198047661892043010), (nat_lit
  156133242158947040755970), (nat_lit 1214238482226922359099650), (nat_lit
  80870526338207507812610), (nat_lit 1213666632859238266831105), (nat_lit
  2422592452774107415576833), (nat_lit 80298676970523415544065), (nat_lit
  1289224496885392564289793), (nat_lit 155856540996677713002753), (nat_lit
  5035961149783882600705), (nat_lit 1213961781064653031346433), (nat_lit 80593825175938180059393),
  (nat_lit 5331109355198647116033), (nat_lit 1213685079902383703593216), (nat_lit
  80317124013668852306176), (nat_lit 5054408192929319362816), (nat_lit 1209222120442481399038228),
  (nat_lit 2418147940357350547783956), (nat_lit 75854164553766547751188), (nat_lit
  1284779984468635696496916), (nat_lit 151412028579920845209876), (nat_lit
  5018667310721853882626), (nat_lit 1213944487225591002628354), (nat_lit 80576531336876151341314),
  (nat_lit 1209517268647896163553556), (nat_lit 76149312759181312266516), (nat_lit
  5313815516136618397954), (nat_lit 1208945419280212071285011), (nat_lit
  2417871239195081220030739), (nat_lit 75577463391497219997971), (nat_lit
  1284503283306366368743699), (nat_lit 151135327417651517456659), (nat_lit
  4741966148452526129409), (nat_lit 1213667786063321674875137), (nat_lit 80299830174606823588097),
  (nat_lit 314747570757687054611), (nat_lit 1209240567485626835800339), (nat_lit
  75872611596911984513299), (nat_lit 5037114353867290644737), (nat_lit 609895776172451569939),
  (nat_lit 1208963866323357508047122), (nat_lit 75595910434642656760082), (nat_lit
  4760413191597962891520), (nat_lit 333194613903123816722), (nat_lit 1209223273646564807082260),
  (nat_lit 75855317757849955795220), (nat_lit 5019820514805261926658), (nat_lit
  1208946572484295479329043), (nat_lit 75578616595580628042003), (nat_lit 4743119352535934173441),
  (nat_lit 315900774841095098643), (nat_lit 1213648258173926557941760), (nat_lit
  2422574078088795706687488), (nat_lit 80280302285211706654720), (nat_lit
  1289206122200080855400448), (nat_lit 155838166311366004113408), (nat_lit
  1209221039596231718866962), (nat_lit 2418146859511100867612690), (nat_lit
  75853083707516867579922), (nat_lit 1284778903622386016325650), (nat_lit
  151410947733671165038610), (nat_lit 5017586464472173711360), (nat_lit
  1213943406379341322457088), (nat_lit 80575450490626471170048), (nat_lit
  1209516187801646483382290), (nat_lit 76148231912931632095250), (nat_lit 5312734669886938226688),
  (nat_lit 1208944338433962391113745), (nat_lit 2417870158348831539859473), (nat_lit
  75576382545247539826705), (nat_lit 1284502202460116688572433), (nat_lit
  151134246571401837285393), (nat_lit 313666724508006883345), (nat_lit 1209239486639377155629073),
  (nat_lit 75871530750662304342033), (nat_lit 608814929922771398673), (nat_lit
  1208962785477107827875856), (nat_lit 75594829588392976588816), (nat_lit 332113767653443645456),
  (nat_lit 1208927044594900362395666), (nat_lit 2417852864509769511141394), (nat_lit
  75559088706185511108626), (nat_lit 1284484908621054659854354), (nat_lit
  151116952732339808567314), (nat_lit 4723591463140817240064), (nat_lit
  1213649411378009965985792), (nat_lit 80281455489295114698752), (nat_lit
  1209222192800315126910994), (nat_lit 75854236911600275623954), (nat_lit 5018739668555581755392),
  (nat_lit 19671723176650412049), (nat_lit 1208945491638045799157777), (nat_lit
  75577535749330947870737), (nat_lit 314819928591414927377), (nat_lit 38118766322087174160),
  (nat_lit 1208928197798983770439698), (nat_lit 75560241910268919152658), (nat_lit
  4724744667224225284096), (nat_lit 20824927260058456081)]
/-- The packed raises of all exponents. -/
def Es78 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1213943334021507594584322)), ((nat_lit 0),
  (nat_lit
  2422869153936376743330050)), ((nat_lit 0), (nat_lit 80575378132792743297282)), ((nat_lit 0),
  (nat_lit 1289501198047661892043010)), ((nat_lit 0), (nat_lit 156133242158947040755970)),
  ((nat_lit 0), (nat_lit 1214238482226922359099650)), ((nat_lit 0), (nat_lit
  80870526338207507812610)), ((nat_lit 0), (nat_lit 1213666632859238266831105)), ((nat_lit 0),
  (nat_lit 2422592452774107415576833)), ((nat_lit 0), (nat_lit 80298676970523415544065)),
  ((nat_lit 0), (nat_lit 1289224496885392564289793)), ((nat_lit 0), (nat_lit
  155856540996677713002753)), ((nat_lit 0), (nat_lit 5035961149783882600705)), ((nat_lit 0),
  (nat_lit 1213961781064653031346433)), ((nat_lit 0), (nat_lit 80593825175938180059393)),
  ((nat_lit 0), (nat_lit 5331109355198647116033)), ((nat_lit 0), (nat_lit
  1213685079902383703593216)), ((nat_lit 0), (nat_lit 80317124013668852306176)), ((nat_lit 0),
  (nat_lit 5054408192929319362816)), ((nat_lit 0), (nat_lit 1209222120442481399038228)), ((nat_lit
  0), (nat_lit 2418147940357350547783956)), ((nat_lit 0), (nat_lit 75854164553766547751188)),
  ((nat_lit 0), (nat_lit 1284779984468635696496916)), ((nat_lit 0), (nat_lit
  151412028579920845209876)), ((nat_lit 0), (nat_lit 5018667310721853882626)), ((nat_lit 0),
  (nat_lit 1213944487225591002628354)), ((nat_lit 0), (nat_lit 80576531336876151341314)),
  ((nat_lit 0), (nat_lit 1209517268647896163553556)), ((nat_lit 0), (nat_lit
  76149312759181312266516)), ((nat_lit 0), (nat_lit 5313815516136618397954)), ((nat_lit 0),
  (nat_lit 1208945419280212071285011)), ((nat_lit 0), (nat_lit 2417871239195081220030739)),
  ((nat_lit 0), (nat_lit 75577463391497219997971)), ((nat_lit 0), (nat_lit
  1284503283306366368743699)), ((nat_lit 0), (nat_lit 151135327417651517456659)), ((nat_lit 0),
  (nat_lit 4741966148452526129409)), ((nat_lit 0), (nat_lit 1213667786063321674875137)), ((nat_lit
  0), (nat_lit 80299830174606823588097)), ((nat_lit 0), (nat_lit 314747570757687054611)),
  ((nat_lit 0), (nat_lit 1209240567485626835800339)), ((nat_lit 0), (nat_lit
  75872611596911984513299)), ((nat_lit 0), (nat_lit 5037114353867290644737)), ((nat_lit 0),
  (nat_lit 609895776172451569939)), ((nat_lit 0), (nat_lit 1208963866323357508047122)), ((nat_lit
  0), (nat_lit 75595910434642656760082)), ((nat_lit 0), (nat_lit 4760413191597962891520)),
  ((nat_lit 0), (nat_lit 333194613903123816722)), ((nat_lit 0), (nat_lit
  1209223273646564807082260)), ((nat_lit 0), (nat_lit 75855317757849955795220)), ((nat_lit 0),
  (nat_lit 5019820514805261926658)), ((nat_lit 0), (nat_lit 1208946572484295479329043)), ((nat_lit
  0), (nat_lit 75578616595580628042003)), ((nat_lit 0), (nat_lit 4743119352535934173441)),
  ((nat_lit 0), (nat_lit 315900774841095098643)), ((nat_lit 0), (nat_lit
  1213648258173926557941760)), ((nat_lit 0), (nat_lit 2422574078088795706687488)), ((nat_lit 0),
  (nat_lit 80280302285211706654720)), ((nat_lit 0), (nat_lit 1289206122200080855400448)),
  ((nat_lit 0), (nat_lit 155838166311366004113408)), ((nat_lit 0), (nat_lit
  1209221039596231718866962)), ((nat_lit 0), (nat_lit 2418146859511100867612690)), ((nat_lit 0),
  (nat_lit 75853083707516867579922)), ((nat_lit 0), (nat_lit 1284778903622386016325650)),
  ((nat_lit 0), (nat_lit 151410947733671165038610)), ((nat_lit 0), (nat_lit
  5017586464472173711360)), ((nat_lit 0), (nat_lit 1213943406379341322457088)), ((nat_lit 0),
  (nat_lit 80575450490626471170048)), ((nat_lit 0), (nat_lit 1209516187801646483382290)),
  ((nat_lit 0), (nat_lit 76148231912931632095250)), ((nat_lit 0), (nat_lit
  5312734669886938226688)), ((nat_lit 0), (nat_lit 1208944338433962391113745)), ((nat_lit 0),
  (nat_lit 2417870158348831539859473)), ((nat_lit 0), (nat_lit 75576382545247539826705)),
  ((nat_lit 0), (nat_lit 1284502202460116688572433)), ((nat_lit 0), (nat_lit
  151134246571401837285393)), ((nat_lit 0), (nat_lit 313666724508006883345)), ((nat_lit 0),
  (nat_lit 1209239486639377155629073)), ((nat_lit 0), (nat_lit 75871530750662304342033)),
  ((nat_lit 0), (nat_lit 608814929922771398673)), ((nat_lit 0), (nat_lit
  1208962785477107827875856)), ((nat_lit 0), (nat_lit 75594829588392976588816)), ((nat_lit 0),
  (nat_lit 332113767653443645456)), ((nat_lit 0), (nat_lit 1208927044594900362395666)), ((nat_lit
  0), (nat_lit 2417852864509769511141394)), ((nat_lit 0), (nat_lit 75559088706185511108626)),
  ((nat_lit 0), (nat_lit 1284484908621054659854354)), ((nat_lit 0), (nat_lit
  151116952732339808567314)), ((nat_lit 0), (nat_lit 4723591463140817240064)), ((nat_lit 0),
  (nat_lit 1213649411378009965985792)), ((nat_lit 0), (nat_lit 80281455489295114698752)),
  ((nat_lit 0), (nat_lit 1209222192800315126910994)), ((nat_lit 0), (nat_lit
  75854236911600275623954)), ((nat_lit 0), (nat_lit 5018739668555581755392)), ((nat_lit 0),
  (nat_lit 19671723176650412049)), ((nat_lit 0), (nat_lit 1208945491638045799157777)), ((nat_lit
  0), (nat_lit 75577535749330947870737)), ((nat_lit 0), (nat_lit 314819928591414927377)),
  ((nat_lit 0), (nat_lit 38118766322087174160)), ((nat_lit 0), (nat_lit
  1208928197798983770439698)), ((nat_lit 0), (nat_lit 75560241910268919152658)), ((nat_lit 0),
  (nat_lit 4724744667224225284096)), ((nat_lit 0), (nat_lit 20824927260058456081)), ((nat_lit
  268435456), (nat_lit 1213648186116332805226754)), ((nat_lit 268435456), (nat_lit
  2422574006031201953972482)), ((nat_lit 268435456), (nat_lit 80280230227617953939714)), ((nat_lit
  268435456), (nat_lit 1289206050142487102685442)), ((nat_lit 268435456), (nat_lit
  155838094253772251398402)), ((nat_lit 268435456), (nat_lit 1209220967538637966151956)),
  ((nat_lit 268435456), (nat_lit 2418146787453507114897684)), ((nat_lit 268435456), (nat_lit
  75853011649923114864916)), ((nat_lit 268435456), (nat_lit 1284778831564792263610644)), ((nat_lit
  268435456), (nat_lit 151410875676077412323604)), ((nat_lit 268435456), (nat_lit
  5017514406878420996354)), ((nat_lit 268435456), (nat_lit 1213943334321747569742082)), ((nat_lit
  268435456), (nat_lit 80575378433032718455042)), ((nat_lit 268435456), (nat_lit
  1209516115744052730667284)), ((nat_lit 268435456), (nat_lit 76148159855337879380244)), ((nat_lit
  268435456), (nat_lit 5312662612293185511682)), ((nat_lit 268435456), (nat_lit
  1208944266376368638398739)), ((nat_lit 268435456), (nat_lit 2417870086291237787144467)),
  ((nat_lit 268435456), (nat_lit 75576310487653787111699)), ((nat_lit 268435456), (nat_lit
  1284502130402522935857427)), ((nat_lit 268435456), (nat_lit 151134174513808084570387)),
  ((nat_lit 268435456), (nat_lit 4740813244609093243137)), ((nat_lit 268435456), (nat_lit
  1213666633159478241988865)), ((nat_lit 268435456), (nat_lit 80298677270763390701825)), ((nat_lit
  268435456), (nat_lit 313594666914254168339)), ((nat_lit 268435456), (nat_lit
  1209239414581783402914067)), ((nat_lit 268435456), (nat_lit 75871458693068551627027)), ((nat_lit
  268435456), (nat_lit 5035961450023857758465)), ((nat_lit 268435456), (nat_lit
  608742872329018683667)), ((nat_lit 268435456), (nat_lit 1208962713419514075160850)), ((nat_lit
  268435456), (nat_lit 75594757530799223873810)), ((nat_lit 268435456), (nat_lit
  4759260287754530005248)), ((nat_lit 268435456), (nat_lit 332041710059690930450)), ((nat_lit
  268435456), (nat_lit 1208926972537306609680660)), ((nat_lit 268435456), (nat_lit
  2417852792452175758426388)), ((nat_lit 268435456), (nat_lit 75559016648591758393620)), ((nat_lit
  268435456), (nat_lit 1284484836563460907139348)), ((nat_lit 268435456), (nat_lit
  151116880674746055852308)), ((nat_lit 268435456), (nat_lit 4723519405547064525058)), ((nat_lit
  268435456), (nat_lit 1213649339320416213270786)), ((nat_lit 268435456), (nat_lit
  80281383431701361983746)), ((nat_lit 268435456), (nat_lit 296300827852225450260)), ((nat_lit
  268435456), (nat_lit 1209222120742721374195988)), ((nat_lit 268435456), (nat_lit
  75854164854006522908948)), ((nat_lit 268435456), (nat_lit 5018667610961829040386)), ((nat_lit
  268435456), (nat_lit 591449033266989965588)), ((nat_lit 268435456), (nat_lit
  19599665582897697043)), ((nat_lit 268435456), (nat_lit 1208945419580452046442771)), ((nat_lit
  268435456), (nat_lit 75577463691737195155731)), ((nat_lit 268435456), (nat_lit
  4741966448692501287169)), ((nat_lit 268435456), (nat_lit 314747870997662212371)), ((nat_lit
  268435456), (nat_lit 38046708728334459154)), ((nat_lit 268435456), (nat_lit
  1208928125741390017724692)), ((nat_lit 268435456), (nat_lit 75560169852675166437652)), ((nat_lit
  268435456), (nat_lit 4724672609630472569090)), ((nat_lit 268435456), (nat_lit
  297454031935633494292)), ((nat_lit 268435456), (nat_lit 20752869666305741075)), ((nat_lit
  268435456), (nat_lit 1208925891691056929509394)), ((nat_lit 268435456), (nat_lit
  2417851711605926078255122)), ((nat_lit 268435456), (nat_lit 75557935802342078222354)), ((nat_lit
  268435456), (nat_lit 1284483755717211226968082)), ((nat_lit 268435456), (nat_lit
  151115799828496375681042)), ((nat_lit 268435456), (nat_lit 4722438559297384353792)), ((nat_lit
  268435456), (nat_lit 1213648258474166533099520)), ((nat_lit 268435456), (nat_lit
  295219981602545278994)), ((nat_lit 268435456), (nat_lit 1209221039896471694024722)), ((nat_lit
  268435456), (nat_lit 75853084007756842737682)), ((nat_lit 268435456), (nat_lit
  590368187017309794322)), ((nat_lit 268435456), (nat_lit 18518819333217525777)), ((nat_lit
  268435456), (nat_lit 1208944338734202366271505)), ((nat_lit 268435456), (nat_lit
  75576382845487514984465)), ((nat_lit 268435456), (nat_lit 313667024747982041105)), ((nat_lit
  268435456), (nat_lit 36965862478654287888)), ((nat_lit 268435456), (nat_lit
  1224980271188807698)), ((nat_lit 268435456), (nat_lit 1208927044895140337553426)), ((nat_lit
  268435456), (nat_lit 75559089006425486266386)), ((nat_lit 268435456), (nat_lit
  296373185685953323026)), ((nat_lit 268435456), (nat_lit 19672023416625569809)), ((nat_lit
  268435456), (nat_lit 2378184354596851730)), ((nat_lit 536870912), (nat_lit
  1208925819633463176794388)), ((nat_lit 536870912), (nat_lit 2417851639548332325540116)),
  ((nat_lit 536870912), (nat_lit 75557863744748325507348)), ((nat_lit 536870912), (nat_lit
  1284483683659617474253076)), ((nat_lit 536870912), (nat_lit 151115727770902622966036)),
  ((nat_lit 536870912), (nat_lit 4722366501703631638786)), ((nat_lit 536870912), (nat_lit
  1213648186416572780384514)), ((nat_lit 536870912), (nat_lit 80280230527857929097474)), ((nat_lit
  536870912), (nat_lit 295147924008792563988)), ((nat_lit 536870912), (nat_lit
  1209220967838877941309716)), ((nat_lit 536870912), (nat_lit 75853011950163090022676)), ((nat_lit
  536870912), (nat_lit 5017514707118396154114)), ((nat_lit 536870912), (nat_lit
  590296129423557079316)), ((nat_lit 536870912), (nat_lit 18446761739464810771)), ((nat_lit
  536870912), (nat_lit 1208944266676608613556499)), ((nat_lit 536870912), (nat_lit
  75576310787893762269459)), ((nat_lit 536870912), (nat_lit 4740813544849068400897)), ((nat_lit
  536870912), (nat_lit 313594967154229326099)), ((nat_lit 536870912), (nat_lit
  36893804884901572882)), ((nat_lit 536870912), (nat_lit 1152922677436092692)), ((nat_lit
  536870912), (nat_lit 1208926972837546584838420)), ((nat_lit 536870912), (nat_lit
  75559016948831733551380)), ((nat_lit 536870912), (nat_lit 4723519705787039682818)), ((nat_lit
  536870912), (nat_lit 296301128092200608020)), ((nat_lit 536870912), (nat_lit
  19599965822872854803)), ((nat_lit 536870912), (nat_lit 2306126760844136724)), ((nat_lit
  536870912), (nat_lit 1208925891991296904667154)), ((nat_lit 536870912), (nat_lit
  75557936102582053380114)), ((nat_lit 536870912), (nat_lit 295220281842520436754)), ((nat_lit
  536870912), (nat_lit 1225280511163965458)), ((nat_lit 805306368), (nat_lit
  1208925819933703151952148)), ((nat_lit 805306368), (nat_lit 75557864044988300665108)), ((nat_lit
  805306368), (nat_lit 4722366801943606796546)), ((nat_lit 805306368), (nat_lit
  295148224248767721748)), ((nat_lit 805306368), (nat_lit 18447061979439968531)), ((nat_lit
  805306368), (nat_lit 1153222917411250452))]
/-- The packed raises of the exponents of numerators. -/
def Et78 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 1213648186116332805226754)), ((nat_lit
  268435456), (nat_lit
  2422574006031201953972482)), ((nat_lit 268435456), (nat_lit 80280230227617953939714)), ((nat_lit
  268435456), (nat_lit 1289206050142487102685442)), ((nat_lit 268435456), (nat_lit
  155838094253772251398402)), ((nat_lit 268435456), (nat_lit 1209220967538637966151956)),
  ((nat_lit 268435456), (nat_lit 2418146787453507114897684)), ((nat_lit 268435456), (nat_lit
  75853011649923114864916)), ((nat_lit 268435456), (nat_lit 1284778831564792263610644)), ((nat_lit
  268435456), (nat_lit 151410875676077412323604)), ((nat_lit 268435456), (nat_lit
  5017514406878420996354)), ((nat_lit 268435456), (nat_lit 1213943334321747569742082)), ((nat_lit
  268435456), (nat_lit 80575378433032718455042)), ((nat_lit 268435456), (nat_lit
  1209516115744052730667284)), ((nat_lit 268435456), (nat_lit 76148159855337879380244)), ((nat_lit
  268435456), (nat_lit 5312662612293185511682)), ((nat_lit 268435456), (nat_lit
  1208944266376368638398739)), ((nat_lit 268435456), (nat_lit 2417870086291237787144467)),
  ((nat_lit 268435456), (nat_lit 75576310487653787111699)), ((nat_lit 268435456), (nat_lit
  1284502130402522935857427)), ((nat_lit 268435456), (nat_lit 151134174513808084570387)),
  ((nat_lit 268435456), (nat_lit 4740813244609093243137)), ((nat_lit 268435456), (nat_lit
  1213666633159478241988865)), ((nat_lit 268435456), (nat_lit 80298677270763390701825)), ((nat_lit
  268435456), (nat_lit 313594666914254168339)), ((nat_lit 268435456), (nat_lit
  1209239414581783402914067)), ((nat_lit 268435456), (nat_lit 75871458693068551627027)), ((nat_lit
  268435456), (nat_lit 5035961450023857758465)), ((nat_lit 268435456), (nat_lit
  608742872329018683667)), ((nat_lit 268435456), (nat_lit 1208962713419514075160850)), ((nat_lit
  268435456), (nat_lit 75594757530799223873810)), ((nat_lit 268435456), (nat_lit
  4759260287754530005248)), ((nat_lit 268435456), (nat_lit 332041710059690930450)), ((nat_lit
  268435456), (nat_lit 1208926972537306609680660)), ((nat_lit 268435456), (nat_lit
  2417852792452175758426388)), ((nat_lit 268435456), (nat_lit 75559016648591758393620)), ((nat_lit
  268435456), (nat_lit 1284484836563460907139348)), ((nat_lit 268435456), (nat_lit
  151116880674746055852308)), ((nat_lit 268435456), (nat_lit 4723519405547064525058)), ((nat_lit
  268435456), (nat_lit 1213649339320416213270786)), ((nat_lit 268435456), (nat_lit
  80281383431701361983746)), ((nat_lit 268435456), (nat_lit 296300827852225450260)), ((nat_lit
  268435456), (nat_lit 1209222120742721374195988)), ((nat_lit 268435456), (nat_lit
  75854164854006522908948)), ((nat_lit 268435456), (nat_lit 5018667610961829040386)), ((nat_lit
  268435456), (nat_lit 591449033266989965588)), ((nat_lit 268435456), (nat_lit
  19599665582897697043)), ((nat_lit 268435456), (nat_lit 1208945419580452046442771)), ((nat_lit
  268435456), (nat_lit 75577463691737195155731)), ((nat_lit 268435456), (nat_lit
  4741966448692501287169)), ((nat_lit 268435456), (nat_lit 314747870997662212371)), ((nat_lit
  268435456), (nat_lit 38046708728334459154)), ((nat_lit 268435456), (nat_lit
  1208928125741390017724692)), ((nat_lit 268435456), (nat_lit 75560169852675166437652)), ((nat_lit
  268435456), (nat_lit 4724672609630472569090)), ((nat_lit 268435456), (nat_lit
  297454031935633494292)), ((nat_lit 268435456), (nat_lit 20752869666305741075)), ((nat_lit
  268435456), (nat_lit 1208925891691056929509394)), ((nat_lit 268435456), (nat_lit
  2417851711605926078255122)), ((nat_lit 268435456), (nat_lit 75557935802342078222354)), ((nat_lit
  268435456), (nat_lit 1284483755717211226968082)), ((nat_lit 268435456), (nat_lit
  151115799828496375681042)), ((nat_lit 268435456), (nat_lit 4722438559297384353792)), ((nat_lit
  268435456), (nat_lit 1213648258474166533099520)), ((nat_lit 268435456), (nat_lit
  295219981602545278994)), ((nat_lit 268435456), (nat_lit 1209221039896471694024722)), ((nat_lit
  268435456), (nat_lit 75853084007756842737682)), ((nat_lit 268435456), (nat_lit
  590368187017309794322)), ((nat_lit 268435456), (nat_lit 18518819333217525777)), ((nat_lit
  268435456), (nat_lit 1208944338734202366271505)), ((nat_lit 268435456), (nat_lit
  75576382845487514984465)), ((nat_lit 268435456), (nat_lit 313667024747982041105)), ((nat_lit
  268435456), (nat_lit 36965862478654287888)), ((nat_lit 268435456), (nat_lit
  1224980271188807698)), ((nat_lit 268435456), (nat_lit 1208927044895140337553426)), ((nat_lit
  268435456), (nat_lit 75559089006425486266386)), ((nat_lit 268435456), (nat_lit
  296373185685953323026)), ((nat_lit 268435456), (nat_lit 19672023416625569809)), ((nat_lit
  268435456), (nat_lit 2378184354596851730)), ((nat_lit 536870912), (nat_lit
  1208925819633463176794388)), ((nat_lit 536870912), (nat_lit 2417851639548332325540116)),
  ((nat_lit 536870912), (nat_lit 75557863744748325507348)), ((nat_lit 536870912), (nat_lit
  1284483683659617474253076)), ((nat_lit 536870912), (nat_lit 151115727770902622966036)),
  ((nat_lit 536870912), (nat_lit 4722366501703631638786)), ((nat_lit 536870912), (nat_lit
  1213648186416572780384514)), ((nat_lit 536870912), (nat_lit 80280230527857929097474)), ((nat_lit
  536870912), (nat_lit 295147924008792563988)), ((nat_lit 536870912), (nat_lit
  1209220967838877941309716)), ((nat_lit 536870912), (nat_lit 75853011950163090022676)), ((nat_lit
  536870912), (nat_lit 5017514707118396154114)), ((nat_lit 536870912), (nat_lit
  590296129423557079316)), ((nat_lit 536870912), (nat_lit 18446761739464810771)), ((nat_lit
  536870912), (nat_lit 1208944266676608613556499)), ((nat_lit 536870912), (nat_lit
  75576310787893762269459)), ((nat_lit 536870912), (nat_lit 4740813544849068400897)), ((nat_lit
  536870912), (nat_lit 313594967154229326099)), ((nat_lit 536870912), (nat_lit
  36893804884901572882)), ((nat_lit 536870912), (nat_lit 1152922677436092692)), ((nat_lit
  536870912), (nat_lit 1208926972837546584838420)), ((nat_lit 536870912), (nat_lit
  75559016948831733551380)), ((nat_lit 536870912), (nat_lit 4723519705787039682818)), ((nat_lit
  536870912), (nat_lit 296301128092200608020)), ((nat_lit 536870912), (nat_lit
  19599965822872854803)), ((nat_lit 536870912), (nat_lit 2306126760844136724)), ((nat_lit
  536870912), (nat_lit 1208925891991296904667154)), ((nat_lit 536870912), (nat_lit
  75557936102582053380114)), ((nat_lit 536870912), (nat_lit 295220281842520436754)), ((nat_lit
  536870912), (nat_lit 1225280511163965458)), ((nat_lit 805306368), (nat_lit
  1208925819933703151952148)), ((nat_lit 805306368), (nat_lit 75557864044988300665108)), ((nat_lit
  805306368), (nat_lit 4722366801943606796546)), ((nat_lit 805306368), (nat_lit
  295148224248767721748)), ((nat_lit 805306368), (nat_lit 18447061979439968531)), ((nat_lit
  805306368), (nat_lit 1153222917411250452))]
/-- The rows as pairs of natural numbers. -/
def V78 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 4)], [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 2), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C78 : Cols := ⟨[(nat_lit 1606938044258990275540602293400817737968304385231372920291328),
  (nat_lit
  1569275433846670189599148415457052050126980309696093618176), (nat_lit
  1532495540865887498559406682285755283858393197080214526), (nat_lit
  1496577676625484789300228402937468793466809403572224), (nat_lit
  1461501635971103976589931738549007890860788940799), (nat_lit
  1427246332905721460741157144057937099493474304), (nat_lit
  1392436775967819081790902040073881152126974), (nat_lit
  5440527588062689840852337824830214636548), (nat_lit 1330527338889299954891005307650048000)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 1208925819914869148745728), (nat_lit
  75557864026154297458688), (nat_lit 4722366783109603590126), (nat_lit 295148205414764515328),
  (nat_lit 18447043145436762111), (nat_lit 1153204083408044032), (nat_lit 72357833727872766),
  (nat_lit 0), (nat_lit 300239975157760)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881885922266860), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
