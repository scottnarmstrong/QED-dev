/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 81 to 81 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 81: 7 lines -/

/-- The exponents of the class 81. -/
noncomputable def A81 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 4609),
  (nat_lit 4624), (nat_lit 8449), (nat_lit 8464), (nat_lit 69633), (nat_lit 69634), (nat_lit
  69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 135169), (nat_lit
  135184), (nat_lit 135424), (nat_lit 1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit
  1048849), (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit 1052928), (nat_lit
  1052929), (nat_lit 1052944), (nat_lit 1053184), (nat_lit 1057024), (nat_lit 1114113), (nat_lit
  1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit
  1114369), (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118209), (nat_lit
  1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit
  1179904), (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101504), (nat_lit
  2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784), (nat_lit 16777473), (nat_lit
  16777474), (nat_lit 16777488), (nat_lit 16777489), (nat_lit 16777504), (nat_lit 16777729),
  (nat_lit 16777744), (nat_lit 16781313), (nat_lit 16781314), (nat_lit 16781328), (nat_lit
  16781329), (nat_lit 16781344), (nat_lit 16781568), (nat_lit 16781569), (nat_lit 16781584),
  (nat_lit 16781824), (nat_lit 16785409), (nat_lit 16785424), (nat_lit 16785664), (nat_lit
  16842753), (nat_lit 16842754), (nat_lit 16842768), (nat_lit 16842769), (nat_lit 16842784),
  (nat_lit 16843008), (nat_lit 16843009), (nat_lit 16843024), (nat_lit 16843264), (nat_lit
  16846849), (nat_lit 16846864), (nat_lit 16847104), (nat_lit 16908289), (nat_lit 16908304),
  (nat_lit 16908544), (nat_lit 17825793), (nat_lit 17825794), (nat_lit 17825808), (nat_lit
  17825809), (nat_lit 17825824), (nat_lit 17826049), (nat_lit 17826064), (nat_lit 17829888),
  (nat_lit 17829889), (nat_lit 17829904), (nat_lit 17830144), (nat_lit 17833984), (nat_lit
  17891328), (nat_lit 17891329), (nat_lit 17891344), (nat_lit 17891584), (nat_lit 17895424),
  (nat_lit 17956864), (nat_lit 18874369), (nat_lit 18874384), (nat_lit 18878464), (nat_lit
  18939904)].map (digsK 7)
/-- The exponents of the class 81 with the total power of the variables off the face, packed. -/
def tE81 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 4609) (nat_lit 0)
  .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 8449) (nat_lit 0) .leaf)
  (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) (.node (.node .leaf (nat_lit
  69634) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0) .leaf))) (nat_lit 69649) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit 0)
  (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)) (nat_lit 69904) (nat_lit 0) (.node (.node .leaf
  (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) .leaf)) (nat_lit 73744) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0)
  .leaf) (nat_lit 135184) (nat_lit 0) (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf)
  (nat_lit 1048833) (nat_lit 0) .leaf)))) (nat_lit 1048834) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048849) (nat_lit 0) (.node
  .leaf (nat_lit 1048864) (nat_lit 0) .leaf)) (nat_lit 1049089) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1049104) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) .leaf)) (nat_lit 1052929)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184)
  (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node (.node .leaf (nat_lit 1114113) (nat_lit
  0) .leaf) (nat_lit 1114114) (nat_lit 0) .leaf))) (nat_lit 1114128) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) .leaf)
  (nat_lit 1114368) (nat_lit 0) (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit
  1114384) (nat_lit 0) .leaf)) (nat_lit 1114624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0)
  .leaf))))) (nat_lit 1179649) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) (.node .leaf (nat_lit
  1183744) (nat_lit 0) .leaf)) (nat_lit 2097409) (nat_lit 0) (.node (.node .leaf (nat_lit 2097424)
  (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) .leaf)) (nat_lit 2162689) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) .leaf)
  (nat_lit 2166784) (nat_lit 0) (.node (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit
  16777474) (nat_lit 0) .leaf))) (nat_lit 16777488) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16777489) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) .leaf) (nat_lit 16777729)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16777744) (nat_lit 0) .leaf) (nat_lit 16781313)
  (nat_lit 0) .leaf)) (nat_lit 16781314) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781328)
  (nat_lit 0) .leaf) (nat_lit 16781329) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16781568) (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) .leaf))))
  (nat_lit 16781584) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 16781824)
  (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node .leaf (nat_lit 16785424) (nat_lit 0)
  .leaf)) (nat_lit 16785664) (nat_lit 0) (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf)
  (nat_lit 16842754) (nat_lit 0) .leaf)) (nat_lit 16842768) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024)
  (nat_lit 0) .leaf))) (nat_lit 16843264) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit
  0) (.node (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0)
  .leaf)) (nat_lit 16908544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17825793) (nat_lit 0)
  .leaf) (nat_lit 17825794) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) .leaf)))))) (nat_lit
  17826049) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17826064)
  (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) (.node .leaf (nat_lit 17829889) (nat_lit 0)
  .leaf)) (nat_lit 17829904) (nat_lit 0) (.node (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf)
  (nat_lit 17833984) (nat_lit 0) .leaf)) (nat_lit 17891328) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864)
  (nat_lit 0) .leaf))) (nat_lit 18874369) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  18874384) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit
  0) (.node (.node .leaf (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435714) (nat_lit 0)
  .leaf)) (nat_lit 268435728) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268435729) (nat_lit
  0) .leaf) (nat_lit 268435744) (nat_lit 0) .leaf) (nat_lit 268435969) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268435984) (nat_lit 0) .leaf) (nat_lit 268439553) (nat_lit 0) .leaf)))) (nat_lit
  268439554) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 268439568) (nat_lit 0)
  .leaf) (nat_lit 268439569) (nat_lit 0) (.node .leaf (nat_lit 268439584) (nat_lit 0) .leaf))
  (nat_lit 268439808) (nat_lit 0) (.node (.node .leaf (nat_lit 268439809) (nat_lit 0) .leaf)
  (nat_lit 268439824) (nat_lit 0) .leaf)) (nat_lit 268440064) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 268443649) (nat_lit 0) .leaf) (nat_lit 268443664) (nat_lit 0) .leaf) (nat_lit
  268443904) (nat_lit 0) (.node (.node .leaf (nat_lit 268500993) (nat_lit 0) .leaf) (nat_lit
  268500994) (nat_lit 0) .leaf))) (nat_lit 268501008) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 268501009) (nat_lit 0) .leaf) (nat_lit 268501024) (nat_lit 0) .leaf) (nat_lit
  268501248) (nat_lit 0) (.node (.node .leaf (nat_lit 268501249) (nat_lit 0) .leaf) (nat_lit
  268501264) (nat_lit 0) .leaf)) (nat_lit 268501504) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 268566529) (nat_lit 0) .leaf) (nat_lit 268566544) (nat_lit 0) .leaf) (nat_lit
  268566784) (nat_lit 0) (.node (.node .leaf (nat_lit 269484033) (nat_lit 0) .leaf) (nat_lit
  269484034) (nat_lit 0) .leaf))))) (nat_lit 269484048) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 269484049) (nat_lit 0) .leaf) (nat_lit 269484064) (nat_lit 0)
  (.node .leaf (nat_lit 269484288) (nat_lit 0) .leaf)) (nat_lit 269484289) (nat_lit 0) (.node
  (.node .leaf (nat_lit 269484304) (nat_lit 0) .leaf) (nat_lit 269484544) (nat_lit 0) .leaf))
  (nat_lit 269488128) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269488129) (nat_lit 0)
  .leaf) (nat_lit 269488144) (nat_lit 0) .leaf) (nat_lit 269488384) (nat_lit 0) (.node (.node
  .leaf (nat_lit 269492224) (nat_lit 0) .leaf) (nat_lit 269549568) (nat_lit 0) .leaf))) (nat_lit
  269549569) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 269549584) (nat_lit 0) .leaf)
  (nat_lit 269549824) (nat_lit 0) .leaf) (nat_lit 269615104) (nat_lit 0) (.node (.node .leaf
  (nat_lit 270532609) (nat_lit 0) .leaf) (nat_lit 270532624) (nat_lit 0) .leaf)) (nat_lit
  270532864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 270536704) (nat_lit 0) .leaf)
  (nat_lit 270598144) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285212674) (nat_lit 0) .leaf) (nat_lit 285212688) (nat_lit 0) .leaf)))) (nat_lit
  285212689) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 285212704) (nat_lit 0)
  .leaf) (nat_lit 285212928) (nat_lit 0) (.node .leaf (nat_lit 285212929) (nat_lit 0) .leaf))
  (nat_lit 285212944) (nat_lit 0) (.node (.node .leaf (nat_lit 285213184) (nat_lit 0) .leaf)
  (nat_lit 286261248) (nat_lit 0) .leaf)) (nat_lit 286261249) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 286261264) (nat_lit 0) .leaf) (nat_lit 286261504) (nat_lit 0) .leaf) (nat_lit
  287309824) (nat_lit 0) (.node (.node .leaf (nat_lit 536870913) (nat_lit 0) .leaf) (nat_lit
  536870914) (nat_lit 0) .leaf))) (nat_lit 536870928) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 536870929) (nat_lit 0) .leaf) (nat_lit 536870944) (nat_lit 0) .leaf) (nat_lit
  536871168) (nat_lit 0) (.node (.node .leaf (nat_lit 536871169) (nat_lit 0) .leaf) (nat_lit
  536871184) (nat_lit 0) .leaf)) (nat_lit 536871424) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 537919488) (nat_lit 0) .leaf) (nat_lit 537919489) (nat_lit 0) .leaf) (nat_lit
  537919504) (nat_lit 0) (.node (.node .leaf (nat_lit 537919744) (nat_lit 0) .leaf) (nat_lit
  538968064) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E81 : List (List ℕ) := (keysK tE81).map (digsK 8)
/-- The rows of the class 81, with the losses. -/
def U81 : List (List ℤ) := [[0, 0, 0, 0, 0, 0, -1, 1], [0, 0, 0, 1, 0, 1, 1, -1, 1], [0, 0, 1, 0,
  1, 0, 1, -1, 1], [0, 0,
  1, 1, 1, 1, 1, -2, 1], [1, 1, 0, 0, 1, 1, 1, -1, 1], [1, 1, 0, 1, 1, 0, 0, -1, 1], [1, 1, 0, 1,
  1, 1, 1, -2, 1], [1, 1, 1, 0, 0, 1, 0, -1], [1, 1, 1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, 1,
  -1, 1], [1, 1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0,
  0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 81. -/
def S81 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 0, 0, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1],
  [0, 0, 0, 0, 0, 3, 1, 1], [0, 0, 0, 0,
  3, 0, 1, 1], [0, 0, 0, 3, 0, 0, 1, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0, 3, 0, 0, 0, 0, 1, 1], [3,
  0, 0, 0, 0, 0, 1, 1]]), ([0, 0, 0, 1, 0, 1, 1, -1, 1], [[0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0,
  3, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 1, 3, 0, 0, 1], [0, 0, 3, 0, 0, 1, 0, 1], [0,
  0, 3, 1, 0, 0, 0, 1], [0, 3, 0, 0, 0, 1, 0, 1], [0, 3, 0, 1, 0, 0, 0, 1], [3, 0, 0, 0, 0, 1, 0,
  1], [3, 0, 0, 1, 0, 0, 0, 1]]), ([1, 1, 0, 0, 1, 1, 1, -1, 1], [[0, 0, 0, 1, 1, 0, 0, 1], [0, 0,
  0, 3, 0, 1, 0, 1], [0, 0, 0, 3, 1, 0, 0, 1], [0, 0, 2, 1, 1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 0, 1],
  [0, 1, 0, 3, 0, 0, 0, 1], [0, 1, 2, 1, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 0, 1], [1, 0, 0, 3, 0, 0,
  0, 1], [1, 0, 2, 1, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 1, 0, 1, 0, 1], [0,
  0, 0, 1, 0, 3, 0, 1], [0, 0, 1, 0, 0, 1, 0, 1], [0, 0, 1, 0, 0, 3, 0, 1], [0, 0, 1, 0, 2, 1, 0,
  1], [0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 3, 0, 1], [0, 1, 0, 0, 2, 1, 0, 1], [0, 1, 0, 1,
  0, 1, 0, 2], [1, 0, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 3, 0, 1], [1, 0, 0, 0, 2, 1, 0, 1], [1,
  0, 0, 1, 0, 1, 0, 2]]), ([1, 1, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0,
  1, 0, 1, 1], [0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 0, 0, 2, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0,
  0, 2, 0, 0, 1, 1, 1], [0, 0, 2, 0, 0, 2, 0, 1], [0, 0, 2, 0, 1, 0, 1, 1], [0, 0, 2, 0, 1, 1, 0,
  1], [0, 0, 2, 1, 0, 0, 1, 1], [0, 0, 2, 1, 0, 1, 0, 1], [0, 1, 0, 0, 0, 0, 1, 1], [0, 1, 2, 0,
  0, 0, 1, 1], [0, 1, 2, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 0, 1, 1], [1, 0, 2, 0, 0, 0, 1, 1], [1,
  0, 2, 0, 0, 1, 0, 1]]), ([1, 1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 0, 2, 1, 1, 1], [0, 0, 0, 1,
  2, 0, 1, 1], [0, 0, 0, 1, 2, 1, 0, 1], [0, 0, 0, 2, 1, 0, 0, 1], [0, 0, 0, 2, 2, 0, 0, 1], [0,
  0, 1, 0, 1, 0, 1, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1, 2, 0, 0,
  1], [0, 1, 0, 0, 2, 0, 1, 1], [0, 1, 0, 1, 2, 0, 0, 1], [1, 0, 0, 0, 2, 0, 1, 1], [1, 0, 0, 1,
  2, 0, 0, 1]]), ([1, 1, 0, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 1, 2, 1,
  1], [0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 0, 0, 2, 1, 1], [1, 0, 0, 0,
  0, 2, 1, 1]]), ([1, 1, 1, 0, 0, 1, 0, -1], [[0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 2, 0, 1, 1, 1],
  [0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 2, 0, 0, 1, 1], [0, 0, 1, 2, 1, 0, 0, 1], [0, 1, 0, 2, 0, 0,
  1, 1], [1, 0, 0, 2, 0, 0, 1, 1]]), ([1, 1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 0, 1, 0, 2, 0, 1], [0,
  0, 0, 1, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 1, 2], [0, 0, 0, 2, 0, 2, 0, 1], [0, 0, 0, 2, 1, 1, 0,
  1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1, 1, 1, 1, 2], [0, 0, 1, 1, 1, 2, 0, 2], [0, 0, 1, 2,
  0, 1, 0, 1], [0, 1, 0, 1, 1, 0, 0, 1], [0, 1, 0, 2, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 1], [0,
  1, 1, 2, 0, 0, 0, 1], [0, 2, 0, 1, 0, 0, 0, 1], [0, 2, 0, 2, 0, 0, 0, 1], [1, 0, 0, 1, 1, 0, 0,
  1], [1, 0, 0, 2, 1, 0, 0, 1], [1, 0, 1, 1, 0, 0, 0, 1], [1, 0, 1, 2, 0, 0, 0, 1], [2, 0, 0, 1,
  0, 0, 0, 1], [2, 0, 0, 2, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 1, 0, 0, 0, 1, 1,
  1], [0, 1, 0, 0, 0, 2, 0, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 1,
  0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 1, 0, 1], [0, 2, 0, 0, 0, 0, 1, 1], [0,
  2, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 1, 0, 1,
  1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0,
  0, 1, 0, 1], [2, 0, 0, 0, 0, 0, 1, 1], [2, 0, 0, 0, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, 1, -2,
  1], [[0, 0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 1, 0, 2, 0, 1], [0, 1, 0, 0, 1, 2, 0, 1], [0, 1, 0, 1,
  0, 1, 0, 1], [0, 1, 1, 0, 0, 2, 0, 1], [0, 2, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 1, 2, 0, 1], [1,
  0, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1], [2, 0, 0, 0, 0, 2, 0, 1]]), ([0, 0, 1, 0, 1, 0,
  1, -1, 1], [[0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1, 1, 0, 0, 1], [0, 2, 1, 0, 0, 1, 0, 1], [0, 2,
  1, 1, 0, 0, 0, 1], [2, 0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 1, 1, 0, 0, 1], [2, 0, 1, 0, 0, 1, 0, 1],
  [2, 0, 1, 1, 0, 0, 0, 1]]), ([0, 0, 1, 1, 1, 1, 1, -2, 1], [[0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0,
  0, 1, 0, 1, 1], [0, 2, 0, 1, 0, 0, 1, 1], [0, 2, 1, 0, 0, 0, 1, 1], [2, 0, 0, 0, 0, 1, 1, 1],
  [2, 0, 0, 0, 1, 0, 1, 1], [2, 0, 0, 1, 0, 0, 1, 1], [2, 0, 1, 0, 0, 0, 1, 1]])]
theorem ok81 : FacetFamily.Ok 7 (A81.map fun a => (a, 1)) U81 ![54, 54, 70, 70, 70, 70, 56] 117 4
  S81 :=
  by decide +kernel
/-- The facet family of the class 81. -/
noncomputable def F81 : FacetFamily 7 := FacetFamily.ofCheck (A81.map fun a => (a, 1)) U81 _ _ 4
  S81 ok81
/-- The packed raises of the exponents. -/
def As81 : List ℕ := [(nat_lit 1213943334021507578855425), (nat_lit 2422869153936376728715265),
  (nat_lit
  80575378132792727568385), (nat_lit 1289501198047661877428225), (nat_lit
  156133242158947026141185), (nat_lit 1218665700804617181335809), (nat_lit
  85297744915902330048769), (nat_lit 1214238482226922343370769), (nat_lit
  80870526338207492083729), (nat_lit 1209239414281543161544705), (nat_lit
  2418165234196412311404545), (nat_lit 75871458392828310257665), (nat_lit
  1284797278307697460117505), (nat_lit 151429322418982608830465), (nat_lit
  5035961149783614165249), (nat_lit 1213961781064652764025089), (nat_lit 80593825175937912738049),
  (nat_lit 9758327932893216645633), (nat_lit 1209534562486957926060049), (nat_lit
  76166606598243074773009), (nat_lit 5331109355198378680593), (nat_lit 1209257861324688346714369),
  (nat_lit 75889905435973495427329), (nat_lit 5054408192928799334913), (nat_lit
  1213649339020176489775105), (nat_lit 2422575158935045639634945), (nat_lit
  80281383131461638488065), (nat_lit 1289207203046330788347905), (nat_lit
  155839247157615937060865), (nat_lit 1218371705803286092255489), (nat_lit
  85003749914571240968449), (nat_lit 5018667310722104430609), (nat_lit 1213944487225591254290449),
  (nat_lit 80576531336876403003409), (nat_lit 9741034093831706910993), (nat_lit
  5313815516136868945953), (nat_lit 1208945419280212072464385), (nat_lit
  2417871239195081222324225), (nat_lit 75577463391497221177345), (nat_lit
  1284503283306366371037185), (nat_lit 151135327417651519750145), (nat_lit
  4741966148452525084929), (nat_lit 1213667786063321674944769), (nat_lit 80299830174606823657729),
  (nat_lit 9464332931562127565313), (nat_lit 314747570757687119889), (nat_lit
  1209240567485626836979729), (nat_lit 75872611596911985692689), (nat_lit 5037114353867289600273),
  (nat_lit 609895776172451635233), (nat_lit 1208963866323357257634049), (nat_lit
  75595910434642406347009), (nat_lit 4760413191597710254593), (nat_lit 333194613902872289553),
  (nat_lit 1213650492224260165210129), (nat_lit 80282536335545313923089), (nat_lit
  5019820514805779865633), (nat_lit 1208946572484295747899409), (nat_lit 75578616595580896612369),
  (nat_lit 4743119352536200519953), (nat_lit 315900774841362554913), (nat_lit
  1213648258173926557942016), (nat_lit 2422574078088795707801856), (nat_lit
  80280302285211706654976), (nat_lit 1289206122200080856514816), (nat_lit
  155838166311366005227776), (nat_lit 1218370624957036160422400), (nat_lit
  85002669068321309135360), (nat_lit 1209221039596231719976976), (nat_lit
  2418146859511100869836816), (nat_lit 75853083707516868689936), (nat_lit
  1284778903622386018549776), (nat_lit 151410947733671167262736), (nat_lit
  5017586464472172597520), (nat_lit 1213943406379341322457360), (nat_lit 80575450490626471170320),
  (nat_lit 9739953247581775077904), (nat_lit 1209516187801646484492320), (nat_lit
  76148231912931633205280), (nat_lit 5312734669886937112864), (nat_lit 1208944338433962140631296),
  (nat_lit 2417870158348831290491136), (nat_lit 75576382545247289344256), (nat_lit
  1284502202460116439204096), (nat_lit 151134246571401587917056), (nat_lit
  4740885302202593251840), (nat_lit 1213666705217071743111680), (nat_lit 80298749328356891824640),
  (nat_lit 9463252085312195732224), (nat_lit 1209239486639376905146640), (nat_lit
  75871530750662053859600), (nat_lit 5036033507617357767184), (nat_lit 1208962785477107325800960),
  (nat_lit 75594829588392474513920), (nat_lit 4759332345347778421504), (nat_lit
  1208927044594900630896656), (nat_lit 2417852864509769780756496), (nat_lit
  75559088706185779609616), (nat_lit 1284484908621054929469456), (nat_lit
  151116952732340078182416), (nat_lit 1213649411378010233377040), (nat_lit
  80281455489295382090000), (nat_lit 296372885446245552160), (nat_lit 1209222192800315395412000),
  (nat_lit 75854236911600544124960), (nat_lit 5018739668555848032544), (nat_lit
  591521090861010067504), (nat_lit 19671723176666206480), (nat_lit 1208945491638045816066320),
  (nat_lit 75577535749330964779280), (nat_lit 4742038506286268686864), (nat_lit
  314819928591430721824), (nat_lit 38118766321851376144), (nat_lit 1208928197798984306331680),
  (nat_lit 75560241910269455044640), (nat_lit 297526089529920987184), (nat_lit
  20824927260341641504)]
/-- The packed raises of all exponents. -/
def Es81 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1213943334021507578855425)), ((nat_lit 0),
  (nat_lit
  2422869153936376728715265)), ((nat_lit 0), (nat_lit 80575378132792727568385)), ((nat_lit 0),
  (nat_lit 1289501198047661877428225)), ((nat_lit 0), (nat_lit 156133242158947026141185)),
  ((nat_lit 0), (nat_lit 1218665700804617181335809)), ((nat_lit 0), (nat_lit
  85297744915902330048769)), ((nat_lit 0), (nat_lit 1214238482226922343370769)), ((nat_lit 0),
  (nat_lit 80870526338207492083729)), ((nat_lit 0), (nat_lit 1209239414281543161544705)),
  ((nat_lit 0), (nat_lit 2418165234196412311404545)), ((nat_lit 0), (nat_lit
  75871458392828310257665)), ((nat_lit 0), (nat_lit 1284797278307697460117505)), ((nat_lit 0),
  (nat_lit 151429322418982608830465)), ((nat_lit 0), (nat_lit 5035961149783614165249)), ((nat_lit
  0), (nat_lit 1213961781064652764025089)), ((nat_lit 0), (nat_lit 80593825175937912738049)),
  ((nat_lit 0), (nat_lit 9758327932893216645633)), ((nat_lit 0), (nat_lit
  1209534562486957926060049)), ((nat_lit 0), (nat_lit 76166606598243074773009)), ((nat_lit 0),
  (nat_lit 5331109355198378680593)), ((nat_lit 0), (nat_lit 1209257861324688346714369)), ((nat_lit
  0), (nat_lit 75889905435973495427329)), ((nat_lit 0), (nat_lit 5054408192928799334913)),
  ((nat_lit 0), (nat_lit 1213649339020176489775105)), ((nat_lit 0), (nat_lit
  2422575158935045639634945)), ((nat_lit 0), (nat_lit 80281383131461638488065)), ((nat_lit 0),
  (nat_lit 1289207203046330788347905)), ((nat_lit 0), (nat_lit 155839247157615937060865)),
  ((nat_lit 0), (nat_lit 1218371705803286092255489)), ((nat_lit 0), (nat_lit
  85003749914571240968449)), ((nat_lit 0), (nat_lit 5018667310722104430609)), ((nat_lit 0),
  (nat_lit 1213944487225591254290449)), ((nat_lit 0), (nat_lit 80576531336876403003409)),
  ((nat_lit 0), (nat_lit 9741034093831706910993)), ((nat_lit 0), (nat_lit
  5313815516136868945953)), ((nat_lit 0), (nat_lit 1208945419280212072464385)), ((nat_lit 0),
  (nat_lit 2417871239195081222324225)), ((nat_lit 0), (nat_lit 75577463391497221177345)),
  ((nat_lit 0), (nat_lit 1284503283306366371037185)), ((nat_lit 0), (nat_lit
  151135327417651519750145)), ((nat_lit 0), (nat_lit 4741966148452525084929)), ((nat_lit 0),
  (nat_lit 1213667786063321674944769)), ((nat_lit 0), (nat_lit 80299830174606823657729)),
  ((nat_lit 0), (nat_lit 9464332931562127565313)), ((nat_lit 0), (nat_lit 314747570757687119889)),
  ((nat_lit 0), (nat_lit 1209240567485626836979729)), ((nat_lit 0), (nat_lit
  75872611596911985692689)), ((nat_lit 0), (nat_lit 5037114353867289600273)), ((nat_lit 0),
  (nat_lit 609895776172451635233)), ((nat_lit 0), (nat_lit 1208963866323357257634049)), ((nat_lit
  0), (nat_lit 75595910434642406347009)), ((nat_lit 0), (nat_lit 4760413191597710254593)),
  ((nat_lit 0), (nat_lit 333194613902872289553)), ((nat_lit 0), (nat_lit
  1213650492224260165210129)), ((nat_lit 0), (nat_lit 80282536335545313923089)), ((nat_lit 0),
  (nat_lit 5019820514805779865633)), ((nat_lit 0), (nat_lit 1208946572484295747899409)), ((nat_lit
  0), (nat_lit 75578616595580896612369)), ((nat_lit 0), (nat_lit 4743119352536200519953)),
  ((nat_lit 0), (nat_lit 315900774841362554913)), ((nat_lit 0), (nat_lit
  1213648258173926557942016)), ((nat_lit 0), (nat_lit 2422574078088795707801856)), ((nat_lit 0),
  (nat_lit 80280302285211706654976)), ((nat_lit 0), (nat_lit 1289206122200080856514816)),
  ((nat_lit 0), (nat_lit 155838166311366005227776)), ((nat_lit 0), (nat_lit
  1218370624957036160422400)), ((nat_lit 0), (nat_lit 85002669068321309135360)), ((nat_lit 0),
  (nat_lit 1209221039596231719976976)), ((nat_lit 0), (nat_lit 2418146859511100869836816)),
  ((nat_lit 0), (nat_lit 75853083707516868689936)), ((nat_lit 0), (nat_lit
  1284778903622386018549776)), ((nat_lit 0), (nat_lit 151410947733671167262736)), ((nat_lit 0),
  (nat_lit 5017586464472172597520)), ((nat_lit 0), (nat_lit 1213943406379341322457360)), ((nat_lit
  0), (nat_lit 80575450490626471170320)), ((nat_lit 0), (nat_lit 9739953247581775077904)),
  ((nat_lit 0), (nat_lit 1209516187801646484492320)), ((nat_lit 0), (nat_lit
  76148231912931633205280)), ((nat_lit 0), (nat_lit 5312734669886937112864)), ((nat_lit 0),
  (nat_lit 1208944338433962140631296)), ((nat_lit 0), (nat_lit 2417870158348831290491136)),
  ((nat_lit 0), (nat_lit 75576382545247289344256)), ((nat_lit 0), (nat_lit
  1284502202460116439204096)), ((nat_lit 0), (nat_lit 151134246571401587917056)), ((nat_lit 0),
  (nat_lit 4740885302202593251840)), ((nat_lit 0), (nat_lit 1213666705217071743111680)), ((nat_lit
  0), (nat_lit 80298749328356891824640)), ((nat_lit 0), (nat_lit 9463252085312195732224)),
  ((nat_lit 0), (nat_lit 1209239486639376905146640)), ((nat_lit 0), (nat_lit
  75871530750662053859600)), ((nat_lit 0), (nat_lit 5036033507617357767184)), ((nat_lit 0),
  (nat_lit 1208962785477107325800960)), ((nat_lit 0), (nat_lit 75594829588392474513920)),
  ((nat_lit 0), (nat_lit 4759332345347778421504)), ((nat_lit 0), (nat_lit
  1208927044594900630896656)), ((nat_lit 0), (nat_lit 2417852864509769780756496)), ((nat_lit 0),
  (nat_lit 75559088706185779609616)), ((nat_lit 0), (nat_lit 1284484908621054929469456)),
  ((nat_lit 0), (nat_lit 151116952732340078182416)), ((nat_lit 0), (nat_lit
  1213649411378010233377040)), ((nat_lit 0), (nat_lit 80281455489295382090000)), ((nat_lit 0),
  (nat_lit 296372885446245552160)), ((nat_lit 0), (nat_lit 1209222192800315395412000)), ((nat_lit
  0), (nat_lit 75854236911600544124960)), ((nat_lit 0), (nat_lit 5018739668555848032544)),
  ((nat_lit 0), (nat_lit 591521090861010067504)), ((nat_lit 0), (nat_lit 19671723176666206480)),
  ((nat_lit 0), (nat_lit 1208945491638045816066320)), ((nat_lit 0), (nat_lit
  75577535749330964779280)), ((nat_lit 0), (nat_lit 4742038506286268686864)), ((nat_lit 0),
  (nat_lit 314819928591430721824)), ((nat_lit 0), (nat_lit 38118766321851376144)), ((nat_lit 0),
  (nat_lit 1208928197798984306331680)), ((nat_lit 0), (nat_lit 75560241910269455044640)),
  ((nat_lit 0), (nat_lit 297526089529920987184)), ((nat_lit 0), (nat_lit 20824927260341641504)),
  ((nat_lit 268435456), (nat_lit 1213648186116332521062657)), ((nat_lit 268435456), (nat_lit
  2422574006031201670922497)), ((nat_lit 268435456), (nat_lit 80280230227617669775617)), ((nat_lit
  268435456), (nat_lit 1289206050142486819635457)), ((nat_lit 268435456), (nat_lit
  155838094253771968348417)), ((nat_lit 268435456), (nat_lit 1218370552899442123543041)),
  ((nat_lit 268435456), (nat_lit 85002597010727272256001)), ((nat_lit 268435456), (nat_lit
  1209220967538637683097617)), ((nat_lit 268435456), (nat_lit 2418146787453506832957457)),
  ((nat_lit 268435456), (nat_lit 75853011649922831810577)), ((nat_lit 268435456), (nat_lit
  1284778831564791981670417)), ((nat_lit 268435456), (nat_lit 151410875676077130383377)),
  ((nat_lit 268435456), (nat_lit 5017514406878135718161)), ((nat_lit 268435456), (nat_lit
  1213943334321747285578001)), ((nat_lit 268435456), (nat_lit 80575378433032434290961)), ((nat_lit
  268435456), (nat_lit 9739881189987738198545)), ((nat_lit 268435456), (nat_lit
  1209516115744052447612961)), ((nat_lit 268435456), (nat_lit 76148159855337596325921)), ((nat_lit
  268435456), (nat_lit 5312662612292900233505)), ((nat_lit 268435456), (nat_lit
  1208944266376368103751937)), ((nat_lit 268435456), (nat_lit 2417870086291237253611777)),
  ((nat_lit 268435456), (nat_lit 75576310487653252464897)), ((nat_lit 268435456), (nat_lit
  1284502130402522402324737)), ((nat_lit 268435456), (nat_lit 151134174513807551037697)),
  ((nat_lit 268435456), (nat_lit 4740813244608556372481)), ((nat_lit 268435456), (nat_lit
  1213666633159477706232321)), ((nat_lit 268435456), (nat_lit 80298677270762854945281)), ((nat_lit
  268435456), (nat_lit 9463180027718158852865)), ((nat_lit 268435456), (nat_lit
  1208962713419513288921601)), ((nat_lit 268435456), (nat_lit 75594757530798437634561)), ((nat_lit
  268435456), (nat_lit 4759260287753741542145)), ((nat_lit 268435456), (nat_lit
  1208926972537306594017297)), ((nat_lit 268435456), (nat_lit 2417852792452175743877137)),
  ((nat_lit 268435456), (nat_lit 75559016648591742730257)), ((nat_lit 268435456), (nat_lit
  1284484836563460892590097)), ((nat_lit 268435456), (nat_lit 151116880674746041303057)),
  ((nat_lit 268435456), (nat_lit 4723519405547046637841)), ((nat_lit 268435456), (nat_lit
  1213649339320416196497681)), ((nat_lit 268435456), (nat_lit 80281383431701345210641)), ((nat_lit
  268435456), (nat_lit 9445886188656649118225)), ((nat_lit 268435456), (nat_lit
  296300827852208672801)), ((nat_lit 268435456), (nat_lit 1209222120742721358532641)), ((nat_lit
  268435456), (nat_lit 75854164854006507245601)), ((nat_lit 268435456), (nat_lit
  5018667610961811153185)), ((nat_lit 268435456), (nat_lit 591449033266973188145)), ((nat_lit
  268435456), (nat_lit 19599665582629327121)), ((nat_lit 268435456), (nat_lit
  1208945419580451779186961)), ((nat_lit 268435456), (nat_lit 75577463691736927899921)), ((nat_lit
  268435456), (nat_lit 4741966448692231807505)), ((nat_lit 268435456), (nat_lit
  38046708727814496785)), ((nat_lit 268435456), (nat_lit 1208928125741390269452321)), ((nat_lit
  268435456), (nat_lit 75560169852675418165281)), ((nat_lit 268435456), (nat_lit
  4724672609630722072865)), ((nat_lit 268435456), (nat_lit 297454031935884107825)), ((nat_lit
  268435456), (nat_lit 20752869666304762145)), ((nat_lit 268435456), (nat_lit
  1208925891691056662184208)), ((nat_lit 268435456), (nat_lit 2417851711605925812044048)),
  ((nat_lit 268435456), (nat_lit 75557935802341810897168)), ((nat_lit 268435456), (nat_lit
  1284483755717210960757008)), ((nat_lit 268435456), (nat_lit 151115799828496109469968)),
  ((nat_lit 268435456), (nat_lit 4722438559297114804752)), ((nat_lit 268435456), (nat_lit
  1213648258474166264664592)), ((nat_lit 268435456), (nat_lit 80280302585451413377552)), ((nat_lit
  268435456), (nat_lit 9444805342406717285136)), ((nat_lit 268435456), (nat_lit
  1224980271187759392)), ((nat_lit 268435456), (nat_lit 1208927044895140337619232)), ((nat_lit
  268435456), (nat_lit 75559089006425486332192)), ((nat_lit 268435456), (nat_lit
  4723591763380790239776)), ((nat_lit 268435456), (nat_lit 2378184354863194416)), ((nat_lit
  536870912), (nat_lit 1208925819633462625304849)), ((nat_lit 536870912), (nat_lit
  2417851639548331775164689)), ((nat_lit 536870912), (nat_lit 75557863744747774017809)), ((nat_lit
  536870912), (nat_lit 1284483683659616923877649)), ((nat_lit 536870912), (nat_lit
  151115727770902072590609)), ((nat_lit 536870912), (nat_lit 4722366501703077925393)), ((nat_lit
  536870912), (nat_lit 1213648186416572227785233)), ((nat_lit 536870912), (nat_lit
  80280230527857376498193)), ((nat_lit 536870912), (nat_lit 9444733284812680405777)), ((nat_lit
  536870912), (nat_lit 1152922677150880033)), ((nat_lit 536870912), (nat_lit
  1208926972837546300739873)), ((nat_lit 536870912), (nat_lit 75559016948831449452833)), ((nat_lit
  536870912), (nat_lit 4723519705786753360417)), ((nat_lit 536870912), (nat_lit
  2306126760826315057))]
/-- The packed raises of the exponents of numerators. -/
def Et81 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 1213648186116332521062657)), ((nat_lit
  268435456), (nat_lit
  2422574006031201670922497)), ((nat_lit 268435456), (nat_lit 80280230227617669775617)), ((nat_lit
  268435456), (nat_lit 1289206050142486819635457)), ((nat_lit 268435456), (nat_lit
  155838094253771968348417)), ((nat_lit 268435456), (nat_lit 1218370552899442123543041)),
  ((nat_lit 268435456), (nat_lit 85002597010727272256001)), ((nat_lit 268435456), (nat_lit
  1209220967538637683097617)), ((nat_lit 268435456), (nat_lit 2418146787453506832957457)),
  ((nat_lit 268435456), (nat_lit 75853011649922831810577)), ((nat_lit 268435456), (nat_lit
  1284778831564791981670417)), ((nat_lit 268435456), (nat_lit 151410875676077130383377)),
  ((nat_lit 268435456), (nat_lit 5017514406878135718161)), ((nat_lit 268435456), (nat_lit
  1213943334321747285578001)), ((nat_lit 268435456), (nat_lit 80575378433032434290961)), ((nat_lit
  268435456), (nat_lit 9739881189987738198545)), ((nat_lit 268435456), (nat_lit
  1209516115744052447612961)), ((nat_lit 268435456), (nat_lit 76148159855337596325921)), ((nat_lit
  268435456), (nat_lit 5312662612292900233505)), ((nat_lit 268435456), (nat_lit
  1208944266376368103751937)), ((nat_lit 268435456), (nat_lit 2417870086291237253611777)),
  ((nat_lit 268435456), (nat_lit 75576310487653252464897)), ((nat_lit 268435456), (nat_lit
  1284502130402522402324737)), ((nat_lit 268435456), (nat_lit 151134174513807551037697)),
  ((nat_lit 268435456), (nat_lit 4740813244608556372481)), ((nat_lit 268435456), (nat_lit
  1213666633159477706232321)), ((nat_lit 268435456), (nat_lit 80298677270762854945281)), ((nat_lit
  268435456), (nat_lit 9463180027718158852865)), ((nat_lit 268435456), (nat_lit
  1208962713419513288921601)), ((nat_lit 268435456), (nat_lit 75594757530798437634561)), ((nat_lit
  268435456), (nat_lit 4759260287753741542145)), ((nat_lit 268435456), (nat_lit
  1208926972537306594017297)), ((nat_lit 268435456), (nat_lit 2417852792452175743877137)),
  ((nat_lit 268435456), (nat_lit 75559016648591742730257)), ((nat_lit 268435456), (nat_lit
  1284484836563460892590097)), ((nat_lit 268435456), (nat_lit 151116880674746041303057)),
  ((nat_lit 268435456), (nat_lit 4723519405547046637841)), ((nat_lit 268435456), (nat_lit
  1213649339320416196497681)), ((nat_lit 268435456), (nat_lit 80281383431701345210641)), ((nat_lit
  268435456), (nat_lit 9445886188656649118225)), ((nat_lit 268435456), (nat_lit
  296300827852208672801)), ((nat_lit 268435456), (nat_lit 1209222120742721358532641)), ((nat_lit
  268435456), (nat_lit 75854164854006507245601)), ((nat_lit 268435456), (nat_lit
  5018667610961811153185)), ((nat_lit 268435456), (nat_lit 591449033266973188145)), ((nat_lit
  268435456), (nat_lit 19599665582629327121)), ((nat_lit 268435456), (nat_lit
  1208945419580451779186961)), ((nat_lit 268435456), (nat_lit 75577463691736927899921)), ((nat_lit
  268435456), (nat_lit 4741966448692231807505)), ((nat_lit 268435456), (nat_lit
  38046708727814496785)), ((nat_lit 268435456), (nat_lit 1208928125741390269452321)), ((nat_lit
  268435456), (nat_lit 75560169852675418165281)), ((nat_lit 268435456), (nat_lit
  4724672609630722072865)), ((nat_lit 268435456), (nat_lit 297454031935884107825)), ((nat_lit
  268435456), (nat_lit 20752869666304762145)), ((nat_lit 268435456), (nat_lit
  1208925891691056662184208)), ((nat_lit 268435456), (nat_lit 2417851711605925812044048)),
  ((nat_lit 268435456), (nat_lit 75557935802341810897168)), ((nat_lit 268435456), (nat_lit
  1284483755717210960757008)), ((nat_lit 268435456), (nat_lit 151115799828496109469968)),
  ((nat_lit 268435456), (nat_lit 4722438559297114804752)), ((nat_lit 268435456), (nat_lit
  1213648258474166264664592)), ((nat_lit 268435456), (nat_lit 80280302585451413377552)), ((nat_lit
  268435456), (nat_lit 9444805342406717285136)), ((nat_lit 268435456), (nat_lit
  1224980271187759392)), ((nat_lit 268435456), (nat_lit 1208927044895140337619232)), ((nat_lit
  268435456), (nat_lit 75559089006425486332192)), ((nat_lit 268435456), (nat_lit
  4723591763380790239776)), ((nat_lit 268435456), (nat_lit 2378184354863194416)), ((nat_lit
  536870912), (nat_lit 1208925819633462625304849)), ((nat_lit 536870912), (nat_lit
  2417851639548331775164689)), ((nat_lit 536870912), (nat_lit 75557863744747774017809)), ((nat_lit
  536870912), (nat_lit 1284483683659616923877649)), ((nat_lit 536870912), (nat_lit
  151115727770902072590609)), ((nat_lit 536870912), (nat_lit 4722366501703077925393)), ((nat_lit
  536870912), (nat_lit 1213648186416572227785233)), ((nat_lit 536870912), (nat_lit
  80280230527857376498193)), ((nat_lit 536870912), (nat_lit 9444733284812680405777)), ((nat_lit
  536870912), (nat_lit 1152922677150880033)), ((nat_lit 536870912), (nat_lit
  1208926972837546300739873)), ((nat_lit 536870912), (nat_lit 75559016948831449452833)), ((nat_lit
  536870912), (nat_lit 4723519705786753360417)), ((nat_lit 536870912), (nat_lit
  2306126760826315057))]
/-- The rows as pairs of natural numbers. -/
def V81 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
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
def C81 : Cols := ⟨[(nat_lit 1606938044258990275540602293400817737968304386358372338761728),
  (nat_lit
  1569275433846670189599148415457052050126981436695512088576), (nat_lit
  1532495540865887498559406682285755283857266198736535552), (nat_lit
  1496577676625484789300228402937468793466809403573248), (nat_lit
  1461501635971103976589931737369569192747497160704), (nat_lit
  1427246332905721460741158324648431918071677952), (nat_lit
  1392436775967819081790903191869485854229503), (nat_lit
  5440527588062689840851186029224438791169), (nat_lit 1330527338889298774299384590239794176)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 1208925819914869149859840), (nat_lit
  75557864026154298572800), (nat_lit 4722366783109602480384), (nat_lit 295148205414764515344),
  (nat_lit 18447043145185169664), (nat_lit 1153204083675435024), (nat_lit 72357833743601935),
  (nat_lit 0), (nat_lit 300239706722576)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881885938000143), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
