/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 77 to 77 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 77: 7 lines -/

/-- The exponents of the class 77. -/
noncomputable def A77 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  4609), (nat_lit 4624), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit
  69889), (nat_lit 69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984),
  (nat_lit 135169), (nat_lit 135184), (nat_lit 135424), (nat_lit 1048833), (nat_lit 1048848),
  (nat_lit 1048864), (nat_lit 1049089), (nat_lit 1049104), (nat_lit 1052928), (nat_lit 1052929),
  (nat_lit 1052944), (nat_lit 1053184), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304),
  (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097409),
  (nat_lit 2097424), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784), (nat_lit 16777473), (nat_lit 16777488), (nat_lit 16777504), (nat_lit
  16777729), (nat_lit 16777744), (nat_lit 16781313), (nat_lit 16781328), (nat_lit 16781344),
  (nat_lit 16781568), (nat_lit 16781569), (nat_lit 16781584), (nat_lit 16781824), (nat_lit
  16785409), (nat_lit 16785424), (nat_lit 16785664), (nat_lit 16842753), (nat_lit 16842768),
  (nat_lit 16842784), (nat_lit 16843008), (nat_lit 16843009), (nat_lit 16843024), (nat_lit
  16843264), (nat_lit 16846849), (nat_lit 16846864), (nat_lit 16847104), (nat_lit 16908289),
  (nat_lit 16908304), (nat_lit 16908544), (nat_lit 17825793), (nat_lit 17825808), (nat_lit
  17825824), (nat_lit 17826049), (nat_lit 17826064), (nat_lit 17829888), (nat_lit 17829889),
  (nat_lit 17829904), (nat_lit 17830144), (nat_lit 17833984), (nat_lit 17891328), (nat_lit
  17891329), (nat_lit 17891344), (nat_lit 17891584), (nat_lit 17895424), (nat_lit 17956864),
  (nat_lit 18874369), (nat_lit 18874384), (nat_lit 18878464), (nat_lit 18939904)].map (digsK 7)
/-- The exponents of the class 77 with the total power of the variables off the face, packed. -/
def tE77 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 4609)
  (nat_lit 0) (.node (.node .leaf (nat_lit 4624) (nat_lit 0) .leaf) (nat_lit 8449) (nat_lit 0)
  .leaf)) (nat_lit 8464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf)) (nat_lit 69888)
  (nat_lit 0) (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0)
  .leaf))) (nat_lit 70144) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 73729) (nat_lit
  0) .leaf) (nat_lit 73744) (nat_lit 0) (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf)) (nat_lit
  135169) (nat_lit 0) (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424)
  (nat_lit 0) .leaf)) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048848)
  (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node .leaf (nat_lit 1049089) (nat_lit 0)
  .leaf)) (nat_lit 1049104) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf)
  (nat_lit 1052929) (nat_lit 0) .leaf)))) (nat_lit 1052944) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node
  .leaf (nat_lit 1114113) (nat_lit 0) .leaf)) (nat_lit 1114128) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf)) (nat_lit 1114369)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1114624)
  (nat_lit 0) (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf)))
  (nat_lit 1122304) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1179649) (nat_lit 0)
  .leaf) (nat_lit 1179664) (nat_lit 0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit
  1183744) (nat_lit 0) (.node (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2097424)
  (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2162689)
  (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node
  (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) .leaf)))))
  (nat_lit 16777488) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  16777504) (nat_lit 0) .leaf) (nat_lit 16777729) (nat_lit 0) (.node .leaf (nat_lit 16777744)
  (nat_lit 0) .leaf)) (nat_lit 16781313) (nat_lit 0) (.node (.node .leaf (nat_lit 16781328)
  (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) .leaf)) (nat_lit 16781568) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16781569) (nat_lit 0) .leaf) (nat_lit 16781584) (nat_lit 0) (.node
  .leaf (nat_lit 16781824) (nat_lit 0) .leaf)) (nat_lit 16785409) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) .leaf))) (nat_lit 16842753)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit
  16842784) (nat_lit 0) (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf)) (nat_lit 16843009)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16843264)
  (nat_lit 0) .leaf)) (nat_lit 16846849) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16846864)
  (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) .leaf))))
  (nat_lit 17825793) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 17825808)
  (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) (.node .leaf (nat_lit 17826049) (nat_lit 0)
  .leaf)) (nat_lit 17826064) (nat_lit 0) (.node (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf)
  (nat_lit 17829889) (nat_lit 0) .leaf)) (nat_lit 17829904) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) (.node .leaf (nat_lit
  17891328) (nat_lit 0) .leaf)) (nat_lit 17891329) (nat_lit 0) (.node (.node .leaf (nat_lit
  17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) .leaf))) (nat_lit 17895424) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 17956864) (nat_lit 0) .leaf) (nat_lit 18874369)
  (nat_lit 0) (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf)) (nat_lit 18878464) (nat_lit 0)
  (.node (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit 268435713) (nat_lit 0)
  .leaf)) (nat_lit 268435728) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268435744) (nat_lit
  0) .leaf) (nat_lit 268435969) (nat_lit 0) .leaf) (nat_lit 268435984) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268439553) (nat_lit 0) .leaf) (nat_lit 268439568) (nat_lit 0) .leaf))))))
  (nat_lit 268439584) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  268439808) (nat_lit 0) .leaf) (nat_lit 268439809) (nat_lit 0) (.node .leaf (nat_lit 268439824)
  (nat_lit 0) .leaf)) (nat_lit 268440064) (nat_lit 0) (.node (.node .leaf (nat_lit 268443649)
  (nat_lit 0) .leaf) (nat_lit 268443664) (nat_lit 0) .leaf)) (nat_lit 268443904) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 268500993) (nat_lit 0) .leaf) (nat_lit 268501008) (nat_lit
  0) (.node .leaf (nat_lit 268501024) (nat_lit 0) .leaf)) (nat_lit 268501248) (nat_lit 0) (.node
  (.node .leaf (nat_lit 268501249) (nat_lit 0) .leaf) (nat_lit 268501264) (nat_lit 0) .leaf)))
  (nat_lit 268501504) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 268505088) (nat_lit
  0) .leaf) (nat_lit 268505089) (nat_lit 0) (.node .leaf (nat_lit 268505104) (nat_lit 0) .leaf))
  (nat_lit 268505344) (nat_lit 0) (.node (.node .leaf (nat_lit 268509184) (nat_lit 0) .leaf)
  (nat_lit 268566529) (nat_lit 0) .leaf)) (nat_lit 268566544) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 268566784) (nat_lit 0) .leaf) (nat_lit 268570624) (nat_lit 0) (.node .leaf
  (nat_lit 269484033) (nat_lit 0) .leaf)) (nat_lit 269484048) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269484064) (nat_lit 0) .leaf) (nat_lit 269484288) (nat_lit 0) .leaf)))) (nat_lit
  269484289) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 269484304) (nat_lit 0)
  .leaf) (nat_lit 269484544) (nat_lit 0) (.node .leaf (nat_lit 269488128) (nat_lit 0) .leaf))
  (nat_lit 269488129) (nat_lit 0) (.node (.node .leaf (nat_lit 269488144) (nat_lit 0) .leaf)
  (nat_lit 269488384) (nat_lit 0) .leaf)) (nat_lit 269492224) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 269549568) (nat_lit 0) .leaf) (nat_lit 269549569) (nat_lit 0) (.node .leaf
  (nat_lit 269549584) (nat_lit 0) .leaf)) (nat_lit 269549824) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit 269615104) (nat_lit 0) .leaf))) (nat_lit
  270532609) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 270532624) (nat_lit 0) .leaf)
  (nat_lit 270532864) (nat_lit 0) (.node .leaf (nat_lit 270536704) (nat_lit 0) .leaf)) (nat_lit
  270598144) (nat_lit 0) (.node (.node .leaf (nat_lit 285212673) (nat_lit 0) .leaf) (nat_lit
  285212688) (nat_lit 0) .leaf)) (nat_lit 285212704) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 285212928) (nat_lit 0) .leaf) (nat_lit 285212929) (nat_lit 0) .leaf) (nat_lit
  285212944) (nat_lit 0) (.node (.node .leaf (nat_lit 285213184) (nat_lit 0) .leaf) (nat_lit
  285216768) (nat_lit 0) .leaf))))) (nat_lit 285216769) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 285216784) (nat_lit 0) .leaf) (nat_lit 285217024) (nat_lit 0)
  (.node .leaf (nat_lit 285220864) (nat_lit 0) .leaf)) (nat_lit 285278208) (nat_lit 0) (.node
  (.node .leaf (nat_lit 285278209) (nat_lit 0) .leaf) (nat_lit 285278224) (nat_lit 0) .leaf))
  (nat_lit 285278464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285282304) (nat_lit 0)
  .leaf) (nat_lit 285343744) (nat_lit 0) (.node .leaf (nat_lit 286261248) (nat_lit 0) .leaf))
  (nat_lit 286261249) (nat_lit 0) (.node (.node .leaf (nat_lit 286261264) (nat_lit 0) .leaf)
  (nat_lit 286261504) (nat_lit 0) .leaf))) (nat_lit 286265344) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 286326784) (nat_lit 0) .leaf) (nat_lit 287309824) (nat_lit 0) (.node .leaf
  (nat_lit 536870913) (nat_lit 0) .leaf)) (nat_lit 536870928) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536870944) (nat_lit 0) .leaf) (nat_lit 536871168) (nat_lit 0) .leaf)) (nat_lit
  536871169) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 536871184) (nat_lit 0) .leaf)
  (nat_lit 536871424) (nat_lit 0) .leaf) (nat_lit 536875008) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536875009) (nat_lit 0) .leaf) (nat_lit 536875024) (nat_lit 0) .leaf)))) (nat_lit
  536875264) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 536879104) (nat_lit 0)
  .leaf) (nat_lit 536936448) (nat_lit 0) (.node .leaf (nat_lit 536936449) (nat_lit 0) .leaf))
  (nat_lit 536936464) (nat_lit 0) (.node (.node .leaf (nat_lit 536936704) (nat_lit 0) .leaf)
  (nat_lit 536940544) (nat_lit 0) .leaf)) (nat_lit 537001984) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 537919488) (nat_lit 0) .leaf) (nat_lit 537919489) (nat_lit 0) (.node .leaf
  (nat_lit 537919504) (nat_lit 0) .leaf)) (nat_lit 537919744) (nat_lit 0) (.node (.node .leaf
  (nat_lit 537923584) (nat_lit 0) .leaf) (nat_lit 537985024) (nat_lit 0) .leaf))) (nat_lit
  538968064) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 553648129) (nat_lit 0) .leaf)
  (nat_lit 553648144) (nat_lit 0) (.node .leaf (nat_lit 553648384) (nat_lit 0) .leaf)) (nat_lit
  553652224) (nat_lit 0) (.node (.node .leaf (nat_lit 553713664) (nat_lit 0) .leaf) (nat_lit
  554696704) (nat_lit 0) .leaf)) (nat_lit 805306369) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 805306384) (nat_lit 0) .leaf) (nat_lit 805306624) (nat_lit 0) .leaf) (nat_lit
  805310464) (nat_lit 0) (.node (.node .leaf (nat_lit 805371904) (nat_lit 0) .leaf) (nat_lit
  806354944) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E77 : List (List ℕ) := (keysK tE77).map (digsK 8)
/-- The rows of the class 77, with the losses. -/
def U77 : List (List ℤ) := [[-2, -1, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, -1, 1], [0, 0, 0, 1, 0,
  1, 1, -1, 1], [0, 0, 1,
  0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 1, 1, 1, -2, 1], [1, 1, 0, 0, 1, 1, 1, -1, 1], [1, 1, 0, 1, 1,
  0, 0, -1, 1], [1, 1, 0, 1, 1, 1, 1, -2, 1], [1, 1, 1, 0, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, 1,
  -2, 1], [1, 1, 1, 1, 0, 0, 1, -1, 1], [1, 1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, 1, -2,
  1], [1, 1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0,
  0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0,
  0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 77. -/
def S77 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 0, 0, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1],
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
  0, 2, 1, 1]]), ([1, 1, 1, 0, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 2, 0, 1, 1,
  1], [0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 2, 0, 0, 1, 1], [0, 0, 1, 2, 1, 0, 0, 1], [0, 1, 0, 2,
  0, 0, 1, 1], [1, 0, 0, 2, 0, 0, 1, 1]]), ([-2, -1, 0, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0, 0, 1, 1],
  [0, 2, 0, 0, 0, 1, 0, 1], [0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 0, 0, 2, 0, 1], [0, 2, 0, 0, 1, 0,
  1, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1, 0, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1, 1], [0, 2, 0,
  1, 1, 0, 0, 1], [0, 2, 0, 2, 0, 0, 0, 1], [0, 2, 1, 0, 0, 0, 1, 1], [0, 2, 1, 0, 0, 1, 0, 1],
  [0, 2, 1, 1, 0, 0, 0, 1]]), ([1, 1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 0, 1, 0, 2, 0, 1], [0, 0, 0,
  1, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 1, 2], [0, 0, 0, 2, 0, 2, 0, 1], [0, 0, 0, 2, 1, 1, 0, 1],
  [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1, 1, 1, 1, 2], [0, 0, 1, 1, 1, 2, 0, 2], [0, 0, 1, 2, 0, 1,
  0, 1], [0, 1, 0, 1, 1, 0, 0, 1], [0, 1, 0, 2, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 1], [0, 1, 1,
  2, 0, 0, 0, 1], [1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 2, 0, 1, 0, 1], [1, 0, 0, 2, 1, 0, 0, 1],
  [1, 0, 1, 1, 0, 0, 0, 1], [1, 0, 1, 2, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 1, 0,
  0, 0, 1, 1, 1], [0, 1, 0, 0, 0, 2, 0, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1],
  [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1,
  1, 1], [1, 0, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0,
  1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1]]),
  ([0, 0, 1, 1, 1, 1, 1, -2, 1], [[0, 1, 0, 1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, 1, -2, 1], [[0,
  0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 1, 0, 2, 0, 1], [0, 1, 0, 0, 1, 2, 0, 1], [0, 1, 1, 0, 0, 2, 0,
  1], [1, 0, 0, 0, 1, 2, 0, 1], [1, 0, 0, 1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1]]), ([0, 0, 1,
  0, 1, 0, 1, -1, 1], [])]
theorem ok77 : FacetFamily.Ok 7 (A77.map fun a => (a, 1)) U77 ![30, 46, 64, 64, 64, 64, 48] 101 4
  S77 :=
  by decide +kernel
/-- The facet family of the class 77. -/
noncomputable def F77 : FacetFamily 7 := FacetFamily.ofCheck (A77.map fun a => (a, 1)) U77 _ _ 4
  S77 ok77
/-- The packed raises of the exponents. -/
def As77 : List ℕ := [(nat_lit 19423093344344121261686800), (nat_lit 1289206050124683641094161),
  (nat_lit
  2498131874543152418258960), (nat_lit 19498651212873874901372944), (nat_lit
  1364763918654437280780305), (nat_lit 19427815715630757493932304), (nat_lit
  1293928421411319873339665), (nat_lit 19347830628504690584715280), (nat_lit
  1213943334285252964122641), (nat_lit 2422869158703721741287440), (nat_lit
  80575378396537826643986), (nat_lit 19423388497034444224401424), (nat_lit
  1289501202815006603808785), (nat_lit 156133246926291466330130), (nat_lit
  19352552999791326816960784), (nat_lit 1218665705571889196368145), (nat_lit
  85297749683174058889490), (nat_lit 19348125781195013547429904), (nat_lit
  1214238486975575926837265), (nat_lit 80870531086860789358610), (nat_lit
  19418389424322823836401680), (nat_lit 1284502130103386215809041), (nat_lit
  2493427954521854992973840), (nat_lit 19493947292852577476087824), (nat_lit
  1360059998633139855495185), (nat_lit 80298676971553670889746), (nat_lit
  19423111795609460068647184), (nat_lit 1289224501390022448054545), (nat_lit
  155856545501307310575890), (nat_lit 85021048258189903135250), (nat_lit
  19343126708483393159430160), (nat_lit 1209239414263955538837521), (nat_lit
  2418165238682424316002320), (nat_lit 75871458375240401358866), (nat_lit
  19418684577013146799116304), (nat_lit 1284797282793709178523665), (nat_lit
  151429326904994041045010), (nat_lit 5035961132122993918226), (nat_lit
  19347849079770029391675664), (nat_lit 1213961785550591771083025), (nat_lit
  80593829661876633604370), (nat_lit 9758332418759226163730), (nat_lit
  19343421861173716122144784), (nat_lit 1209534566954278501552145), (nat_lit
  76166611065563364073490), (nat_lit 5331113822445956632850), (nat_lit
  19418407875588162643362064), (nat_lit 1284520581368725022769425), (nat_lit
  80317128236892477850130), (nat_lit 19343145159748731966390544), (nat_lit
  1209257865529294345797905), (nat_lit 75889909640579208319250), (nat_lit 5054412397461800878610),
  (nat_lit 19418372130782824927072256), (nat_lit 1284484836563387306479617), (nat_lit
  2493410660981856083644416), (nat_lit 19493929999312578566758400), (nat_lit
  1360042705093140946165761), (nat_lit 19347536633539707519631616), (nat_lit
  1213649339320269899038977), (nat_lit 2422575163738738676203776), (nat_lit
  80281383431554761560322), (nat_lit 19423094502069461159317760), (nat_lit
  1289207207850023538725121), (nat_lit 155839251961308401246466), (nat_lit
  19352259004826343751877120), (nat_lit 1218371710606906131284481), (nat_lit
  85003754718190993805826), (nat_lit 19343109414943394250100736), (nat_lit
  1209222120723956629508097), (nat_lit 2418147945142425406672896), (nat_lit
  75854164835241492029442), (nat_lit 19418667283473147889786880), (nat_lit
  1284779989253710269194241), (nat_lit 151412033364995131715586), (nat_lit
  19347831786230030482346240), (nat_lit 1213944492010592861753601), (nat_lit
  80576536121877724274946), (nat_lit 19343404567633717212815360), (nat_lit
  1209517273414279592222721), (nat_lit 76149317525564454744066), (nat_lit
  19342832713518410094346496), (nat_lit 1208945419298972473753857), (nat_lit
  2417871243717441250918656), (nat_lit 19418390582048163734032640), (nat_lit
  1284503287828726113440001), (nat_lit 4741966167139928834562), (nat_lit
  19347555084805046326592000), (nat_lit 1213667790585608705999361), (nat_lit
  80299834696893568520706), (nat_lit 9464337453776161080066), (nat_lit 314747570826659303682),
  (nat_lit 19343127866208733057061120), (nat_lit 1209240571989295436468481), (nat_lit
  75872616100580298989826), (nat_lit 5037118857462891549186), (nat_lit 609900261149622018306),
  (nat_lit 19342851164783748901306880), (nat_lit 1208963870564311280714241), (nat_lit
  4760417432478735794946), (nat_lit 333198836165466264066)]
/-- The packed raises of all exponents. -/
def Es77 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 19423093344344121261686800)), ((nat_lit 0),
  (nat_lit
  1289206050124683641094161)), ((nat_lit 0), (nat_lit 2498131874543152418258960)), ((nat_lit 0),
  (nat_lit 19498651212873874901372944)), ((nat_lit 0), (nat_lit 1364763918654437280780305)),
  ((nat_lit 0), (nat_lit 19427815715630757493932304)), ((nat_lit 0), (nat_lit
  1293928421411319873339665)), ((nat_lit 0), (nat_lit 19347830628504690584715280)), ((nat_lit 0),
  (nat_lit 1213943334285252964122641)), ((nat_lit 0), (nat_lit 2422869158703721741287440)),
  ((nat_lit 0), (nat_lit 80575378396537826643986)), ((nat_lit 0), (nat_lit
  19423388497034444224401424)), ((nat_lit 0), (nat_lit 1289501202815006603808785)), ((nat_lit 0),
  (nat_lit 156133246926291466330130)), ((nat_lit 0), (nat_lit 19352552999791326816960784)),
  ((nat_lit 0), (nat_lit 1218665705571889196368145)), ((nat_lit 0), (nat_lit
  85297749683174058889490)), ((nat_lit 0), (nat_lit 19348125781195013547429904)), ((nat_lit 0),
  (nat_lit 1214238486975575926837265)), ((nat_lit 0), (nat_lit 80870531086860789358610)),
  ((nat_lit 0), (nat_lit 19418389424322823836401680)), ((nat_lit 0), (nat_lit
  1284502130103386215809041)), ((nat_lit 0), (nat_lit 2493427954521854992973840)), ((nat_lit 0),
  (nat_lit 19493947292852577476087824)), ((nat_lit 0), (nat_lit 1360059998633139855495185)),
  ((nat_lit 0), (nat_lit 80298676971553670889746)), ((nat_lit 0), (nat_lit
  19423111795609460068647184)), ((nat_lit 0), (nat_lit 1289224501390022448054545)), ((nat_lit 0),
  (nat_lit 155856545501307310575890)), ((nat_lit 0), (nat_lit 85021048258189903135250)), ((nat_lit
  0), (nat_lit 19343126708483393159430160)), ((nat_lit 0), (nat_lit 1209239414263955538837521)),
  ((nat_lit 0), (nat_lit 2418165238682424316002320)), ((nat_lit 0), (nat_lit
  75871458375240401358866)), ((nat_lit 0), (nat_lit 19418684577013146799116304)), ((nat_lit 0),
  (nat_lit 1284797282793709178523665)), ((nat_lit 0), (nat_lit 151429326904994041045010)),
  ((nat_lit 0), (nat_lit 5035961132122993918226)), ((nat_lit 0), (nat_lit
  19347849079770029391675664)), ((nat_lit 0), (nat_lit 1213961785550591771083025)), ((nat_lit 0),
  (nat_lit 80593829661876633604370)), ((nat_lit 0), (nat_lit 9758332418759226163730)), ((nat_lit
  0), (nat_lit 19343421861173716122144784)), ((nat_lit 0), (nat_lit 1209534566954278501552145)),
  ((nat_lit 0), (nat_lit 76166611065563364073490)), ((nat_lit 0), (nat_lit
  5331113822445956632850)), ((nat_lit 0), (nat_lit 19418407875588162643362064)), ((nat_lit 0),
  (nat_lit 1284520581368725022769425)), ((nat_lit 0), (nat_lit 80317128236892477850130)),
  ((nat_lit 0), (nat_lit 19343145159748731966390544)), ((nat_lit 0), (nat_lit
  1209257865529294345797905)), ((nat_lit 0), (nat_lit 75889909640579208319250)), ((nat_lit 0),
  (nat_lit 5054412397461800878610)), ((nat_lit 0), (nat_lit 19418372130782824927072256)),
  ((nat_lit 0), (nat_lit 1284484836563387306479617)), ((nat_lit 0), (nat_lit
  2493410660981856083644416)), ((nat_lit 0), (nat_lit 19493929999312578566758400)), ((nat_lit 0),
  (nat_lit 1360042705093140946165761)), ((nat_lit 0), (nat_lit 19347536633539707519631616)),
  ((nat_lit 0), (nat_lit 1213649339320269899038977)), ((nat_lit 0), (nat_lit
  2422575163738738676203776)), ((nat_lit 0), (nat_lit 80281383431554761560322)), ((nat_lit 0),
  (nat_lit 19423094502069461159317760)), ((nat_lit 0), (nat_lit 1289207207850023538725121)),
  ((nat_lit 0), (nat_lit 155839251961308401246466)), ((nat_lit 0), (nat_lit
  19352259004826343751877120)), ((nat_lit 0), (nat_lit 1218371710606906131284481)), ((nat_lit 0),
  (nat_lit 85003754718190993805826)), ((nat_lit 0), (nat_lit 19343109414943394250100736)),
  ((nat_lit 0), (nat_lit 1209222120723956629508097)), ((nat_lit 0), (nat_lit
  2418147945142425406672896)), ((nat_lit 0), (nat_lit 75854164835241492029442)), ((nat_lit 0),
  (nat_lit 19418667283473147889786880)), ((nat_lit 0), (nat_lit 1284779989253710269194241)),
  ((nat_lit 0), (nat_lit 151412033364995131715586)), ((nat_lit 0), (nat_lit
  19347831786230030482346240)), ((nat_lit 0), (nat_lit 1213944492010592861753601)), ((nat_lit 0),
  (nat_lit 80576536121877724274946)), ((nat_lit 0), (nat_lit 19343404567633717212815360)),
  ((nat_lit 0), (nat_lit 1209517273414279592222721)), ((nat_lit 0), (nat_lit
  76149317525564454744066)), ((nat_lit 0), (nat_lit 19342832713518410094346496)), ((nat_lit 0),
  (nat_lit 1208945419298972473753857)), ((nat_lit 0), (nat_lit 2417871243717441250918656)),
  ((nat_lit 0), (nat_lit 19418390582048163734032640)), ((nat_lit 0), (nat_lit
  1284503287828726113440001)), ((nat_lit 0), (nat_lit 4741966167139928834562)), ((nat_lit 0),
  (nat_lit 19347555084805046326592000)), ((nat_lit 0), (nat_lit 1213667790585608705999361)),
  ((nat_lit 0), (nat_lit 80299834696893568520706)), ((nat_lit 0), (nat_lit
  9464337453776161080066)), ((nat_lit 0), (nat_lit 314747570826659303682)), ((nat_lit 0), (nat_lit
  19343127866208733057061120)), ((nat_lit 0), (nat_lit 1209240571989295436468481)), ((nat_lit 0),
  (nat_lit 75872616100580298989826)), ((nat_lit 0), (nat_lit 5037118857462891549186)), ((nat_lit
  0), (nat_lit 609900261149622018306)), ((nat_lit 0), (nat_lit 19342851164783748901306880)),
  ((nat_lit 0), (nat_lit 1208963870564311280714241)), ((nat_lit 0), (nat_lit
  4760417432478735794946)), ((nat_lit 0), (nat_lit 333198836165466264066)), ((nat_lit 268435456),
  (nat_lit 19418370977861324631969808)), ((nat_lit 268435456), (nat_lit
  1284483683641887011377169)), ((nat_lit 268435456), (nat_lit 2493409508060355788541968)),
  ((nat_lit 268435456), (nat_lit 19493928846391078271655952)), ((nat_lit 268435456), (nat_lit
  1360041552171640651063313)), ((nat_lit 268435456), (nat_lit 19347535480618207224529168)),
  ((nat_lit 268435456), (nat_lit 1213648186398769603936529)), ((nat_lit 268435456), (nat_lit
  2422574010817238381101328)), ((nat_lit 268435456), (nat_lit 80280230510054466457874)), ((nat_lit
  268435456), (nat_lit 19423093349147960864215312)), ((nat_lit 268435456), (nat_lit
  1289206054928523243622673)), ((nat_lit 268435456), (nat_lit 155838099039808106144018)),
  ((nat_lit 268435456), (nat_lit 19352257851904843456774672)), ((nat_lit 268435456), (nat_lit
  1218370557685405836182033)), ((nat_lit 268435456), (nat_lit 85002601796690698703378)), ((nat_lit
  268435456), (nat_lit 19343108262021893954998288)), ((nat_lit 268435456), (nat_lit
  1209220967802456334405649)), ((nat_lit 268435456), (nat_lit 2418146792220925111570448)),
  ((nat_lit 268435456), (nat_lit 75853011913741196926994)), ((nat_lit 268435456), (nat_lit
  19418666130551647594684432)), ((nat_lit 268435456), (nat_lit 1284778836332209974091793)),
  ((nat_lit 268435456), (nat_lit 151410880443494836613138)), ((nat_lit 268435456), (nat_lit
  5017514670623789486354)), ((nat_lit 268435456), (nat_lit 19347830633308530187243792)), ((nat_lit
  268435456), (nat_lit 1213943339089092566651153)), ((nat_lit 268435456), (nat_lit
  80575383200377429172498)), ((nat_lit 268435456), (nat_lit 9739885957260021731858)), ((nat_lit
  268435456), (nat_lit 19343403414712216917712912)), ((nat_lit 268435456), (nat_lit
  1209516120492779297120273)), ((nat_lit 268435456), (nat_lit 76148164604064159641618)), ((nat_lit
  268435456), (nat_lit 5312667360946752200978)), ((nat_lit 268435456), (nat_lit
  19342831560596909799244048)), ((nat_lit 268435456), (nat_lit 1208944266377472178651409)),
  ((nat_lit 268435456), (nat_lit 2417870090795940955816208)), ((nat_lit 268435456), (nat_lit
  75576310488757041172754)), ((nat_lit 268435456), (nat_lit 19418389429126663438930192)),
  ((nat_lit 268435456), (nat_lit 1284502134907225818337553)), ((nat_lit 268435456), (nat_lit
  151134179018510680858898)), ((nat_lit 268435456), (nat_lit 4740813245639633732114)), ((nat_lit
  268435456), (nat_lit 19347553931883546031489552)), ((nat_lit 268435456), (nat_lit
  1213666637664108410896913)), ((nat_lit 268435456), (nat_lit 80298681775393273418258)), ((nat_lit
  268435456), (nat_lit 9463184532275865977618)), ((nat_lit 268435456), (nat_lit
  313594649326364201234)), ((nat_lit 268435456), (nat_lit 19343126713287232761958672)), ((nat_lit
  268435456), (nat_lit 1209239419067795141366033)), ((nat_lit 268435456), (nat_lit
  75871463179080003887378)), ((nat_lit 268435456), (nat_lit 5035965935962596446738)), ((nat_lit
  268435456), (nat_lit 608747339649326915858)), ((nat_lit 268435456), (nat_lit
  19342850011862248606204432)), ((nat_lit 268435456), (nat_lit 1208962717642810985611793)),
  ((nat_lit 268435456), (nat_lit 75594761754095848133138)), ((nat_lit 268435456), (nat_lit
  4759264510978440692498)), ((nat_lit 268435456), (nat_lit 332045914665171161618)), ((nat_lit
  268435456), (nat_lit 19342814267056910889914624)), ((nat_lit 268435456), (nat_lit
  1208926972837473269321985)), ((nat_lit 268435456), (nat_lit 2417852797255942046486784)),
  ((nat_lit 268435456), (nat_lit 75559016948758131843330)), ((nat_lit 268435456), (nat_lit
  19418372135586664529600768)), ((nat_lit 268435456), (nat_lit 1284484841367226909008129)),
  ((nat_lit 268435456), (nat_lit 151116885478511771529474)), ((nat_lit 268435456), (nat_lit
  4723519705640724402690)), ((nat_lit 268435456), (nat_lit 19347536638343547122160128)), ((nat_lit
  268435456), (nat_lit 1213649344124109501567489)), ((nat_lit 268435456), (nat_lit
  80281388235394364088834)), ((nat_lit 268435456), (nat_lit 9445890992276956648194)), ((nat_lit
  268435456), (nat_lit 296301109327454871810)), ((nat_lit 268435456), (nat_lit
  19343109419747233852629248)), ((nat_lit 268435456), (nat_lit 1209222125527796232036609)),
  ((nat_lit 268435456), (nat_lit 75854169639081094557954)), ((nat_lit 268435456), (nat_lit
  5018672395963687117314)), ((nat_lit 268435456), (nat_lit 591453799650417586434)), ((nat_lit
  268435456), (nat_lit 19599684343299117570)), ((nat_lit 268435456), (nat_lit
  19342832718322249696875008)), ((nat_lit 268435456), (nat_lit 1208945424102812076282369)),
  ((nat_lit 268435456), (nat_lit 75577468214096938803714)), ((nat_lit 268435456), (nat_lit
  4741970970979531363074)), ((nat_lit 268435456), (nat_lit 314752374666261832194)), ((nat_lit
  268435456), (nat_lit 38050949682106077954)), ((nat_lit 536870912), (nat_lit
  19342813114135410594812176)), ((nat_lit 536870912), (nat_lit 1208925819915972974219537)),
  ((nat_lit 536870912), (nat_lit 2417851644334441751384336)), ((nat_lit 536870912), (nat_lit
  75557864027257836740882)), ((nat_lit 536870912), (nat_lit 19418370982665164234498320)),
  ((nat_lit 536870912), (nat_lit 1284483688445726613905681)), ((nat_lit 536870912), (nat_lit
  151115732557011476427026)), ((nat_lit 536870912), (nat_lit 4722366784140429300242)), ((nat_lit
  536870912), (nat_lit 19347535485422046827057680)), ((nat_lit 536870912), (nat_lit
  1213648191202609206465041)), ((nat_lit 536870912), (nat_lit 80280235313894068986386)), ((nat_lit
  536870912), (nat_lit 9444738070776661545746)), ((nat_lit 536870912), (nat_lit
  295148187827159769362)), ((nat_lit 536870912), (nat_lit 19343108266825733557526800)), ((nat_lit
  536870912), (nat_lit 1209220972606295936934161)), ((nat_lit 536870912), (nat_lit
  75853016717580799455506)), ((nat_lit 536870912), (nat_lit 5017519474463392014866)), ((nat_lit
  536870912), (nat_lit 590300878150122483986)), ((nat_lit 536870912), (nat_lit
  18446762843004015122)), ((nat_lit 536870912), (nat_lit 19342831565400749401772560)), ((nat_lit
  536870912), (nat_lit 1208944271181311781179921)), ((nat_lit 536870912), (nat_lit
  75576315292596643701266)), ((nat_lit 536870912), (nat_lit 4740818049479236260626)), ((nat_lit
  536870912), (nat_lit 313599453165966729746)), ((nat_lit 536870912), (nat_lit
  36898028181810975506)), ((nat_lit 536870912), (nat_lit 19342814271860750492443136)), ((nat_lit
  536870912), (nat_lit 1208926977641312871850497)), ((nat_lit 536870912), (nat_lit
  75559021752597734371842)), ((nat_lit 536870912), (nat_lit 4723524509480326931202)), ((nat_lit
  536870912), (nat_lit 296305913167057400322)), ((nat_lit 536870912), (nat_lit
  19604488182901646082)), ((nat_lit 805306368), (nat_lit 19342813118939250197340688)), ((nat_lit
  805306368), (nat_lit 1208925824719812576748049)), ((nat_lit 805306368), (nat_lit
  75557868831097439269394)), ((nat_lit 805306368), (nat_lit 4722371587980031828754)), ((nat_lit
  805306368), (nat_lit 295152991666762297874)), ((nat_lit 805306368), (nat_lit
  18451566682606543634))]
/-- The packed raises of the exponents of numerators. -/
def Et77 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 19418370977861324631969808)), ((nat_lit
  268435456), (nat_lit
  1284483683641887011377169)), ((nat_lit 268435456), (nat_lit 2493409508060355788541968)),
  ((nat_lit 268435456), (nat_lit 19493928846391078271655952)), ((nat_lit 268435456), (nat_lit
  1360041552171640651063313)), ((nat_lit 268435456), (nat_lit 19347535480618207224529168)),
  ((nat_lit 268435456), (nat_lit 1213648186398769603936529)), ((nat_lit 268435456), (nat_lit
  2422574010817238381101328)), ((nat_lit 268435456), (nat_lit 80280230510054466457874)), ((nat_lit
  268435456), (nat_lit 19423093349147960864215312)), ((nat_lit 268435456), (nat_lit
  1289206054928523243622673)), ((nat_lit 268435456), (nat_lit 155838099039808106144018)),
  ((nat_lit 268435456), (nat_lit 19352257851904843456774672)), ((nat_lit 268435456), (nat_lit
  1218370557685405836182033)), ((nat_lit 268435456), (nat_lit 85002601796690698703378)), ((nat_lit
  268435456), (nat_lit 19343108262021893954998288)), ((nat_lit 268435456), (nat_lit
  1209220967802456334405649)), ((nat_lit 268435456), (nat_lit 2418146792220925111570448)),
  ((nat_lit 268435456), (nat_lit 75853011913741196926994)), ((nat_lit 268435456), (nat_lit
  19418666130551647594684432)), ((nat_lit 268435456), (nat_lit 1284778836332209974091793)),
  ((nat_lit 268435456), (nat_lit 151410880443494836613138)), ((nat_lit 268435456), (nat_lit
  5017514670623789486354)), ((nat_lit 268435456), (nat_lit 19347830633308530187243792)), ((nat_lit
  268435456), (nat_lit 1213943339089092566651153)), ((nat_lit 268435456), (nat_lit
  80575383200377429172498)), ((nat_lit 268435456), (nat_lit 9739885957260021731858)), ((nat_lit
  268435456), (nat_lit 19343403414712216917712912)), ((nat_lit 268435456), (nat_lit
  1209516120492779297120273)), ((nat_lit 268435456), (nat_lit 76148164604064159641618)), ((nat_lit
  268435456), (nat_lit 5312667360946752200978)), ((nat_lit 268435456), (nat_lit
  19342831560596909799244048)), ((nat_lit 268435456), (nat_lit 1208944266377472178651409)),
  ((nat_lit 268435456), (nat_lit 2417870090795940955816208)), ((nat_lit 268435456), (nat_lit
  75576310488757041172754)), ((nat_lit 268435456), (nat_lit 19418389429126663438930192)),
  ((nat_lit 268435456), (nat_lit 1284502134907225818337553)), ((nat_lit 268435456), (nat_lit
  151134179018510680858898)), ((nat_lit 268435456), (nat_lit 4740813245639633732114)), ((nat_lit
  268435456), (nat_lit 19347553931883546031489552)), ((nat_lit 268435456), (nat_lit
  1213666637664108410896913)), ((nat_lit 268435456), (nat_lit 80298681775393273418258)), ((nat_lit
  268435456), (nat_lit 9463184532275865977618)), ((nat_lit 268435456), (nat_lit
  313594649326364201234)), ((nat_lit 268435456), (nat_lit 19343126713287232761958672)), ((nat_lit
  268435456), (nat_lit 1209239419067795141366033)), ((nat_lit 268435456), (nat_lit
  75871463179080003887378)), ((nat_lit 268435456), (nat_lit 5035965935962596446738)), ((nat_lit
  268435456), (nat_lit 608747339649326915858)), ((nat_lit 268435456), (nat_lit
  19342850011862248606204432)), ((nat_lit 268435456), (nat_lit 1208962717642810985611793)),
  ((nat_lit 268435456), (nat_lit 75594761754095848133138)), ((nat_lit 268435456), (nat_lit
  4759264510978440692498)), ((nat_lit 268435456), (nat_lit 332045914665171161618)), ((nat_lit
  268435456), (nat_lit 19342814267056910889914624)), ((nat_lit 268435456), (nat_lit
  1208926972837473269321985)), ((nat_lit 268435456), (nat_lit 2417852797255942046486784)),
  ((nat_lit 268435456), (nat_lit 75559016948758131843330)), ((nat_lit 268435456), (nat_lit
  19418372135586664529600768)), ((nat_lit 268435456), (nat_lit 1284484841367226909008129)),
  ((nat_lit 268435456), (nat_lit 151116885478511771529474)), ((nat_lit 268435456), (nat_lit
  4723519705640724402690)), ((nat_lit 268435456), (nat_lit 19347536638343547122160128)), ((nat_lit
  268435456), (nat_lit 1213649344124109501567489)), ((nat_lit 268435456), (nat_lit
  80281388235394364088834)), ((nat_lit 268435456), (nat_lit 9445890992276956648194)), ((nat_lit
  268435456), (nat_lit 296301109327454871810)), ((nat_lit 268435456), (nat_lit
  19343109419747233852629248)), ((nat_lit 268435456), (nat_lit 1209222125527796232036609)),
  ((nat_lit 268435456), (nat_lit 75854169639081094557954)), ((nat_lit 268435456), (nat_lit
  5018672395963687117314)), ((nat_lit 268435456), (nat_lit 591453799650417586434)), ((nat_lit
  268435456), (nat_lit 19599684343299117570)), ((nat_lit 268435456), (nat_lit
  19342832718322249696875008)), ((nat_lit 268435456), (nat_lit 1208945424102812076282369)),
  ((nat_lit 268435456), (nat_lit 75577468214096938803714)), ((nat_lit 268435456), (nat_lit
  4741970970979531363074)), ((nat_lit 268435456), (nat_lit 314752374666261832194)), ((nat_lit
  268435456), (nat_lit 38050949682106077954)), ((nat_lit 536870912), (nat_lit
  19342813114135410594812176)), ((nat_lit 536870912), (nat_lit 1208925819915972974219537)),
  ((nat_lit 536870912), (nat_lit 2417851644334441751384336)), ((nat_lit 536870912), (nat_lit
  75557864027257836740882)), ((nat_lit 536870912), (nat_lit 19418370982665164234498320)),
  ((nat_lit 536870912), (nat_lit 1284483688445726613905681)), ((nat_lit 536870912), (nat_lit
  151115732557011476427026)), ((nat_lit 536870912), (nat_lit 4722366784140429300242)), ((nat_lit
  536870912), (nat_lit 19347535485422046827057680)), ((nat_lit 536870912), (nat_lit
  1213648191202609206465041)), ((nat_lit 536870912), (nat_lit 80280235313894068986386)), ((nat_lit
  536870912), (nat_lit 9444738070776661545746)), ((nat_lit 536870912), (nat_lit
  295148187827159769362)), ((nat_lit 536870912), (nat_lit 19343108266825733557526800)), ((nat_lit
  536870912), (nat_lit 1209220972606295936934161)), ((nat_lit 536870912), (nat_lit
  75853016717580799455506)), ((nat_lit 536870912), (nat_lit 5017519474463392014866)), ((nat_lit
  536870912), (nat_lit 590300878150122483986)), ((nat_lit 536870912), (nat_lit
  18446762843004015122)), ((nat_lit 536870912), (nat_lit 19342831565400749401772560)), ((nat_lit
  536870912), (nat_lit 1208944271181311781179921)), ((nat_lit 536870912), (nat_lit
  75576315292596643701266)), ((nat_lit 536870912), (nat_lit 4740818049479236260626)), ((nat_lit
  536870912), (nat_lit 313599453165966729746)), ((nat_lit 536870912), (nat_lit
  36898028181810975506)), ((nat_lit 536870912), (nat_lit 19342814271860750492443136)), ((nat_lit
  536870912), (nat_lit 1208926977641312871850497)), ((nat_lit 536870912), (nat_lit
  75559021752597734371842)), ((nat_lit 536870912), (nat_lit 4723524509480326931202)), ((nat_lit
  536870912), (nat_lit 296305913167057400322)), ((nat_lit 536870912), (nat_lit
  19604488182901646082)), ((nat_lit 805306368), (nat_lit 19342813118939250197340688)), ((nat_lit
  805306368), (nat_lit 1208925824719812576748049)), ((nat_lit 805306368), (nat_lit
  75557868831097439269394)), ((nat_lit 805306368), (nat_lit 4722371587980031828754)), ((nat_lit
  805306368), (nat_lit 295152991666762297874)), ((nat_lit 805306368), (nat_lit
  18451566682606543634))]
/-- The rows as pairs of natural numbers. -/
def V77 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C77 : Cols := ⟨[(nat_lit 1645504557321206042153576748442437363679543691630973274892009470),
  (nat_lit
  1606938044258990274149527977428021299330028991176204378701823), (nat_lit
  1569275433846668798524832442660613410669840587506212405248), (nat_lit
  1532495540864496424243433884607968044510012829259005952), (nat_lit
  1496577675234410472028090099066438853373437092560896), (nat_lit
  1461500244895458775798946124439994284105398222848), (nat_lit
  1425855258591046739753884868474353514731011072), (nat_lit
  5571100250176194397031614493925825322157058), (nat_lit
  1362459995022643153808389435034723942400)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  19342813118637906397757438), (nat_lit 1208925824418468777164799), (nat_lit
  75557868529753639686144), (nat_lit 4722371286636232245504), (nat_lit 295152690322962714624),
  (nat_lit 18451265338806960384), (nat_lit 1157725339897630960), (nat_lit 0), (nat_lit
  4803839602528512)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 14110175008002286), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
