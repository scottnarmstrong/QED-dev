/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 79 to 79 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 79: 7 lines -/

/-- The exponents of the class 79. -/
noncomputable def A79 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit
  69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424), (nat_lit
  1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit
  1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1114113), (nat_lit 1114114), (nat_lit
  1114128), (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit
  1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1118464), (nat_lit
  1179649), (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097409), (nat_lit
  2097424), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit
  2166784), (nat_lit 16777473), (nat_lit 16777474), (nat_lit 16777488), (nat_lit 16777489),
  (nat_lit 16777504), (nat_lit 16781313), (nat_lit 16781314), (nat_lit 16781328), (nat_lit
  16781329), (nat_lit 16781344), (nat_lit 16781568), (nat_lit 16781569), (nat_lit 16781584),
  (nat_lit 16842753), (nat_lit 16842754), (nat_lit 16842768), (nat_lit 16842769), (nat_lit
  16842784), (nat_lit 16843008), (nat_lit 16843009), (nat_lit 16843024), (nat_lit 16846849),
  (nat_lit 16846864), (nat_lit 16847104), (nat_lit 16908289), (nat_lit 16908304), (nat_lit
  16908544), (nat_lit 17825793), (nat_lit 17825794), (nat_lit 17825808), (nat_lit 17825809),
  (nat_lit 17825824), (nat_lit 17826049), (nat_lit 17826064), (nat_lit 17829888), (nat_lit
  17829889), (nat_lit 17829904), (nat_lit 17830144), (nat_lit 17891328), (nat_lit 17891329),
  (nat_lit 17891344), (nat_lit 17891584), (nat_lit 17895424), (nat_lit 17956864), (nat_lit
  18874369), (nat_lit 18874384), (nat_lit 18878464), (nat_lit 18939904), (nat_lit 33554689),
  (nat_lit 33554704), (nat_lit 33558529), (nat_lit 33558544), (nat_lit 33558784), (nat_lit
  33619969), (nat_lit 33619984), (nat_lit 33620224), (nat_lit 34603009), (nat_lit 34603024),
  (nat_lit 34607104), (nat_lit 34668544)].map (digsK 7)
/-- The exponents of the class 79 with the total power of the variables off the face, packed. -/
def tE79 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  .leaf)) (nat_lit 69634) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69648) (nat_lit 0)
  .leaf) (nat_lit 69649) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf)) (nat_lit
  69888) (nat_lit 0) (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) .leaf))) (nat_lit 135169) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) (.node .leaf (nat_lit 1048833) (nat_lit
  0) .leaf)) (nat_lit 1048834) (nat_lit 0) (.node (.node .leaf (nat_lit 1048848) (nat_lit 0)
  .leaf) (nat_lit 1048849) (nat_lit 0) .leaf)) (nat_lit 1048864) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit
  1052944) (nat_lit 0) (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114)
  (nat_lit 0) .leaf)))) (nat_lit 1114128) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) (.node .leaf (nat_lit
  1114368) (nat_lit 0) .leaf)) (nat_lit 1114369) (nat_lit 0) (.node (.node .leaf (nat_lit 1114384)
  (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf)
  (nat_lit 1179649) (nat_lit 0) (.node (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit
  1179904) (nat_lit 0) .leaf))) (nat_lit 1183744) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0) (.node .leaf (nat_lit
  2101504) (nat_lit 0) .leaf)) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit 16777474) (nat_lit 0) .leaf)
  (nat_lit 16777488) (nat_lit 0) (.node (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf)
  (nat_lit 16777504) (nat_lit 0) .leaf))))) (nat_lit 16781313) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16781314) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0)
  (.node .leaf (nat_lit 16781329) (nat_lit 0) .leaf)) (nat_lit 16781344) (nat_lit 0) (.node (.node
  .leaf (nat_lit 16781568) (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) .leaf)) (nat_lit
  16781584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit
  16842754) (nat_lit 0) (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf)) (nat_lit 16842769)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008)
  (nat_lit 0) .leaf))) (nat_lit 16843009) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16843024) (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit 0) (.node .leaf (nat_lit 16846864)
  (nat_lit 0) .leaf)) (nat_lit 16847104) (nat_lit 0) (.node (.node .leaf (nat_lit 16908289)
  (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0) .leaf)) (nat_lit 16908544) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf) (nat_lit 17825794) (nat_lit 0) .leaf)
  (nat_lit 17825808) (nat_lit 0) (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf)
  (nat_lit 17825824) (nat_lit 0) .leaf)))) (nat_lit 17826049) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) (.node
  .leaf (nat_lit 17829889) (nat_lit 0) .leaf)) (nat_lit 17829904) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) .leaf)) (nat_lit 17891329)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584)
  (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node (.node .leaf (nat_lit 17956864)
  (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) .leaf))) (nat_lit 18874384) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0)
  (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf)) (nat_lit 33554704) (nat_lit 0) (.node (.node
  .leaf (nat_lit 33558529) (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0) .leaf)) (nat_lit
  33558784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit
  33619984) (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node (.node .leaf (nat_lit
  34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) .leaf)))))) (nat_lit 34607104)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 34668544) (nat_lit
  0) .leaf) (nat_lit 268435713) (nat_lit 0) (.node .leaf (nat_lit 268435714) (nat_lit 0) .leaf))
  (nat_lit 268435728) (nat_lit 0) (.node (.node .leaf (nat_lit 268435729) (nat_lit 0) .leaf)
  (nat_lit 268435744) (nat_lit 0) .leaf)) (nat_lit 268439553) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 268439554) (nat_lit 0) .leaf) (nat_lit 268439568) (nat_lit 0) (.node .leaf
  (nat_lit 268439569) (nat_lit 0) .leaf)) (nat_lit 268439584) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268439808) (nat_lit 0) .leaf) (nat_lit 268439809) (nat_lit 0) .leaf))) (nat_lit
  268500993) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 268500994) (nat_lit 0) .leaf)
  (nat_lit 268501008) (nat_lit 0) (.node .leaf (nat_lit 268501009) (nat_lit 0) .leaf)) (nat_lit
  268501024) (nat_lit 0) (.node (.node .leaf (nat_lit 268501248) (nat_lit 0) .leaf) (nat_lit
  268501249) (nat_lit 0) .leaf)) (nat_lit 268501264) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 268505088) (nat_lit 0) .leaf) (nat_lit 268505089) (nat_lit 0) .leaf) (nat_lit
  268505104) (nat_lit 0) (.node (.node .leaf (nat_lit 268566529) (nat_lit 0) .leaf) (nat_lit
  268566544) (nat_lit 0) .leaf)))) (nat_lit 268566784) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 268570624) (nat_lit 0) .leaf) (nat_lit 269484033) (nat_lit 0) (.node .leaf
  (nat_lit 269484034) (nat_lit 0) .leaf)) (nat_lit 269484048) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269484049) (nat_lit 0) .leaf) (nat_lit 269484064) (nat_lit 0) .leaf)) (nat_lit
  269484288) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269484289) (nat_lit 0) .leaf)
  (nat_lit 269488128) (nat_lit 0) .leaf) (nat_lit 269488129) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269488144) (nat_lit 0) .leaf) (nat_lit 269549568) (nat_lit 0) .leaf))) (nat_lit
  269549569) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 269549584) (nat_lit 0) .leaf)
  (nat_lit 269553664) (nat_lit 0) (.node .leaf (nat_lit 269615104) (nat_lit 0) .leaf)) (nat_lit
  270532609) (nat_lit 0) (.node (.node .leaf (nat_lit 270532624) (nat_lit 0) .leaf) (nat_lit
  270532864) (nat_lit 0) .leaf)) (nat_lit 270536704) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 270598144) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) .leaf) (nat_lit
  285212674) (nat_lit 0) (.node (.node .leaf (nat_lit 285212688) (nat_lit 0) .leaf) (nat_lit
  285212689) (nat_lit 0) .leaf))))) (nat_lit 285212704) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 285212928) (nat_lit 0) .leaf) (nat_lit 285212929) (nat_lit 0)
  (.node .leaf (nat_lit 285216768) (nat_lit 0) .leaf)) (nat_lit 285216769) (nat_lit 0) (.node
  (.node .leaf (nat_lit 285216784) (nat_lit 0) .leaf) (nat_lit 285278208) (nat_lit 0) .leaf))
  (nat_lit 285278209) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285278224) (nat_lit 0)
  .leaf) (nat_lit 285282304) (nat_lit 0) (.node .leaf (nat_lit 285343744) (nat_lit 0) .leaf))
  (nat_lit 286261248) (nat_lit 0) (.node (.node .leaf (nat_lit 286261249) (nat_lit 0) .leaf)
  (nat_lit 286261264) (nat_lit 0) .leaf))) (nat_lit 286261504) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 286265344) (nat_lit 0) .leaf) (nat_lit 286326784) (nat_lit 0) (.node .leaf
  (nat_lit 287309824) (nat_lit 0) .leaf)) (nat_lit 301989889) (nat_lit 0) (.node (.node .leaf
  (nat_lit 301989904) (nat_lit 0) .leaf) (nat_lit 301990144) (nat_lit 0) .leaf)) (nat_lit
  301993984) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 302055424) (nat_lit 0) .leaf)
  (nat_lit 303038464) (nat_lit 0) .leaf) (nat_lit 536870913) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536870914) (nat_lit 0) .leaf) (nat_lit 536870928) (nat_lit 0) .leaf)))) (nat_lit
  536870929) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 536870944) (nat_lit 0)
  .leaf) (nat_lit 536871168) (nat_lit 0) (.node .leaf (nat_lit 536871169) (nat_lit 0) .leaf))
  (nat_lit 536875008) (nat_lit 0) (.node (.node .leaf (nat_lit 536875009) (nat_lit 0) .leaf)
  (nat_lit 536875024) (nat_lit 0) .leaf)) (nat_lit 536936448) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536936449) (nat_lit 0) .leaf) (nat_lit 536936464) (nat_lit 0) .leaf) (nat_lit
  536940544) (nat_lit 0) (.node (.node .leaf (nat_lit 537001984) (nat_lit 0) .leaf) (nat_lit
  537919489) (nat_lit 0) .leaf))) (nat_lit 537919504) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 537923584) (nat_lit 0) .leaf) (nat_lit 537985024) (nat_lit 0) (.node .leaf
  (nat_lit 553648128) (nat_lit 0) .leaf)) (nat_lit 553648129) (nat_lit 0) (.node (.node .leaf
  (nat_lit 553648144) (nat_lit 0) .leaf) (nat_lit 553652224) (nat_lit 0) .leaf)) (nat_lit
  553713664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 570425344) (nat_lit 0) .leaf)
  (nat_lit 805306369) (nat_lit 0) .leaf) (nat_lit 805306384) (nat_lit 0) (.node (.node .leaf
  (nat_lit 805310464) (nat_lit 0) .leaf) (nat_lit 805371904) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E79 : List (List ℕ) := (keysK tE79).map (digsK 8)
/-- The rows of the class 79, with the losses. -/
def U79 : List (List ℤ) := [[0, 0, -1, 0, 0, 0, 0, 1], [0, 0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 1, 0,
  1, 1, -1, 1], [0, 0, 1,
  0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 1,
  0, 0, -1, 1], [1, 1, 1, 0, 0, 1, 0, -1, 1], [1, 1, 1, 1, 0, 0, 1, -1, 1], [1, 1, 1, 1, 0, 1, 1,
  -2, 1], [1, 1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0,
  0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 79. -/
def S79 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 3, 1], [0, 0, 1, 0,
  0, 3, 0, 1], [0, 0, 1, 0, 3, 0, 0, 1], [0, 0, 1, 3, 0, 0, 0, 1], [0, 3, 1, 0, 0, 0, 0, 1], [3,
  0, 1, 0, 0, 0, 0, 1]]), ([0, 0, 1, 0, 1, 0, 1, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0,
  0, 3, 1, 1], [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 1, 3, 0, 1], [0, 0, 0, 3, 0, 0, 1, 1], [0,
  0, 0, 3, 1, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1, 1], [0, 3, 0, 0, 1, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1,
  1], [3, 0, 0, 0, 1, 0, 0, 1]]), ([0, 0, 1, 1, 1, 1, 0, -1, 1], [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0,
  0, 0, 0, 1, 3, 1], [0, 0, 0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 0, 1, 0, 0, 3, 1],
  [0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 0, 1, 1], [2, 0, 0, 0, 0, 1, 1, 1], [2, 0, 0, 1, 0, 0,
  1, 1]]), ([1, 1, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 3, 0, 1, 1], [0,
  0, 0, 1, 1, 0, 0, 1], [0, 0, 0, 1, 1, 0, 1, 2], [0, 0, 0, 1, 1, 2, 0, 1], [0, 0, 0, 1, 3, 0, 0,
  1], [0, 1, 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 1, 2, 0, 1], [0, 1, 0, 0, 3, 0, 0, 1], [1, 0, 0, 0,
  1, 0, 0, 1], [1, 0, 0, 0, 1, 2, 0, 1], [1, 0, 0, 0, 3, 0, 0, 1]]), ([0, 0, 0, -1, 0, 0, 0, 1],
  [[0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 1, 0, 0, 0, 1], [0, 0, 1, 1, 0, 0, 2, 1], [0, 0, 1, 1, 0,
  2, 0, 1], [0, 0, 1, 1, 2, 0, 0, 1], [0, 2, 0, 1, 1, 0, 0, 1], [0, 2, 1, 1, 0, 0, 0, 1], [2, 0,
  0, 1, 1, 0, 0, 1], [2, 0, 1, 1, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 0,
  1, 2, 1], [0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 0, 1, 2, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1], [0, 0,
  1, 0, 0, 2, 1, 1], [0, 0, 1, 0, 1, 0, 0, 1], [0, 0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 0, 0, 1, 1, 1],
  [0, 1, 0, 0, 0, 2, 1, 1], [0, 1, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 0, 2, 0, 1], [1, 0, 0, 0, 0, 1,
  1, 1], [1, 0, 0, 0, 0, 2, 1, 1], [1, 0, 1, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1]]), ([1, 1,
  0, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 0, 0, 1, 2, 1], [0, 1, 1, 0, 0, 0,
  2, 1], [1, 0, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 1, 1, 0, -2, 1], [[0,
  0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 0, 2, 0, 2,
  1], [0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 0,
  1, 0, 2, 1], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 2, 1], [1, 0, 0, 0, 1, 0, 2, 1], [1,
  0, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 2, 1]]), ([1, 1, 1, 0, 0, 1, 0, -1, 1], [[0, 0, 0, 0,
  2, 1, 1, 1], [0, 0, 0, 1, 1, 1, 0, 1], [0, 0, 0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 1, 0, 0, 1], [0,
  1, 0, 1, 2, 0, 0, 1], [1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 0, 1, 2, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1,
  1, -2, 1], [[0, 0, 1, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0,
  1, 0, 2, 1, 0, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 0, 2, 0, 1, 1],
  [0, 1, 0, 0, 2, 1, 0, 1], [0, 1, 0, 1, 1, 1, 1, 2], [0, 1, 1, 0, 2, 0, 0, 1], [0, 2, 0, 0, 1, 0,
  0, 1], [0, 2, 0, 0, 1, 1, 1, 2], [0, 2, 0, 0, 2, 0, 0, 1], [0, 2, 0, 1, 1, 0, 1, 2], [1, 0, 0,
  0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 2, 0, 1, 1], [1, 0, 0, 0, 2, 1, 0, 1],
  [1, 0, 0, 1, 1, 1, 1, 2], [1, 0, 1, 0, 2, 0, 0, 1], [2, 0, 0, 0, 1, 0, 0, 1], [2, 0, 0, 0, 1, 1,
  1, 2], [2, 0, 0, 0, 2, 0, 0, 1], [2, 0, 0, 1, 1, 0, 1, 2]]), ([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0,
  0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1, 1, 0, 0, 1], [0, 1, 1, 0, 0, 0, 1,
  1], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 1], [0, 2, 1, 0,
  0, 0, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1], [1,
  0, 1, 1, 0, 0, 0, 1], [2, 0, 1, 0, 0, 0, 0, 1]]), ([0, 0, 1, 1, 1, 1, 1, -2, 1], [[0, 2, 0, 0,
  1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 1, 0, 0, 0, 1, 1], [0, 2, 1, 0, 0, 1, 0, 1], [0,
  2, 1, 0, 1, 0, 0, 1], [2, 0, 0, 0, 1, 0, 1, 1], [2, 0, 0, 0, 1, 1, 0, 1], [2, 0, 1, 0, 0, 0, 1,
  1], [2, 0, 1, 0, 0, 1, 0, 1], [2, 0, 1, 0, 1, 0, 0, 1]]), ([0, 0, 0, 1, 0, 1, 1, -1, 1], [])]
theorem ok79 : FacetFamily.Ok 7 (A79.map fun a => (a, 1)) U79 ![52, 52, 47, 47, 67, 67, 72] 107 4
  S79 :=
  by decide +kernel
/-- The facet family of the class 79. -/
noncomputable def F79 : FacetFamily 7 := FacetFamily.ofCheck (A79.map fun a => (a, 1)) U79 _ _ 4
  S79 ok79
/-- The packed raises of the exponents. -/
def As79 : List ℕ := [(nat_lit 1213943334021447465107456), (nat_lit 2422869153936316613853184),
  (nat_lit
  80575378132732613820416), (nat_lit 1289501198047601762566144), (nat_lit
  156133242158886911279104), (nat_lit 1209239414282578263343105), (nat_lit
  2418165234197447412088833), (nat_lit 75871458393863412056065), (nat_lit
  1284797278308732560801793), (nat_lit 151429322420017709514753), (nat_lit
  5035961150818718191616), (nat_lit 1213961781065687866937344), (nat_lit 80593825176973015650304),
  (nat_lit 1209257861326818665172993), (nat_lit 75889905438103813885953), (nat_lit
  5054408195059120021504), (nat_lit 1213649339036669164191760), (nat_lit
  2422575158951538312937488), (nat_lit 80281383147954312904720), (nat_lit
  1289207203062823461650448), (nat_lit 155839247174108610363408), (nat_lit
  5018667327219074990336), (nat_lit 1213944487242088223736064), (nat_lit 80576531353373372449024),
  (nat_lit 1208945419297799962427409), (nat_lit 2417871239212669111173137), (nat_lit
  75577463409085111140369), (nat_lit 1284503283323954259886097), (nat_lit
  151135327435239408599057), (nat_lit 4741966166040417275920), (nat_lit
  1213667786080909566021648), (nat_lit 80299830192194714734608), (nat_lit 314747588349873225985),
  (nat_lit 1209240567503219021971713), (nat_lit 75872611614504170684673), (nat_lit
  5037114371459476820224), (nat_lit 1208963866342040364257297), (nat_lit 75595910453325512970257),
  (nat_lit 4760413210280819105808), (nat_lit 333194632590275055873), (nat_lit
  1213650492257309922820368), (nat_lit 80282536368595071533328), (nat_lit 5019820547859833618944),
  (nat_lit 1208946572518440721056017), (nat_lit 75578616629725869768977), (nat_lit
  4743119386681175904528), (nat_lit 315900808990631854593), (nat_lit 1213648258156269947326480),
  (nat_lit 2422574078071139096072208), (nat_lit 80280302267555096039440), (nat_lit
  1289206122182424244785168), (nat_lit 155838166293709393498128), (nat_lit
  1209221039578579403276545), (nat_lit 2418146859493448552022273), (nat_lit
  75853083689864551989505), (nat_lit 1284778903604733700735233), (nat_lit
  151410947716018849448193), (nat_lit 5017586446819858125056), (nat_lit
  1213943406361689006870784), (nat_lit 80575450472974155583744), (nat_lit
  1208944338417400745562129), (nat_lit 2417870158332269894307857), (nat_lit
  75576382528685894275089), (nat_lit 1284502202443555043020817), (nat_lit
  151134246554840191733777), (nat_lit 4740885285641200410640), (nat_lit
  1213666705200510349156368), (nat_lit 80298749311795497869328), (nat_lit
  1209239486622819805106433), (nat_lit 75871530734104953819393), (nat_lit 5036033491060259954944),
  (nat_lit 1208962785461641147392017), (nat_lit 75594829572926296104977), (nat_lit
  4759332329881602240528), (nat_lit 1208927044593801102360849), (nat_lit
  2417852864508670251106577), (nat_lit 75559088705086251073809), (nat_lit
  1284484908619955399819537), (nat_lit 151116952731240548532497), (nat_lit
  1213649411376910705955088), (nat_lit 80281455488195854668048), (nat_lit 296372884351013159425),
  (nat_lit 1209222192799220161905153), (nat_lit 75854236910505310618113), (nat_lit
  5018739667460616753664), (nat_lit 19671723172355445009), (nat_lit 1208945491638041504190737),
  (nat_lit 75577535749326652903697), (nat_lit 4742038506281959039248), (nat_lit
  314819928591414989313), (nat_lit 38118767412757274897), (nat_lit 1208928197814441860989457),
  (nat_lit 75560241925727009702417), (nat_lit 297526104991771788033), (nat_lit
  20824943813114073617), (nat_lit 1213648330496511489089808), (nat_lit 80280374607796637802768),
  (nat_lit 1209221111918820945039873), (nat_lit 75853156030106093752833), (nat_lit
  5017658787061399888384), (nat_lit 1208944410757642287325457), (nat_lit 75576454868927436038417),
  (nat_lit 4740957625882742173968), (nat_lit 1208927116934042644124177), (nat_lit
  75559161045327792837137), (nat_lit 296445224592554922753), (nat_lit 19744063413897208337)]
/-- The packed raises of all exponents. -/
def Es79 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1213943334021447465107456)), ((nat_lit 0),
  (nat_lit
  2422869153936316613853184)), ((nat_lit 0), (nat_lit 80575378132732613820416)), ((nat_lit 0),
  (nat_lit 1289501198047601762566144)), ((nat_lit 0), (nat_lit 156133242158886911279104)),
  ((nat_lit 0), (nat_lit 1209239414282578263343105)), ((nat_lit 0), (nat_lit
  2418165234197447412088833)), ((nat_lit 0), (nat_lit 75871458393863412056065)), ((nat_lit 0),
  (nat_lit 1284797278308732560801793)), ((nat_lit 0), (nat_lit 151429322420017709514753)),
  ((nat_lit 0), (nat_lit 5035961150818718191616)), ((nat_lit 0), (nat_lit
  1213961781065687866937344)), ((nat_lit 0), (nat_lit 80593825176973015650304)), ((nat_lit 0),
  (nat_lit 1209257861326818665172993)), ((nat_lit 0), (nat_lit 75889905438103813885953)),
  ((nat_lit 0), (nat_lit 5054408195059120021504)), ((nat_lit 0), (nat_lit
  1213649339036669164191760)), ((nat_lit 0), (nat_lit 2422575158951538312937488)), ((nat_lit 0),
  (nat_lit 80281383147954312904720)), ((nat_lit 0), (nat_lit 1289207203062823461650448)),
  ((nat_lit 0), (nat_lit 155839247174108610363408)), ((nat_lit 0), (nat_lit
  5018667327219074990336)), ((nat_lit 0), (nat_lit 1213944487242088223736064)), ((nat_lit 0),
  (nat_lit 80576531353373372449024)), ((nat_lit 0), (nat_lit 1208945419297799962427409)),
  ((nat_lit 0), (nat_lit 2417871239212669111173137)), ((nat_lit 0), (nat_lit
  75577463409085111140369)), ((nat_lit 0), (nat_lit 1284503283323954259886097)), ((nat_lit 0),
  (nat_lit 151135327435239408599057)), ((nat_lit 0), (nat_lit 4741966166040417275920)), ((nat_lit
  0), (nat_lit 1213667786080909566021648)), ((nat_lit 0), (nat_lit 80299830192194714734608)),
  ((nat_lit 0), (nat_lit 314747588349873225985)), ((nat_lit 0), (nat_lit
  1209240567503219021971713)), ((nat_lit 0), (nat_lit 75872611614504170684673)), ((nat_lit 0),
  (nat_lit 5037114371459476820224)), ((nat_lit 0), (nat_lit 1208963866342040364257297)), ((nat_lit
  0), (nat_lit 75595910453325512970257)), ((nat_lit 0), (nat_lit 4760413210280819105808)),
  ((nat_lit 0), (nat_lit 333194632590275055873)), ((nat_lit 0), (nat_lit
  1213650492257309922820368)), ((nat_lit 0), (nat_lit 80282536368595071533328)), ((nat_lit 0),
  (nat_lit 5019820547859833618944)), ((nat_lit 0), (nat_lit 1208946572518440721056017)), ((nat_lit
  0), (nat_lit 75578616629725869768977)), ((nat_lit 0), (nat_lit 4743119386681175904528)),
  ((nat_lit 0), (nat_lit 315900808990631854593)), ((nat_lit 0), (nat_lit
  1213648258156269947326480)), ((nat_lit 0), (nat_lit 2422574078071139096072208)), ((nat_lit 0),
  (nat_lit 80280302267555096039440)), ((nat_lit 0), (nat_lit 1289206122182424244785168)),
  ((nat_lit 0), (nat_lit 155838166293709393498128)), ((nat_lit 0), (nat_lit
  1209221039578579403276545)), ((nat_lit 0), (nat_lit 2418146859493448552022273)), ((nat_lit 0),
  (nat_lit 75853083689864551989505)), ((nat_lit 0), (nat_lit 1284778903604733700735233)),
  ((nat_lit 0), (nat_lit 151410947716018849448193)), ((nat_lit 0), (nat_lit
  5017586446819858125056)), ((nat_lit 0), (nat_lit 1213943406361689006870784)), ((nat_lit 0),
  (nat_lit 80575450472974155583744)), ((nat_lit 0), (nat_lit 1208944338417400745562129)),
  ((nat_lit 0), (nat_lit 2417870158332269894307857)), ((nat_lit 0), (nat_lit
  75576382528685894275089)), ((nat_lit 0), (nat_lit 1284502202443555043020817)), ((nat_lit 0),
  (nat_lit 151134246554840191733777)), ((nat_lit 0), (nat_lit 4740885285641200410640)), ((nat_lit
  0), (nat_lit 1213666705200510349156368)), ((nat_lit 0), (nat_lit 80298749311795497869328)),
  ((nat_lit 0), (nat_lit 1209239486622819805106433)), ((nat_lit 0), (nat_lit
  75871530734104953819393)), ((nat_lit 0), (nat_lit 5036033491060259954944)), ((nat_lit 0),
  (nat_lit 1208962785461641147392017)), ((nat_lit 0), (nat_lit 75594829572926296104977)),
  ((nat_lit 0), (nat_lit 4759332329881602240528)), ((nat_lit 0), (nat_lit
  1208927044593801102360849)), ((nat_lit 0), (nat_lit 2417852864508670251106577)), ((nat_lit 0),
  (nat_lit 75559088705086251073809)), ((nat_lit 0), (nat_lit 1284484908619955399819537)),
  ((nat_lit 0), (nat_lit 151116952731240548532497)), ((nat_lit 0), (nat_lit
  1213649411376910705955088)), ((nat_lit 0), (nat_lit 80281455488195854668048)), ((nat_lit 0),
  (nat_lit 296372884351013159425)), ((nat_lit 0), (nat_lit 1209222192799220161905153)), ((nat_lit
  0), (nat_lit 75854236910505310618113)), ((nat_lit 0), (nat_lit 5018739667460616753664)),
  ((nat_lit 0), (nat_lit 19671723172355445009)), ((nat_lit 0), (nat_lit
  1208945491638041504190737)), ((nat_lit 0), (nat_lit 75577535749326652903697)), ((nat_lit 0),
  (nat_lit 4742038506281959039248)), ((nat_lit 0), (nat_lit 314819928591414989313)), ((nat_lit 0),
  (nat_lit 38118767412757274897)), ((nat_lit 0), (nat_lit 1208928197814441860989457)), ((nat_lit
  0), (nat_lit 75560241925727009702417)), ((nat_lit 0), (nat_lit 297526104991771788033)),
  ((nat_lit 0), (nat_lit 20824943813114073617)), ((nat_lit 0), (nat_lit
  1213648330496511489089808)), ((nat_lit 0), (nat_lit 80280374607796637802768)), ((nat_lit 0),
  (nat_lit 1209221111918820945039873)), ((nat_lit 0), (nat_lit 75853156030106093752833)),
  ((nat_lit 0), (nat_lit 5017658787061399888384)), ((nat_lit 0), (nat_lit
  1208944410757642287325457)), ((nat_lit 0), (nat_lit 75576454868927436038417)), ((nat_lit 0),
  (nat_lit 4740957625882742173968)), ((nat_lit 0), (nat_lit 1208927116934042644124177)), ((nat_lit
  0), (nat_lit 75559161045327792837137)), ((nat_lit 0), (nat_lit 296445224592554922753)),
  ((nat_lit 0), (nat_lit 19744063413897208337)), ((nat_lit 268435456), (nat_lit
  1213648186116268380721168)), ((nat_lit 268435456), (nat_lit 2422574006031137529466896)),
  ((nat_lit 268435456), (nat_lit 80280230227553529434128)), ((nat_lit 268435456), (nat_lit
  1289206050142422678179856)), ((nat_lit 268435456), (nat_lit 155838094253707826892816)),
  ((nat_lit 268435456), (nat_lit 1209220967538577836671233)), ((nat_lit 268435456), (nat_lit
  2418146787453446985416961)), ((nat_lit 268435456), (nat_lit 75853011649862985384193)), ((nat_lit
  268435456), (nat_lit 1284778831564732134129921)), ((nat_lit 268435456), (nat_lit
  151410875676017282842881)), ((nat_lit 268435456), (nat_lit 5017514406818291519744)), ((nat_lit
  268435456), (nat_lit 1213943334321687440265472)), ((nat_lit 268435456), (nat_lit
  1208944266377399178956817)), ((nat_lit 268435456), (nat_lit 2417870086292268327702545)),
  ((nat_lit 268435456), (nat_lit 75576310488684327669777)), ((nat_lit 268435456), (nat_lit
  1284502130403553476415505)), ((nat_lit 268435456), (nat_lit 151134174514838625128465)),
  ((nat_lit 268435456), (nat_lit 4740813245639633805328)), ((nat_lit 268435456), (nat_lit
  1213666633160508782551056)), ((nat_lit 268435456), (nat_lit 80298677271793931264016)), ((nat_lit
  268435456), (nat_lit 313594667949089755393)), ((nat_lit 268435456), (nat_lit
  1209239414582818238501121)), ((nat_lit 268435456), (nat_lit 75871458694103387214081)), ((nat_lit
  268435456), (nat_lit 1208962713421639580786705)), ((nat_lit 268435456), (nat_lit
  75594757532924729499665)), ((nat_lit 268435456), (nat_lit 4759260289880035635216)), ((nat_lit
  268435456), (nat_lit 332041712189491585281)), ((nat_lit 268435456), (nat_lit
  1208926972553799535755537)), ((nat_lit 268435456), (nat_lit 2417852792468668684501265)),
  ((nat_lit 268435456), (nat_lit 75559016665084684468497)), ((nat_lit 268435456), (nat_lit
  1284484836579953833214225)), ((nat_lit 268435456), (nat_lit 151116880691238981927185)),
  ((nat_lit 268435456), (nat_lit 4723519422039990604048)), ((nat_lit 268435456), (nat_lit
  1213649339336909139349776)), ((nat_lit 268435456), (nat_lit 296300844349446554113)), ((nat_lit
  268435456), (nat_lit 1209222120759218595299841)), ((nat_lit 268435456), (nat_lit
  75854164870503744012801)), ((nat_lit 268435456), (nat_lit 19599683170788839697)), ((nat_lit
  268435456), (nat_lit 1208945419598039937585425)), ((nat_lit 268435456), (nat_lit
  75577463709325086298385)), ((nat_lit 268435456), (nat_lit 314747888589848384001)), ((nat_lit
  268435456), (nat_lit 38046727411190669585)), ((nat_lit 268435456), (nat_lit
  1208928125774440294384145)), ((nat_lit 268435456), (nat_lit 75560169885725443097105)), ((nat_lit
  268435456), (nat_lit 4724672642680749232656)), ((nat_lit 268435456), (nat_lit
  297454064990205182721)), ((nat_lit 268435456), (nat_lit 20752903811547468305)), ((nat_lit
  268435456), (nat_lit 1208925891673400318890257)), ((nat_lit 268435456), (nat_lit
  2417851711588269467635985)), ((nat_lit 268435456), (nat_lit 75557935784685467603217)), ((nat_lit
  268435456), (nat_lit 1284483755699554616348945)), ((nat_lit 268435456), (nat_lit
  151115799810839765061905)), ((nat_lit 268435456), (nat_lit 4722438541640773738768)), ((nat_lit
  268435456), (nat_lit 1213648258456509922484496)), ((nat_lit 268435456), (nat_lit
  295219963950229688833)), ((nat_lit 268435456), (nat_lit 1209221039878819378434561)), ((nat_lit
  268435456), (nat_lit 75853083990104527147521)), ((nat_lit 268435456), (nat_lit
  18518802771571974417)), ((nat_lit 268435456), (nat_lit 1208944338717640720720145)), ((nat_lit
  268435456), (nat_lit 75576382828925869433105)), ((nat_lit 268435456), (nat_lit
  313667008190631518721)), ((nat_lit 268435456), (nat_lit 36965847011973804305)), ((nat_lit
  268435456), (nat_lit 1224979171928773137)), ((nat_lit 268435456), (nat_lit
  1208927044894041077518865)), ((nat_lit 268435456), (nat_lit 75559089005326226231825)), ((nat_lit
  268435456), (nat_lit 4723591762281532367376)), ((nat_lit 268435456), (nat_lit
  296373184590988317441)), ((nat_lit 268435456), (nat_lit 19672023412330603025)), ((nat_lit
  268435456), (nat_lit 2378199812687401745)), ((nat_lit 268435456), (nat_lit
  1208925964013641860653585)), ((nat_lit 268435456), (nat_lit 75558008124927009366545)), ((nat_lit
  268435456), (nat_lit 4722510881882315502096)), ((nat_lit 268435456), (nat_lit
  295292304191771452161)), ((nat_lit 268435456), (nat_lit 18591143013113737745)), ((nat_lit
  268435456), (nat_lit 1297319413470536465)), ((nat_lit 536870912), (nat_lit
  1208925819633398752284945)), ((nat_lit 536870912), (nat_lit 2417851639548267901030673)),
  ((nat_lit 536870912), (nat_lit 75557863744683900997905)), ((nat_lit 536870912), (nat_lit
  1284483683659553049743633)), ((nat_lit 536870912), (nat_lit 151115727770838198456593)),
  ((nat_lit 536870912), (nat_lit 4722366501639207133456)), ((nat_lit 536870912), (nat_lit
  1213648186416508355879184)), ((nat_lit 536870912), (nat_lit 295147923948663083521)), ((nat_lit
  536870912), (nat_lit 1209220967838817811829249)), ((nat_lit 536870912), (nat_lit
  75853011950102960542209)), ((nat_lit 536870912), (nat_lit 18446762770005369105)), ((nat_lit
  536870912), (nat_lit 1208944266677639154114833)), ((nat_lit 536870912), (nat_lit
  75576310788924302827793)), ((nat_lit 536870912), (nat_lit 313594968189064913409)), ((nat_lit
  536870912), (nat_lit 36893807010407198993)), ((nat_lit 536870912), (nat_lit
  1208926972854039510913553)), ((nat_lit 536870912), (nat_lit 75559016965324659626513)), ((nat_lit
  536870912), (nat_lit 296301144589421712129)), ((nat_lit 536870912), (nat_lit
  19599983410763997713)), ((nat_lit 536870912), (nat_lit 72058771145302545)), ((nat_lit
  536870912), (nat_lit 1208925891973640294048273)), ((nat_lit 536870912), (nat_lit
  75557936084925442761233)), ((nat_lit 536870912), (nat_lit 295220264190204846849)), ((nat_lit
  536870912), (nat_lit 18519103011547132433)), ((nat_lit 536870912), (nat_lit
  144399012687065873)), ((nat_lit 805306368), (nat_lit 1208925819933638727442961)), ((nat_lit
  805306368), (nat_lit 75557864044923876155921)), ((nat_lit 805306368), (nat_lit
  295148224188638241537)), ((nat_lit 805306368), (nat_lit 18447063009980527121))]
/-- The packed raises of the exponents of numerators. -/
def Et79 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 1213648186116268380721168)), ((nat_lit
  268435456), (nat_lit
  2422574006031137529466896)), ((nat_lit 268435456), (nat_lit 80280230227553529434128)), ((nat_lit
  268435456), (nat_lit 1289206050142422678179856)), ((nat_lit 268435456), (nat_lit
  155838094253707826892816)), ((nat_lit 268435456), (nat_lit 1209220967538577836671233)),
  ((nat_lit 268435456), (nat_lit 2418146787453446985416961)), ((nat_lit 268435456), (nat_lit
  75853011649862985384193)), ((nat_lit 268435456), (nat_lit 1284778831564732134129921)), ((nat_lit
  268435456), (nat_lit 151410875676017282842881)), ((nat_lit 268435456), (nat_lit
  5017514406818291519744)), ((nat_lit 268435456), (nat_lit 1213943334321687440265472)), ((nat_lit
  268435456), (nat_lit 1208944266377399178956817)), ((nat_lit 268435456), (nat_lit
  2417870086292268327702545)), ((nat_lit 268435456), (nat_lit 75576310488684327669777)), ((nat_lit
  268435456), (nat_lit 1284502130403553476415505)), ((nat_lit 268435456), (nat_lit
  151134174514838625128465)), ((nat_lit 268435456), (nat_lit 4740813245639633805328)), ((nat_lit
  268435456), (nat_lit 1213666633160508782551056)), ((nat_lit 268435456), (nat_lit
  80298677271793931264016)), ((nat_lit 268435456), (nat_lit 313594667949089755393)), ((nat_lit
  268435456), (nat_lit 1209239414582818238501121)), ((nat_lit 268435456), (nat_lit
  75871458694103387214081)), ((nat_lit 268435456), (nat_lit 1208962713421639580786705)), ((nat_lit
  268435456), (nat_lit 75594757532924729499665)), ((nat_lit 268435456), (nat_lit
  4759260289880035635216)), ((nat_lit 268435456), (nat_lit 332041712189491585281)), ((nat_lit
  268435456), (nat_lit 1208926972553799535755537)), ((nat_lit 268435456), (nat_lit
  2417852792468668684501265)), ((nat_lit 268435456), (nat_lit 75559016665084684468497)), ((nat_lit
  268435456), (nat_lit 1284484836579953833214225)), ((nat_lit 268435456), (nat_lit
  151116880691238981927185)), ((nat_lit 268435456), (nat_lit 4723519422039990604048)), ((nat_lit
  268435456), (nat_lit 1213649339336909139349776)), ((nat_lit 268435456), (nat_lit
  296300844349446554113)), ((nat_lit 268435456), (nat_lit 1209222120759218595299841)), ((nat_lit
  268435456), (nat_lit 75854164870503744012801)), ((nat_lit 268435456), (nat_lit
  19599683170788839697)), ((nat_lit 268435456), (nat_lit 1208945419598039937585425)), ((nat_lit
  268435456), (nat_lit 75577463709325086298385)), ((nat_lit 268435456), (nat_lit
  314747888589848384001)), ((nat_lit 268435456), (nat_lit 38046727411190669585)), ((nat_lit
  268435456), (nat_lit 1208928125774440294384145)), ((nat_lit 268435456), (nat_lit
  75560169885725443097105)), ((nat_lit 268435456), (nat_lit 4724672642680749232656)), ((nat_lit
  268435456), (nat_lit 297454064990205182721)), ((nat_lit 268435456), (nat_lit
  20752903811547468305)), ((nat_lit 268435456), (nat_lit 1208925891673400318890257)), ((nat_lit
  268435456), (nat_lit 2417851711588269467635985)), ((nat_lit 268435456), (nat_lit
  75557935784685467603217)), ((nat_lit 268435456), (nat_lit 1284483755699554616348945)), ((nat_lit
  268435456), (nat_lit 151115799810839765061905)), ((nat_lit 268435456), (nat_lit
  4722438541640773738768)), ((nat_lit 268435456), (nat_lit 1213648258456509922484496)), ((nat_lit
  268435456), (nat_lit 295219963950229688833)), ((nat_lit 268435456), (nat_lit
  1209221039878819378434561)), ((nat_lit 268435456), (nat_lit 75853083990104527147521)), ((nat_lit
  268435456), (nat_lit 18518802771571974417)), ((nat_lit 268435456), (nat_lit
  1208944338717640720720145)), ((nat_lit 268435456), (nat_lit 75576382828925869433105)), ((nat_lit
  268435456), (nat_lit 313667008190631518721)), ((nat_lit 268435456), (nat_lit
  36965847011973804305)), ((nat_lit 268435456), (nat_lit 1224979171928773137)), ((nat_lit
  268435456), (nat_lit 1208927044894041077518865)), ((nat_lit 268435456), (nat_lit
  75559089005326226231825)), ((nat_lit 268435456), (nat_lit 4723591762281532367376)), ((nat_lit
  268435456), (nat_lit 296373184590988317441)), ((nat_lit 268435456), (nat_lit
  19672023412330603025)), ((nat_lit 268435456), (nat_lit 2378199812687401745)), ((nat_lit
  268435456), (nat_lit 1208925964013641860653585)), ((nat_lit 268435456), (nat_lit
  75558008124927009366545)), ((nat_lit 268435456), (nat_lit 4722510881882315502096)), ((nat_lit
  268435456), (nat_lit 295292304191771452161)), ((nat_lit 268435456), (nat_lit
  18591143013113737745)), ((nat_lit 268435456), (nat_lit 1297319413470536465)), ((nat_lit
  536870912), (nat_lit 1208925819633398752284945)), ((nat_lit 536870912), (nat_lit
  2417851639548267901030673)), ((nat_lit 536870912), (nat_lit 75557863744683900997905)), ((nat_lit
  536870912), (nat_lit 1284483683659553049743633)), ((nat_lit 536870912), (nat_lit
  151115727770838198456593)), ((nat_lit 536870912), (nat_lit 4722366501639207133456)), ((nat_lit
  536870912), (nat_lit 1213648186416508355879184)), ((nat_lit 536870912), (nat_lit
  295147923948663083521)), ((nat_lit 536870912), (nat_lit 1209220967838817811829249)), ((nat_lit
  536870912), (nat_lit 75853011950102960542209)), ((nat_lit 536870912), (nat_lit
  18446762770005369105)), ((nat_lit 536870912), (nat_lit 1208944266677639154114833)), ((nat_lit
  536870912), (nat_lit 75576310788924302827793)), ((nat_lit 536870912), (nat_lit
  313594968189064913409)), ((nat_lit 536870912), (nat_lit 36893807010407198993)), ((nat_lit
  536870912), (nat_lit 1208926972854039510913553)), ((nat_lit 536870912), (nat_lit
  75559016965324659626513)), ((nat_lit 536870912), (nat_lit 296301144589421712129)), ((nat_lit
  536870912), (nat_lit 19599983410763997713)), ((nat_lit 536870912), (nat_lit 72058771145302545)),
  ((nat_lit 536870912), (nat_lit 1208925891973640294048273)), ((nat_lit 536870912), (nat_lit
  75557936084925442761233)), ((nat_lit 536870912), (nat_lit 295220264190204846849)), ((nat_lit
  536870912), (nat_lit 18519103011547132433)), ((nat_lit 536870912), (nat_lit
  144399012687065873)), ((nat_lit 805306368), (nat_lit 1208925819933638727442961)), ((nat_lit
  805306368), (nat_lit 75557864044923876155921)), ((nat_lit 805306368), (nat_lit
  295148224188638241537)), ((nat_lit 805306368), (nat_lit 18447063009980527121))]
/-- The rows as pairs of natural numbers. -/
def V79 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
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
def C79 : Cols := ⟨[(nat_lit 1606938044258990275540602293400817737968304385231372920291328),
  (nat_lit
  1569275433846670189599148415457052050126980309696093618176), (nat_lit
  1532495540865887498559406682285755283858393198153957375), (nat_lit
  1496577676625484789300228404146394613082537017211904), (nat_lit
  1461501635971103977857581128671978979615024611328), (nat_lit
  1427246332907018268541922915640133085402497024), (nat_lit
  1392436774669744867157195132940157560291328), (nat_lit
  5440527588061453109738872059184488121345), (nat_lit 1330527338889299954891005307651096576)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 1208925819914869148745728), (nat_lit
  75557864026154297458688), (nat_lit 4722366783109603594239), (nat_lit 295148205419059544304),
  (nat_lit 18447044240401829888), (nat_lit 1153220640758628608), (nat_lit 72340241541763328),
  (nat_lit 0), (nat_lit 300239975158016)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881950346776815), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
