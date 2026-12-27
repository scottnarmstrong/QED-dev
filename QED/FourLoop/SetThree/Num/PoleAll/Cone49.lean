/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 82 to 82 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 82: 7 lines -/

/-- The exponents of the class 82. -/
noncomputable def A82 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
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
  16842784), (nat_lit 16843009), (nat_lit 16843024), (nat_lit 16846848), (nat_lit 16846849),
  (nat_lit 16846864), (nat_lit 16847104), (nat_lit 16850944), (nat_lit 16908289), (nat_lit
  16908304), (nat_lit 16912384), (nat_lit 17825793), (nat_lit 17825794), (nat_lit 17825808),
  (nat_lit 17825809), (nat_lit 17825824), (nat_lit 17826048), (nat_lit 17826049), (nat_lit
  17826064), (nat_lit 17829889), (nat_lit 17829904), (nat_lit 17830144), (nat_lit 17891328),
  (nat_lit 17891329), (nat_lit 17891344), (nat_lit 17891584), (nat_lit 17895424), (nat_lit
  17956864), (nat_lit 18874369), (nat_lit 18874384), (nat_lit 18874624), (nat_lit 18939904),
  (nat_lit 33554689), (nat_lit 33554704), (nat_lit 33558529), (nat_lit 33558544), (nat_lit
  33558784), (nat_lit 33619969), (nat_lit 33619984), (nat_lit 33624064), (nat_lit 34603009),
  (nat_lit 34603024), (nat_lit 34603264), (nat_lit 34668544)].map (digsK 7)
/-- The exponents of the class 82 with the total power of the variables off the face, packed. -/
def tE82 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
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
  (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0) .leaf))))
  (nat_lit 1052944) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1056769)
  (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit 1057024) (nat_lit 0)
  .leaf)) (nat_lit 1114113) (nat_lit 0) (.node (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf)
  (nat_lit 1114128) (nat_lit 0) .leaf)) (nat_lit 1114129) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit
  0) .leaf))) (nat_lit 1118209) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118224)
  (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) (.node .leaf (nat_lit 1122304) (nat_lit 0)
  .leaf)) (nat_lit 1179649) (nat_lit 0) (.node (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)
  (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit 1183744) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit
  0) .leaf))))) (nat_lit 2162944) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) (.node .leaf (nat_lit
  16777474) (nat_lit 0) .leaf)) (nat_lit 16777488) (nat_lit 0) (.node (.node .leaf (nat_lit
  16777489) (nat_lit 0) .leaf) (nat_lit 16777504) (nat_lit 0) .leaf)) (nat_lit 16781313) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 16781314) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit
  0) .leaf) (nat_lit 16781329) (nat_lit 0) (.node (.node .leaf (nat_lit 16781344) (nat_lit 0)
  .leaf) (nat_lit 16781568) (nat_lit 0) .leaf))) (nat_lit 16781569) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) (.node
  .leaf (nat_lit 16785424) (nat_lit 0) .leaf)) (nat_lit 16785664) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842754) (nat_lit 0) .leaf)) (nat_lit 16842768)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit 16842784)
  (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0) (.node (.node .leaf (nat_lit 16843024)
  (nat_lit 0) .leaf) (nat_lit 16846848) (nat_lit 0) .leaf)))) (nat_lit 16846849) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit
  16847104) (nat_lit 0) (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf)) (nat_lit 16908289)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit 16912384)
  (nat_lit 0) .leaf)) (nat_lit 17825793) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17825794)
  (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit 0) .leaf)))
  (nat_lit 17826049) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17826064) (nat_lit 0)
  .leaf) (nat_lit 17829889) (nat_lit 0) (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf))
  (nat_lit 17830144) (nat_lit 0) (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf)
  (nat_lit 17891329) (nat_lit 0) .leaf)) (nat_lit 17891344) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864)
  (nat_lit 0) (.node (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384)
  (nat_lit 0) .leaf)))))) (nat_lit 18874624) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node .leaf
  (nat_lit 33554704) (nat_lit 0) .leaf)) (nat_lit 33558529) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0) .leaf)) (nat_lit 33619969)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33624064)
  (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) (.node (.node .leaf (nat_lit 34603024)
  (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0) .leaf))) (nat_lit 34668544) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435714) (nat_lit
  0) (.node .leaf (nat_lit 268435728) (nat_lit 0) .leaf)) (nat_lit 268435729) (nat_lit 0) (.node
  (.node .leaf (nat_lit 268435744) (nat_lit 0) .leaf) (nat_lit 268439553) (nat_lit 0) .leaf))
  (nat_lit 268439554) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268439568) (nat_lit 0)
  .leaf) (nat_lit 268439569) (nat_lit 0) .leaf) (nat_lit 268439584) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268439808) (nat_lit 0) .leaf) (nat_lit 268439809) (nat_lit 0) .leaf)))) (nat_lit
  268439824) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 268443649) (nat_lit 0)
  .leaf) (nat_lit 268443664) (nat_lit 0) (.node .leaf (nat_lit 268443904) (nat_lit 0) .leaf))
  (nat_lit 268500993) (nat_lit 0) (.node (.node .leaf (nat_lit 268500994) (nat_lit 0) .leaf)
  (nat_lit 268501008) (nat_lit 0) .leaf)) (nat_lit 268501009) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 268501024) (nat_lit 0) .leaf) (nat_lit 268501248) (nat_lit 0) .leaf) (nat_lit
  268501249) (nat_lit 0) (.node (.node .leaf (nat_lit 268501264) (nat_lit 0) .leaf) (nat_lit
  268505088) (nat_lit 0) .leaf))) (nat_lit 268505089) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 268505104) (nat_lit 0) .leaf) (nat_lit 268505344) (nat_lit 0) (.node .leaf
  (nat_lit 268509184) (nat_lit 0) .leaf)) (nat_lit 268566529) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268566544) (nat_lit 0) .leaf) (nat_lit 268566784) (nat_lit 0) .leaf)) (nat_lit
  268570624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269484033) (nat_lit 0) .leaf)
  (nat_lit 269484034) (nat_lit 0) .leaf) (nat_lit 269484048) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269484049) (nat_lit 0) .leaf) (nat_lit 269484064) (nat_lit 0) .leaf))))) (nat_lit
  269484288) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 269484289)
  (nat_lit 0) .leaf) (nat_lit 269484304) (nat_lit 0) (.node .leaf (nat_lit 269488129) (nat_lit 0)
  .leaf)) (nat_lit 269488144) (nat_lit 0) (.node (.node .leaf (nat_lit 269488384) (nat_lit 0)
  .leaf) (nat_lit 269549568) (nat_lit 0) .leaf)) (nat_lit 269549569) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 269549584) (nat_lit 0) .leaf) (nat_lit 269549824) (nat_lit 0) .leaf)
  (nat_lit 269553664) (nat_lit 0) (.node (.node .leaf (nat_lit 269615104) (nat_lit 0) .leaf)
  (nat_lit 270532609) (nat_lit 0) .leaf))) (nat_lit 270532624) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 270532864) (nat_lit 0) .leaf) (nat_lit 270598144) (nat_lit 0) (.node .leaf
  (nat_lit 285212673) (nat_lit 0) .leaf)) (nat_lit 285212674) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285212688) (nat_lit 0) .leaf) (nat_lit 285212689) (nat_lit 0) .leaf)) (nat_lit
  285212704) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285212928) (nat_lit 0) .leaf)
  (nat_lit 285212929) (nat_lit 0) .leaf) (nat_lit 285212944) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285216769) (nat_lit 0) .leaf) (nat_lit 285216784) (nat_lit 0) .leaf)))) (nat_lit
  285217024) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 285278208) (nat_lit 0)
  .leaf) (nat_lit 285278209) (nat_lit 0) (.node .leaf (nat_lit 285278224) (nat_lit 0) .leaf))
  (nat_lit 285278464) (nat_lit 0) (.node (.node .leaf (nat_lit 285282304) (nat_lit 0) .leaf)
  (nat_lit 285343744) (nat_lit 0) .leaf)) (nat_lit 286261249) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 286261264) (nat_lit 0) .leaf) (nat_lit 286261504) (nat_lit 0) .leaf) (nat_lit
  286326784) (nat_lit 0) (.node (.node .leaf (nat_lit 301989889) (nat_lit 0) .leaf) (nat_lit
  301989904) (nat_lit 0) .leaf))) (nat_lit 301990144) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 302055424) (nat_lit 0) .leaf) (nat_lit 536870913) (nat_lit 0) (.node .leaf
  (nat_lit 536870914) (nat_lit 0) .leaf)) (nat_lit 536870928) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536870929) (nat_lit 0) .leaf) (nat_lit 536870944) (nat_lit 0) .leaf)) (nat_lit
  536871168) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 536871169) (nat_lit 0) .leaf)
  (nat_lit 536936448) (nat_lit 0) .leaf) (nat_lit 536936449) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536936464) (nat_lit 0) .leaf) (nat_lit 537001984) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E82 : List (List ℕ) := (keysK tE82).map (digsK 8)
/-- The rows of the class 82, with the losses. -/
def U82 : List (List ℤ) := [[0, 0, -1, 0, 0, 0, 0, 1], [0, 0, 0, 1, 1, 0, 1, -1, 1], [0, 0, 1, 0,
  0, 1, 1, -1, 1], [0, 0,
  1, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 1, 0, -1, 1], [1, 1, 1, 0,
  1, 0, 0, -1], [1, 1, 1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, 1, -1, 1], [1, 1, 1, 1, 0, 1, 1,
  -2, 1], [1, 1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0,
  0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 82. -/
def S82 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 3, 1], [0, 0, 1, 0,
  0, 3, 0, 1], [0, 0, 1, 0, 3, 0, 0, 1], [0, 0, 1, 3, 0, 0, 0, 1], [0, 3, 1, 0, 0, 0, 0, 1], [3,
  0, 1, 0, 0, 0, 0, 1]]), ([0, 0, 1, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0,
  0, 1, 0, 1], [0, 0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 0, 3, 1, 0, 1], [0, 0, 0, 3, 0, 0, 1, 1], [0,
  0, 0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 0, 1], [3, 0, 0, 0, 0, 0, 1,
  1], [3, 0, 0, 0, 0, 1, 0, 1]]), ([0, 0, 1, 1, 1, 1, 0, -1, 1], [[0, 0, 0, 0, 0, 1, 3, 1], [0, 0,
  0, 0, 1, 0, 1, 1], [0, 0, 0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 0, 1, 0, 0, 3, 1],
  [0, 2, 0, 0, 1, 0, 1, 1], [0, 2, 0, 1, 0, 0, 1, 1], [2, 0, 0, 0, 1, 0, 1, 1], [2, 0, 0, 1, 0, 0,
  1, 1]]), ([1, 1, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 3, 1, 1], [0,
  0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 0, 1, 1, 2], [0, 0, 0, 1, 0, 3, 0, 1], [0, 0, 0, 1, 2, 1, 0,
  1], [0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 3, 0, 1], [0, 1, 0, 0, 2, 1, 0, 1], [1, 0, 0, 0,
  0, 1, 0, 1], [1, 0, 0, 0, 0, 3, 0, 1], [1, 0, 0, 0, 2, 1, 0, 1]]), ([1, 1, 1, 1, 0, 1, 1, -2,
  1], [[0, 0, 0, 0, 1, 0, 2, 1], [0, 0, 0, 0, 2, 0, 2, 1], [0, 0, 0, 0, 2, 1, 1, 1], [0, 0, 0, 1,
  2, 0, 1, 1], [0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 1, 0, 0, 1, 0, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0,
  0, 1, 0, 2, 1, 0, 1], [0, 0, 1, 1, 0, 0, 0, 1], [0, 0, 1, 1, 2, 0, 0, 1], [0, 1, 0, 0, 1, 0, 1,
  1], [0, 1, 0, 0, 2, 0, 1, 1], [0, 1, 1, 0, 0, 0, 0, 1], [0, 1, 1, 0, 2, 0, 0, 1], [1, 0, 0, 0,
  1, 0, 1, 1], [1, 0, 0, 0, 2, 0, 1, 1], [1, 0, 1, 0, 0, 0, 0, 1], [1, 0, 1, 0, 2, 0, 0, 1]]),
  ([1, 1, 0, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 0, 0, 1, 2, 1], [0, 0, 1, 1, 0, 0, 2, 1], [0, 1, 0, 0,
  1, 0, 2, 1], [0, 1, 1, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1, 0, 2, 1], [1, 0, 1, 0, 0, 0, 2, 1]]),
  ([1, 1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0, 0, 2, 1, 1], [0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 0,
  1, 1, 1, 1], [0, 0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0,
  0, 0, 2, 0, 0, 1, 1], [0, 0, 0, 2, 0, 0, 2, 1], [0, 1, 0, 0, 0, 1, 2, 1], [0, 1, 0, 1, 0, 0, 1,
  1], [0, 1, 0, 1, 0, 0, 2, 1], [1, 0, 0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1,
  0, 0, 2, 1]]), ([1, 1, 1, 0, 1, 0, 0, -1], [[0, 0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 1, 1, 0, 1],
  [0, 0, 0, 1, 1, 2, 0, 1], [0, 0, 0, 2, 1, 0, 1, 1], [0, 0, 0, 2, 1, 1, 0, 1], [0, 1, 0, 2, 0, 0,
  1, 1], [0, 1, 0, 2, 0, 1, 0, 1], [1, 0, 0, 2, 0, 0, 1, 1], [1, 0, 0, 2, 0, 1, 0, 1]]), ([1, 1,
  1, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 1, 0, 0, 1], [0, 0, 1, 2, 0, 0,
  1, 1], [0, 0, 1, 2, 0, 1, 0, 1], [0, 0, 1, 2, 1, 0, 0, 1], [0, 1, 1, 2, 0, 0, 0, 1], [1, 0, 1,
  2, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 2,
  0, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0,
  0, 0, 2, 0, 1], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 0, 1, 1],
  [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 1], [0, 2, 0, 0, 0, 1, 0, 1], [0, 2, 1, 0, 0, 0,
  0, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0,
  1, 0, 1, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 0, 1], [1, 0, 1, 1, 0, 0, 0, 1],
  [2, 0, 0, 0, 0, 1, 0, 1], [2, 0, 1, 0, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 1,
  0, 0, 2, 1, 1], [0, 0, 1, 0, 1, 2, 0, 1], [0, 0, 1, 1, 0, 2, 0, 1], [0, 1, 0, 0, 0, 2, 1, 1],
  [0, 1, 0, 0, 1, 2, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1, 0, 0, 2,
  0, 1], [0, 2, 0, 0, 0, 2, 0, 1], [1, 0, 0, 0, 0, 2, 1, 1], [1, 0, 0, 0, 1, 2, 0, 1], [1, 0, 0,
  1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1], [2, 0, 0, 0, 0, 2, 0, 1]]),
  ([0, 0, 1, 1, 1, 1, 1, -2, 1], [[0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1,
  0, 1, 0, 1], [0, 2, 1, 0, 0, 0, 1, 1], [0, 2, 1, 0, 0, 1, 0, 1], [0, 2, 1, 0, 1, 0, 0, 1], [0,
  2, 1, 1, 0, 0, 0, 1], [2, 0, 0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 1, 0, 1, 0,
  1], [2, 0, 1, 0, 0, 0, 1, 1], [2, 0, 1, 0, 0, 1, 0, 1], [2, 0, 1, 0, 1, 0, 0, 1], [2, 0, 1, 1,
  0, 0, 0, 1]]), ([0, 0, 0, 1, 1, 0, 1, -1, 1], [])]
theorem ok82 : FacetFamily.Ok 7 (A82.map fun a => (a, 1)) U82 ![55, 55, 52, 69, 70, 71, 76] 118 4
  S82 :=
  by decide +kernel
/-- The facet family of the class 82. -/
noncomputable def F82 : FacetFamily 7 := FacetFamily.ofCheck (A82.map fun a => (a, 1)) U82 _ _ 4
  S82 ok82
/-- The packed raises of the exponents. -/
def As82 : List ℕ := [(nat_lit 1213943334021447197659136), (nat_lit 2422869153936316347453440),
  (nat_lit
  80575378132732346372096), (nat_lit 1289501198047601496166400), (nat_lit
  156133242158886644879360), (nat_lit 1214238482226866240430096), (nat_lit
  80870526338151389143056), (nat_lit 1213666632860268824104960), (nat_lit
  2422592452775137973899264), (nat_lit 80298676971553972817920), (nat_lit
  1289224496886423122612224), (nat_lit 155856540997708271325184), (nat_lit
  5035961150818717081616), (nat_lit 1213961781065687866875920), (nat_lit 80593825176973015588880),
  (nat_lit 5331109356237759852576), (nat_lit 1213685079904509493321744), (nat_lit
  80317124015794642034704), (nat_lit 5054408195059386298400), (nat_lit 1209222120458978336968705),
  (nat_lit 2418147940373847486763009), (nat_lit 75854164570263485681665), (nat_lit
  1284779984485132635475969), (nat_lit 151412028596417784188929), (nat_lit
  5018667327218806497536), (nat_lit 1213944487242087956291840), (nat_lit 80576531353373105004800),
  (nat_lit 1209517268664397379739665), (nat_lit 76149312775682528452625), (nat_lit
  5313815532637849268496), (nat_lit 1208945419297799963414529), (nat_lit
  2417871239212669113208833), (nat_lit 75577463409085112127489), (nat_lit
  1284503283323954261921793), (nat_lit 151135327435239410634753), (nat_lit
  4741966166040432943360), (nat_lit 1213667786080909582737664), (nat_lit 80299830192194731450624),
  (nat_lit 314747588349856391185), (nat_lit 1209240567503219006185489), (nat_lit
  75872611614504154898449), (nat_lit 5037114371459475714320), (nat_lit 609895793768899162145),
  (nat_lit 1208963866342040632631313), (nat_lit 75595910453325781344273), (nat_lit
  4760413210281102160144), (nat_lit 333194632590525607969), (nat_lit 1209223273679619095601409),
  (nat_lit 75855317790904244314369), (nat_lit 5019820547859565130240), (nat_lit
  1208946572518440722047233), (nat_lit 75578616629725870760193), (nat_lit 4743119386681191576064),
  (nat_lit 315900808990615023889), (nat_lit 1213648258156269964099840), (nat_lit
  2422574078071139113894144), (nat_lit 80280302267555112812800), (nat_lit
  1289206122182424262607104), (nat_lit 155838166293709411320064), (nat_lit
  1209221039578579387547665), (nat_lit 2418146859493448537341969), (nat_lit
  75853083689864536260625), (nat_lit 1284778903604733686054929), (nat_lit
  151410947716018834767889), (nat_lit 5017586446819857076496), (nat_lit
  1213943406361689006870800), (nat_lit 80575450472974155583760), (nat_lit
  1209516187783998430318625), (nat_lit 76148231895283579031585), (nat_lit 5312734652238899847456),
  (nat_lit 1208944338417401013993489), (nat_lit 2417870158332270163787793), (nat_lit
  75576382528686162706449), (nat_lit 1284502202443555312500753), (nat_lit
  151134246554840461213713), (nat_lit 1213666705200510633316624), (nat_lit
  80298749311795782029584), (nat_lit 313666707950906970145), (nat_lit 1209239486622820056764449),
  (nat_lit 75871530734105205477409), (nat_lit 5036033491060526293280), (nat_lit
  608814913369949741105), (nat_lit 1208962785461641683210273), (nat_lit 75594829572926831923233),
  (nat_lit 332113752191576186929), (nat_lit 1208927044593801103409409), (nat_lit
  2417852864508670253203713), (nat_lit 75559088705086252122369), (nat_lit
  1284484908619955401916673), (nat_lit 151116952731240550629633), (nat_lit
  4723591462041572938240), (nat_lit 1213649411376910722732544), (nat_lit 80281455488195871445504),
  (nat_lit 1209222192799220146180369), (nat_lit 75854236910505294893329), (nat_lit
  5018739667460615709200), (nat_lit 19671723172622831889), (nat_lit 1208945491638041772626193),
  (nat_lit 75577535749326921339153), (nat_lit 4742038506282242155024), (nat_lit
  314819928591665602849), (nat_lit 38118767413292048673), (nat_lit 1208928197814441862042113),
  (nat_lit 75560241925727010755073), (nat_lit 4724744682682331570944), (nat_lit
  20824943813381464593), (nat_lit 1213648330496511773311504), (nat_lit 80280374607796922024464),
  (nat_lit 1209221111918821196759329), (nat_lit 75853156030106345472289), (nat_lit
  5017658787061666288160), (nat_lit 1208944410757642823205153), (nat_lit 75576454868927971918113),
  (nat_lit 313739048192716181809), (nat_lit 1208927116934042912621073), (nat_lit
  75559161045328061334033), (nat_lit 4723663802283382149904), (nat_lit 19744063414432043553)]
/-- The packed raises of all exponents. -/
def Es82 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1213943334021447197659136)), ((nat_lit 0),
  (nat_lit
  2422869153936316347453440)), ((nat_lit 0), (nat_lit 80575378132732346372096)), ((nat_lit 0),
  (nat_lit 1289501198047601496166400)), ((nat_lit 0), (nat_lit 156133242158886644879360)),
  ((nat_lit 0), (nat_lit 1214238482226866240430096)), ((nat_lit 0), (nat_lit
  80870526338151389143056)), ((nat_lit 0), (nat_lit 1213666632860268824104960)), ((nat_lit 0),
  (nat_lit 2422592452775137973899264)), ((nat_lit 0), (nat_lit 80298676971553972817920)),
  ((nat_lit 0), (nat_lit 1289224496886423122612224)), ((nat_lit 0), (nat_lit
  155856540997708271325184)), ((nat_lit 0), (nat_lit 5035961150818717081616)), ((nat_lit 0),
  (nat_lit 1213961781065687866875920)), ((nat_lit 0), (nat_lit 80593825176973015588880)),
  ((nat_lit 0), (nat_lit 5331109356237759852576)), ((nat_lit 0), (nat_lit
  1213685079904509493321744)), ((nat_lit 0), (nat_lit 80317124015794642034704)), ((nat_lit 0),
  (nat_lit 5054408195059386298400)), ((nat_lit 0), (nat_lit 1209222120458978336968705)), ((nat_lit
  0), (nat_lit 2418147940373847486763009)), ((nat_lit 0), (nat_lit 75854164570263485681665)),
  ((nat_lit 0), (nat_lit 1284779984485132635475969)), ((nat_lit 0), (nat_lit
  151412028596417784188929)), ((nat_lit 0), (nat_lit 5018667327218806497536)), ((nat_lit 0),
  (nat_lit 1213944487242087956291840)), ((nat_lit 0), (nat_lit 80576531353373105004800)),
  ((nat_lit 0), (nat_lit 1209517268664397379739665)), ((nat_lit 0), (nat_lit
  76149312775682528452625)), ((nat_lit 0), (nat_lit 5313815532637849268496)), ((nat_lit 0),
  (nat_lit 1208945419297799963414529)), ((nat_lit 0), (nat_lit 2417871239212669113208833)),
  ((nat_lit 0), (nat_lit 75577463409085112127489)), ((nat_lit 0), (nat_lit
  1284503283323954261921793)), ((nat_lit 0), (nat_lit 151135327435239410634753)), ((nat_lit 0),
  (nat_lit 4741966166040432943360)), ((nat_lit 0), (nat_lit 1213667786080909582737664)), ((nat_lit
  0), (nat_lit 80299830192194731450624)), ((nat_lit 0), (nat_lit 314747588349856391185)),
  ((nat_lit 0), (nat_lit 1209240567503219006185489)), ((nat_lit 0), (nat_lit
  75872611614504154898449)), ((nat_lit 0), (nat_lit 5037114371459475714320)), ((nat_lit 0),
  (nat_lit 609895793768899162145)), ((nat_lit 0), (nat_lit 1208963866342040632631313)), ((nat_lit
  0), (nat_lit 75595910453325781344273)), ((nat_lit 0), (nat_lit 4760413210281102160144)),
  ((nat_lit 0), (nat_lit 333194632590525607969)), ((nat_lit 0), (nat_lit
  1209223273679619095601409)), ((nat_lit 0), (nat_lit 75855317790904244314369)), ((nat_lit 0),
  (nat_lit 5019820547859565130240)), ((nat_lit 0), (nat_lit 1208946572518440722047233)), ((nat_lit
  0), (nat_lit 75578616629725870760193)), ((nat_lit 0), (nat_lit 4743119386681191576064)),
  ((nat_lit 0), (nat_lit 315900808990615023889)), ((nat_lit 0), (nat_lit
  1213648258156269964099840)), ((nat_lit 0), (nat_lit 2422574078071139113894144)), ((nat_lit 0),
  (nat_lit 80280302267555112812800)), ((nat_lit 0), (nat_lit 1289206122182424262607104)),
  ((nat_lit 0), (nat_lit 155838166293709411320064)), ((nat_lit 0), (nat_lit
  1209221039578579387547665)), ((nat_lit 0), (nat_lit 2418146859493448537341969)), ((nat_lit 0),
  (nat_lit 75853083689864536260625)), ((nat_lit 0), (nat_lit 1284778903604733686054929)),
  ((nat_lit 0), (nat_lit 151410947716018834767889)), ((nat_lit 0), (nat_lit
  5017586446819857076496)), ((nat_lit 0), (nat_lit 1213943406361689006870800)), ((nat_lit 0),
  (nat_lit 80575450472974155583760)), ((nat_lit 0), (nat_lit 1209516187783998430318625)),
  ((nat_lit 0), (nat_lit 76148231895283579031585)), ((nat_lit 0), (nat_lit
  5312734652238899847456)), ((nat_lit 0), (nat_lit 1208944338417401013993489)), ((nat_lit 0),
  (nat_lit 2417870158332270163787793)), ((nat_lit 0), (nat_lit 75576382528686162706449)),
  ((nat_lit 0), (nat_lit 1284502202443555312500753)), ((nat_lit 0), (nat_lit
  151134246554840461213713)), ((nat_lit 0), (nat_lit 1213666705200510633316624)), ((nat_lit 0),
  (nat_lit 80298749311795782029584)), ((nat_lit 0), (nat_lit 313666707950906970145)), ((nat_lit
  0), (nat_lit 1209239486622820056764449)), ((nat_lit 0), (nat_lit 75871530734105205477409)),
  ((nat_lit 0), (nat_lit 5036033491060526293280)), ((nat_lit 0), (nat_lit 608814913369949741105)),
  ((nat_lit 0), (nat_lit 1208962785461641683210273)), ((nat_lit 0), (nat_lit
  75594829572926831923233)), ((nat_lit 0), (nat_lit 332113752191576186929)), ((nat_lit 0),
  (nat_lit 1208927044593801103409409)), ((nat_lit 0), (nat_lit 2417852864508670253203713)),
  ((nat_lit 0), (nat_lit 75559088705086252122369)), ((nat_lit 0), (nat_lit
  1284484908619955401916673)), ((nat_lit 0), (nat_lit 151116952731240550629633)), ((nat_lit 0),
  (nat_lit 4723591462041572938240)), ((nat_lit 0), (nat_lit 1213649411376910722732544)), ((nat_lit
  0), (nat_lit 80281455488195871445504)), ((nat_lit 0), (nat_lit 1209222192799220146180369)),
  ((nat_lit 0), (nat_lit 75854236910505294893329)), ((nat_lit 0), (nat_lit
  5018739667460615709200)), ((nat_lit 0), (nat_lit 19671723172622831889)), ((nat_lit 0), (nat_lit
  1208945491638041772626193)), ((nat_lit 0), (nat_lit 75577535749326921339153)), ((nat_lit 0),
  (nat_lit 4742038506282242155024)), ((nat_lit 0), (nat_lit 314819928591665602849)), ((nat_lit 0),
  (nat_lit 38118767413292048673)), ((nat_lit 0), (nat_lit 1208928197814441862042113)), ((nat_lit
  0), (nat_lit 75560241925727010755073)), ((nat_lit 0), (nat_lit 4724744682682331570944)),
  ((nat_lit 0), (nat_lit 20824943813381464593)), ((nat_lit 0), (nat_lit
  1213648330496511773311504)), ((nat_lit 0), (nat_lit 80280374607796922024464)), ((nat_lit 0),
  (nat_lit 1209221111918821196759329)), ((nat_lit 0), (nat_lit 75853156030106345472289)),
  ((nat_lit 0), (nat_lit 5017658787061666288160)), ((nat_lit 0), (nat_lit
  1208944410757642823205153)), ((nat_lit 0), (nat_lit 75576454868927971918113)), ((nat_lit 0),
  (nat_lit 313739048192716181809)), ((nat_lit 0), (nat_lit 1208927116934042912621073)), ((nat_lit
  0), (nat_lit 75559161045328061334033)), ((nat_lit 0), (nat_lit 4723663802283382149904)),
  ((nat_lit 0), (nat_lit 19744063414432043553)), ((nat_lit 268435456), (nat_lit
  1213648186116268113268992)), ((nat_lit 268435456), (nat_lit 2422574006031137263063296)),
  ((nat_lit 268435456), (nat_lit 80280230227553261981952)), ((nat_lit 268435456), (nat_lit
  1289206050142422411776256)), ((nat_lit 268435456), (nat_lit 155838094253707560489216)),
  ((nat_lit 268435456), (nat_lit 1209220967538577536716817)), ((nat_lit 268435456), (nat_lit
  2418146787453446686511121)), ((nat_lit 268435456), (nat_lit 75853011649862685429777)), ((nat_lit
  268435456), (nat_lit 1284778831564731835224081)), ((nat_lit 268435456), (nat_lit
  151410875676016983937041)), ((nat_lit 268435456), (nat_lit 5017514406818006245648)), ((nat_lit
  268435456), (nat_lit 1213943334321687156039952)), ((nat_lit 268435456), (nat_lit
  80575378432972304752912)), ((nat_lit 268435456), (nat_lit 1209516115743996579487777)), ((nat_lit
  268435456), (nat_lit 76148159855281728200737)), ((nat_lit 268435456), (nat_lit
  5312662612237049016608)), ((nat_lit 268435456), (nat_lit 1208944266377399163162641)), ((nat_lit
  268435456), (nat_lit 2417870086292268312956945)), ((nat_lit 268435456), (nat_lit
  75576310488684311875601)), ((nat_lit 268435456), (nat_lit 1284502130403553461669905)), ((nat_lit
  268435456), (nat_lit 151134174514838610382865)), ((nat_lit 268435456), (nat_lit
  4740813245639632691472)), ((nat_lit 268435456), (nat_lit 1213666633160508782485776)), ((nat_lit
  268435456), (nat_lit 80298677271793931198736)), ((nat_lit 268435456), (nat_lit
  313594667949056139297)), ((nat_lit 268435456), (nat_lit 1209239414582818205933601)), ((nat_lit
  268435456), (nat_lit 75871458694103354646561)), ((nat_lit 268435456), (nat_lit
  5035961451058675462432)), ((nat_lit 268435456), (nat_lit 608742873368098910257)), ((nat_lit
  268435456), (nat_lit 1208962713421639832379425)), ((nat_lit 268435456), (nat_lit
  75594757532924981092385)), ((nat_lit 268435456), (nat_lit 4759260289880301908256)), ((nat_lit
  268435456), (nat_lit 332041712189725356081)), ((nat_lit 268435456), (nat_lit
  1208926972553799252578561)), ((nat_lit 268435456), (nat_lit 2417852792468668402372865)),
  ((nat_lit 268435456), (nat_lit 75559016665084401291521)), ((nat_lit 268435456), (nat_lit
  1284484836579953551085825)), ((nat_lit 268435456), (nat_lit 151116880691238699798785)),
  ((nat_lit 268435456), (nat_lit 4723519422039722107392)), ((nat_lit 268435456), (nat_lit
  1213649339336908871901696)), ((nat_lit 268435456), (nat_lit 80281383448194020614656)), ((nat_lit
  268435456), (nat_lit 1209222120759218295349521)), ((nat_lit 268435456), (nat_lit
  75854164870503444062481)), ((nat_lit 268435456), (nat_lit 5018667627458764878352)), ((nat_lit
  268435456), (nat_lit 19599683170772001041)), ((nat_lit 268435456), (nat_lit
  1208945419598039921795345)), ((nat_lit 268435456), (nat_lit 75577463709325070508305)), ((nat_lit
  268435456), (nat_lit 4741966466280391324176)), ((nat_lit 268435456), (nat_lit
  314747888589814772001)), ((nat_lit 268435456), (nat_lit 38046727411441217825)), ((nat_lit
  268435456), (nat_lit 1208928125774440011211265)), ((nat_lit 268435456), (nat_lit
  75560169885725159924225)), ((nat_lit 268435456), (nat_lit 4724672642680480740096)), ((nat_lit
  268435456), (nat_lit 20752903811530633745)), ((nat_lit 268435456), (nat_lit
  1208925891673400303157521)), ((nat_lit 268435456), (nat_lit 2417851711588269452951825)),
  ((nat_lit 268435456), (nat_lit 75557935784685451870481)), ((nat_lit 268435456), (nat_lit
  1284483755699554601664785)), ((nat_lit 268435456), (nat_lit 151115799810839750377745)),
  ((nat_lit 268435456), (nat_lit 4722438541640772686352)), ((nat_lit 268435456), (nat_lit
  1213648258456509922480656)), ((nat_lit 268435456), (nat_lit 80280302567795071193616)), ((nat_lit
  268435456), (nat_lit 1209221039878819345928481)), ((nat_lit 268435456), (nat_lit
  75853083990104494641441)), ((nat_lit 268435456), (nat_lit 5017586747059815457312)), ((nat_lit
  268435456), (nat_lit 18518802771822580001)), ((nat_lit 268435456), (nat_lit
  1208944338717640972374305)), ((nat_lit 268435456), (nat_lit 75576382828926121087265)), ((nat_lit
  268435456), (nat_lit 4740885585881441903136)), ((nat_lit 268435456), (nat_lit
  313667008190865350961)), ((nat_lit 268435456), (nat_lit 36965847012491796785)), ((nat_lit
  268435456), (nat_lit 1208927044894041061790225)), ((nat_lit 268435456), (nat_lit
  75559089005326210503185)), ((nat_lit 268435456), (nat_lit 4723591762281531319056)), ((nat_lit
  268435456), (nat_lit 19672023412581212705)), ((nat_lit 268435456), (nat_lit
  1208925964013642112369185)), ((nat_lit 268435456), (nat_lit 75558008124927261082145)), ((nat_lit
  268435456), (nat_lit 4722510881882581898016)), ((nat_lit 268435456), (nat_lit
  18591143013631791665)), ((nat_lit 536870912), (nat_lit 1208925819633398452326673)), ((nat_lit
  536870912), (nat_lit 2417851639548267602120977)), ((nat_lit 536870912), (nat_lit
  75557863744683601039633)), ((nat_lit 536870912), (nat_lit 1284483683659552750833937)), ((nat_lit
  536870912), (nat_lit 151115727770837899546897)), ((nat_lit 536870912), (nat_lit
  4722366501638921855504)), ((nat_lit 536870912), (nat_lit 1213648186416508071649808)), ((nat_lit
  536870912), (nat_lit 18446762769971749153)), ((nat_lit 536870912), (nat_lit
  1208944266677639121543457)), ((nat_lit 536870912), (nat_lit 75576310788924270256417)), ((nat_lit
  536870912), (nat_lit 36893807010640965937))]
/-- The packed raises of the exponents of numerators. -/
def Et82 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 1213648186116268113268992)), ((nat_lit
  268435456), (nat_lit
  2422574006031137263063296)), ((nat_lit 268435456), (nat_lit 80280230227553261981952)), ((nat_lit
  268435456), (nat_lit 1289206050142422411776256)), ((nat_lit 268435456), (nat_lit
  155838094253707560489216)), ((nat_lit 268435456), (nat_lit 1209220967538577536716817)),
  ((nat_lit 268435456), (nat_lit 2418146787453446686511121)), ((nat_lit 268435456), (nat_lit
  75853011649862685429777)), ((nat_lit 268435456), (nat_lit 1284778831564731835224081)), ((nat_lit
  268435456), (nat_lit 151410875676016983937041)), ((nat_lit 268435456), (nat_lit
  5017514406818006245648)), ((nat_lit 268435456), (nat_lit 1213943334321687156039952)), ((nat_lit
  268435456), (nat_lit 80575378432972304752912)), ((nat_lit 268435456), (nat_lit
  1209516115743996579487777)), ((nat_lit 268435456), (nat_lit 76148159855281728200737)), ((nat_lit
  268435456), (nat_lit 5312662612237049016608)), ((nat_lit 268435456), (nat_lit
  1208944266377399163162641)), ((nat_lit 268435456), (nat_lit 2417870086292268312956945)),
  ((nat_lit 268435456), (nat_lit 75576310488684311875601)), ((nat_lit 268435456), (nat_lit
  1284502130403553461669905)), ((nat_lit 268435456), (nat_lit 151134174514838610382865)),
  ((nat_lit 268435456), (nat_lit 4740813245639632691472)), ((nat_lit 268435456), (nat_lit
  1213666633160508782485776)), ((nat_lit 268435456), (nat_lit 80298677271793931198736)), ((nat_lit
  268435456), (nat_lit 313594667949056139297)), ((nat_lit 268435456), (nat_lit
  1209239414582818205933601)), ((nat_lit 268435456), (nat_lit 75871458694103354646561)), ((nat_lit
  268435456), (nat_lit 5035961451058675462432)), ((nat_lit 268435456), (nat_lit
  608742873368098910257)), ((nat_lit 268435456), (nat_lit 1208962713421639832379425)), ((nat_lit
  268435456), (nat_lit 75594757532924981092385)), ((nat_lit 268435456), (nat_lit
  4759260289880301908256)), ((nat_lit 268435456), (nat_lit 332041712189725356081)), ((nat_lit
  268435456), (nat_lit 1208926972553799252578561)), ((nat_lit 268435456), (nat_lit
  2417852792468668402372865)), ((nat_lit 268435456), (nat_lit 75559016665084401291521)), ((nat_lit
  268435456), (nat_lit 1284484836579953551085825)), ((nat_lit 268435456), (nat_lit
  151116880691238699798785)), ((nat_lit 268435456), (nat_lit 4723519422039722107392)), ((nat_lit
  268435456), (nat_lit 1213649339336908871901696)), ((nat_lit 268435456), (nat_lit
  80281383448194020614656)), ((nat_lit 268435456), (nat_lit 1209222120759218295349521)), ((nat_lit
  268435456), (nat_lit 75854164870503444062481)), ((nat_lit 268435456), (nat_lit
  5018667627458764878352)), ((nat_lit 268435456), (nat_lit 19599683170772001041)), ((nat_lit
  268435456), (nat_lit 1208945419598039921795345)), ((nat_lit 268435456), (nat_lit
  75577463709325070508305)), ((nat_lit 268435456), (nat_lit 4741966466280391324176)), ((nat_lit
  268435456), (nat_lit 314747888589814772001)), ((nat_lit 268435456), (nat_lit
  38046727411441217825)), ((nat_lit 268435456), (nat_lit 1208928125774440011211265)), ((nat_lit
  268435456), (nat_lit 75560169885725159924225)), ((nat_lit 268435456), (nat_lit
  4724672642680480740096)), ((nat_lit 268435456), (nat_lit 20752903811530633745)), ((nat_lit
  268435456), (nat_lit 1208925891673400303157521)), ((nat_lit 268435456), (nat_lit
  2417851711588269452951825)), ((nat_lit 268435456), (nat_lit 75557935784685451870481)), ((nat_lit
  268435456), (nat_lit 1284483755699554601664785)), ((nat_lit 268435456), (nat_lit
  151115799810839750377745)), ((nat_lit 268435456), (nat_lit 4722438541640772686352)), ((nat_lit
  268435456), (nat_lit 1213648258456509922480656)), ((nat_lit 268435456), (nat_lit
  80280302567795071193616)), ((nat_lit 268435456), (nat_lit 1209221039878819345928481)), ((nat_lit
  268435456), (nat_lit 75853083990104494641441)), ((nat_lit 268435456), (nat_lit
  5017586747059815457312)), ((nat_lit 268435456), (nat_lit 18518802771822580001)), ((nat_lit
  268435456), (nat_lit 1208944338717640972374305)), ((nat_lit 268435456), (nat_lit
  75576382828926121087265)), ((nat_lit 268435456), (nat_lit 4740885585881441903136)), ((nat_lit
  268435456), (nat_lit 313667008190865350961)), ((nat_lit 268435456), (nat_lit
  36965847012491796785)), ((nat_lit 268435456), (nat_lit 1208927044894041061790225)), ((nat_lit
  268435456), (nat_lit 75559089005326210503185)), ((nat_lit 268435456), (nat_lit
  4723591762281531319056)), ((nat_lit 268435456), (nat_lit 19672023412581212705)), ((nat_lit
  268435456), (nat_lit 1208925964013642112369185)), ((nat_lit 268435456), (nat_lit
  75558008124927261082145)), ((nat_lit 268435456), (nat_lit 4722510881882581898016)), ((nat_lit
  268435456), (nat_lit 18591143013631791665)), ((nat_lit 536870912), (nat_lit
  1208925819633398452326673)), ((nat_lit 536870912), (nat_lit 2417851639548267602120977)),
  ((nat_lit 536870912), (nat_lit 75557863744683601039633)), ((nat_lit 536870912), (nat_lit
  1284483683659552750833937)), ((nat_lit 536870912), (nat_lit 151115727770837899546897)),
  ((nat_lit 536870912), (nat_lit 4722366501638921855504)), ((nat_lit 536870912), (nat_lit
  1213648186416508071649808)), ((nat_lit 536870912), (nat_lit 18446762769971749153)), ((nat_lit
  536870912), (nat_lit 1208944266677639121543457)), ((nat_lit 536870912), (nat_lit
  75576310788924270256417)), ((nat_lit 536870912), (nat_lit 36893807010640965937))]
/-- The rows as pairs of natural numbers. -/
def V82 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 0)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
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
def C82 : Cols := ⟨[(nat_lit 1606938044258990275540602293400817737968304386357272827133952),
  (nat_lit
  1569275433846670189599148415457052050126981435596000460800), (nat_lit
  1532495540865887498559406682285755285010188802855010303), (nat_lit
  1496577676625484789300228404146393460161033483060224), (nat_lit
  1461501635971103977857581129852569474432529073152), (nat_lit
  1427246332907018268541922915640133086476238848), (nat_lit
  1392436774669744867158375723436073502639104), (nat_lit
  5440527588061453108558281563267472030721), (nat_lit 1330527338889299953738083803044250624)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 1208925819914869149794304), (nat_lit
  75557864026154298507264), (nat_lit 4722366783109619323135), (nat_lit 295148205419042770960),
  (nat_lit 18447044240669216784), (nat_lit 1153220640758632704), (nat_lit 72340241809211664),
  (nat_lit 0), (nat_lit 300239958380816)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881950614229263), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
