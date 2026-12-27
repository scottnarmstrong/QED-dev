/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 67 to 67 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 67: 7 lines -/

/-- The exponents of the class 67. -/
noncomputable def A67 : List (List ℕ) := [(nat_lit 1048593), (nat_lit 1048833), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052928),
  (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118224),
  (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904),
  (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit 2101504),
  (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784), (nat_lit 16777233),
  (nat_lit 16777473), (nat_lit 16777729), (nat_lit 16781328), (nat_lit 16781568), (nat_lit
  16781824), (nat_lit 16785424), (nat_lit 16785664), (nat_lit 16842753), (nat_lit 16842768),
  (nat_lit 16843008), (nat_lit 16843009), (nat_lit 16843264), (nat_lit 16846848), (nat_lit
  16846864), (nat_lit 16847104), (nat_lit 16850944), (nat_lit 16908289), (nat_lit 16908304),
  (nat_lit 16908544), (nat_lit 16912384), (nat_lit 17825793), (nat_lit 17825808), (nat_lit
  17825809), (nat_lit 17826048), (nat_lit 17826049), (nat_lit 17826304), (nat_lit 17829888),
  (nat_lit 17829904), (nat_lit 17830144), (nat_lit 17833984), (nat_lit 17891329), (nat_lit
  17891344), (nat_lit 17891584), (nat_lit 17895424), (nat_lit 18874369), (nat_lit 18874384),
  (nat_lit 18874624), (nat_lit 18878464), (nat_lit 33554449), (nat_lit 33554689), (nat_lit
  33558544), (nat_lit 33558784), (nat_lit 33619969), (nat_lit 33619984), (nat_lit 33620224),
  (nat_lit 33624064), (nat_lit 34603009), (nat_lit 34603024), (nat_lit 34603264), (nat_lit
  34607104)].map (digsK 7)
/-- The exponents of the class 67 with the total power of the variables off the face, packed. -/
def tE67 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1048593) (nat_lit 0)
  .leaf) (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0) .leaf)) (nat_lit 1053184)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024)
  (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) (.node (.node .leaf (nat_lit 1114128) (nat_lit
  0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf))) (nat_lit 1114369) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf)
  (nat_lit 1118224) (nat_lit 0) (.node (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit
  1122304) (nat_lit 0) .leaf)) (nat_lit 1179649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0)
  (.node .leaf (nat_lit 2097169) (nat_lit 0) .leaf)))) (nat_lit 2097409) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0)
  .leaf) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf)
  (nat_lit 2162944) (nat_lit 0) .leaf)) (nat_lit 2166784) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16777233) (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) .leaf) (nat_lit 16777729)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit 16781568)
  (nat_lit 0) .leaf))) (nat_lit 16781824) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit
  0) (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0)
  .leaf)) (nat_lit 16843009) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16843264) (nat_lit 0)
  .leaf) (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) (.node .leaf
  (nat_lit 16847104) (nat_lit 0) .leaf))))) (nat_lit 16850944) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16908289) (nat_lit 0) .leaf) (nat_lit 16908304) (nat_lit 0)
  .leaf) (nat_lit 16908544) (nat_lit 0) (.node (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf)
  (nat_lit 17825793) (nat_lit 0) .leaf)) (nat_lit 17825808) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17826304) (nat_lit 0) .leaf) (nat_lit 17829888)
  (nat_lit 0) .leaf))) (nat_lit 17829904) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  17830144) (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit
  0) (.node (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0)
  .leaf)) (nat_lit 17895424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18874369) (nat_lit 0)
  .leaf) (nat_lit 18874384) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) (.node .leaf
  (nat_lit 18878464) (nat_lit 0) .leaf)))) (nat_lit 33554449) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0) .leaf)
  (nat_lit 33558784) (nat_lit 0) (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf)
  (nat_lit 33619984) (nat_lit 0) .leaf)) (nat_lit 33620224) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) .leaf) (nat_lit 34603024)
  (nat_lit 0) (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf))) (nat_lit 34607104) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 268435473) (nat_lit 0) .leaf) (nat_lit 268435713)
  (nat_lit 0) .leaf) (nat_lit 268435969) (nat_lit 0) (.node (.node .leaf (nat_lit 268439568)
  (nat_lit 0) .leaf) (nat_lit 268439808) (nat_lit 0) .leaf)) (nat_lit 268440064) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 268443664) (nat_lit 0) .leaf) (nat_lit 268443904) (nat_lit
  0) .leaf) (nat_lit 268500993) (nat_lit 0) (.node .leaf (nat_lit 268501008) (nat_lit 0)
  .leaf)))))) (nat_lit 268501248) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 268501249) (nat_lit 0) .leaf) (nat_lit 268501504) (nat_lit 0) .leaf) (nat_lit
  268505088) (nat_lit 0) (.node (.node .leaf (nat_lit 268505104) (nat_lit 0) .leaf) (nat_lit
  268505344) (nat_lit 0) .leaf)) (nat_lit 268509184) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 268566529) (nat_lit 0) .leaf) (nat_lit 268566544) (nat_lit 0) .leaf) (nat_lit
  268566784) (nat_lit 0) (.node (.node .leaf (nat_lit 268570624) (nat_lit 0) .leaf) (nat_lit
  269484033) (nat_lit 0) .leaf))) (nat_lit 269484048) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 269484049) (nat_lit 0) .leaf) (nat_lit 269484288) (nat_lit 0) .leaf) (nat_lit
  269484289) (nat_lit 0) (.node (.node .leaf (nat_lit 269484544) (nat_lit 0) .leaf) (nat_lit
  269488128) (nat_lit 0) .leaf)) (nat_lit 269488144) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 269488384) (nat_lit 0) .leaf) (nat_lit 269492224) (nat_lit 0) .leaf) (nat_lit
  269549568) (nat_lit 0) (.node .leaf (nat_lit 269549569) (nat_lit 0) .leaf)))) (nat_lit
  269549584) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 269549824) (nat_lit 0)
  .leaf) (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit 269615104) (nat_lit 0) (.node (.node
  .leaf (nat_lit 270532609) (nat_lit 0) .leaf) (nat_lit 270532624) (nat_lit 0) .leaf)) (nat_lit
  270532864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 270536704) (nat_lit 0) .leaf)
  (nat_lit 270598144) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285212688) (nat_lit 0) .leaf) (nat_lit 285212689) (nat_lit 0) .leaf))) (nat_lit
  285212928) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 285212929) (nat_lit 0) .leaf)
  (nat_lit 285213184) (nat_lit 0) .leaf) (nat_lit 285216768) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285216784) (nat_lit 0) .leaf) (nat_lit 285217024) (nat_lit 0) .leaf)) (nat_lit
  285220864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285278208) (nat_lit 0) .leaf)
  (nat_lit 285278209) (nat_lit 0) .leaf) (nat_lit 285278224) (nat_lit 0) (.node .leaf (nat_lit
  285278464) (nat_lit 0) .leaf))))) (nat_lit 285282304) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 285343744) (nat_lit 0) .leaf) (nat_lit 286261248) (nat_lit 0)
  .leaf) (nat_lit 286261249) (nat_lit 0) (.node (.node .leaf (nat_lit 286261264) (nat_lit 0)
  .leaf) (nat_lit 286261504) (nat_lit 0) .leaf)) (nat_lit 286265344) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 286326784) (nat_lit 0) .leaf) (nat_lit 287309824) (nat_lit 0) .leaf)
  (nat_lit 301989889) (nat_lit 0) (.node (.node .leaf (nat_lit 301989904) (nat_lit 0) .leaf)
  (nat_lit 301990144) (nat_lit 0) .leaf))) (nat_lit 301993984) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 302055424) (nat_lit 0) .leaf) (nat_lit 303038464) (nat_lit 0) .leaf)
  (nat_lit 536870913) (nat_lit 0) (.node (.node .leaf (nat_lit 536870928) (nat_lit 0) .leaf)
  (nat_lit 536870929) (nat_lit 0) .leaf)) (nat_lit 536871168) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536871169) (nat_lit 0) .leaf) (nat_lit 536871424) (nat_lit 0) .leaf) (nat_lit
  536875008) (nat_lit 0) (.node .leaf (nat_lit 536875024) (nat_lit 0) .leaf)))) (nat_lit
  536875264) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 536879104) (nat_lit 0)
  .leaf) (nat_lit 536936448) (nat_lit 0) .leaf) (nat_lit 536936449) (nat_lit 0) (.node (.node
  .leaf (nat_lit 536936464) (nat_lit 0) .leaf) (nat_lit 536936704) (nat_lit 0) .leaf)) (nat_lit
  536940544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 537001984) (nat_lit 0) .leaf)
  (nat_lit 537919488) (nat_lit 0) .leaf) (nat_lit 537919489) (nat_lit 0) (.node .leaf (nat_lit
  537919504) (nat_lit 0) .leaf))) (nat_lit 537919744) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 537923584) (nat_lit 0) .leaf) (nat_lit 537985024) (nat_lit 0) .leaf) (nat_lit
  538968064) (nat_lit 0) (.node (.node .leaf (nat_lit 553648128) (nat_lit 0) .leaf) (nat_lit
  553648144) (nat_lit 0) .leaf)) (nat_lit 553648384) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 553652224) (nat_lit 0) .leaf) (nat_lit 553713664) (nat_lit 0) .leaf) (nat_lit
  554696704) (nat_lit 0) (.node .leaf (nat_lit 570425344) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E67 : List (List ℕ) := (keysK tE67).map (digsK 8)
/-- The rows of the class 67, with the losses. -/
def U67 : List (List ℤ) := [[-2, -2, -1, -1, -1, 0, 0, 4], [-2, 0, 0, -1, 0, 0, 0, 2], [0, -2, -1,
  0, 0, 0, 0, 2], [0, 0,
  0, 0, 0, 1, 1, -1, 1], [0, 1, 1, 0, 1, 0, 1, -1, 1], [0, 1, 1, 0, 1, 1, 0, -1, 1], [0, 1, 1, 0,
  1, 1, 1, -2, 1], [1, 0, 0, 1, 1, 0, 1, -1, 1], [1, 0, 0, 1, 1, 1, 0, -1, 1], [1, 0, 0, 1, 1, 1,
  1, -2, 1], [1, 1, 1, 1, 0, 0, 0, -1, 1], [1, 1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2,
  1], [1, 1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0,
  0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0,
  0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 67. -/
def S67 : List (List ℤ × List (List ℤ)) := [([-2, -2, -1, -1, -1, 0, 0, 4], [[0, 2, 0, 0, 0, 0, 0,
  1], [0, 2, 0, 0, 0, 0, 2, 1], [0, 2, 0,
  0, 0, 2, 0, 1], [2, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 2, 1], [2, 0, 0, 0, 0, 2, 0, 1]]),
  ([1, 1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 0,
  2, 0, 0, 1], [0, 0, 0, 0, 2, 2, 0, 1], [0, 0, 0, 2, 0, 0, 0, 1], [0, 0, 0, 2, 0, 2, 0, 1], [0,
  0, 2, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0,
  2, 0, 2, 1], [0, 0, 0, 2, 0, 0, 2, 1], [0, 0, 2, 0, 0, 0, 2, 1]]), ([0, 1, 1, 0, 1, 1, 1, -2,
  1], [[0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 2, 2, 0, 0, 1], [0, 0, 2, 2, 0, 0, 0, 1], [0, 1, 0, 2,
  0, 0, 1, 1], [0, 1, 0, 2, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 2, 0, 0, 1], [1,
  0, 2, 0, 0, 0, 0, 1]]), ([-2, 0, 0, -1, 0, 0, 0, 2], [[1, 0, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 0,
  2, 1, 1], [1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 0, 2, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0,
  0, 0, 1, 2, 0, 1], [1, 0, 0, 0, 2, 0, 1, 1], [1, 0, 0, 0, 2, 1, 0, 1], [1, 0, 1, 0, 0, 0, 1, 1],
  [1, 0, 1, 0, 0, 0, 2, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1], [1, 0, 2, 0, 0, 0,
  1, 1], [1, 0, 2, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 2, 1], [1, 1, 0,
  0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 2, 0, 1]]), ([0, 1, 1, 0, 1, 0, 1, -1, 1], [[0, 0, 0, 1, 0, 2,
  1, 1], [0, 0, 0, 1, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 0, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 0,
  2, 1, 1, 0, 1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1, 0, 2, 0, 1], [0, 0, 1, 2, 0, 1, 0, 1],
  [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1]]), ([0, 1, 1, 0, 1, 1, 0, -1, 1], [[0, 0, 0,
  1, 0, 1, 2, 1], [0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0, 0, 0, 2, 1, 0, 1, 1],
  [0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 2, 1], [0, 0, 1, 2, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0,
  1, 1], [0, 1, 0, 1, 0, 0, 2, 1]]), ([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 1, 1, 1, 1], [0,
  0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 0, 3, 0, 0, 1], [0, 0, 0, 1, 2, 0, 0,
  1], [0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 2, 0, 0, 0, 1, 1], [0, 0, 2, 0, 0, 1, 0, 1], [0, 0, 2, 1,
  0, 0, 0, 1], [0, 0, 3, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 2, 0, 0, 1], [0,
  1, 0, 1, 1, 0, 0, 1], [0, 1, 1, 1, 0, 0, 0, 1], [0, 1, 2, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 0, 1,
  1], [0, 2, 0, 0, 0, 1, 0, 1], [0, 3, 0, 2, 0, 0, 1, 2], [0, 3, 0, 2, 0, 1, 0, 2]]), ([1, 0, 0,
  1, 1, 0, 1, -1, 1], [[0, 0, 1, 0, 0, 2, 1, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 1, 0, 1, 2, 0,
  1], [0, 0, 2, 0, 1, 0, 0, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 3, 0, 1, 0, 0, 1], [0, 0, 3, 1,
  0, 0, 0, 1], [0, 1, 0, 0, 0, 2, 1, 1], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 0, 1, 2, 0, 1], [0,
  1, 1, 0, 1, 0, 0, 1], [0, 1, 2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 1, 1, 1], [0, 3, 0, 0, 2, 1, 0,
  2], [0, 3, 0, 0, 2, 3, 0, 2], [0, 3, 0, 2, 0, 3, 0, 2], [1, 0, 6, 0, 0, 0, 1, 2]]), ([1, 1, 1,
  1, 0, 0, 0, -1, 1], [[0, 0, 0, 1, 3, 0, 0, 1], [0, 0, 1, 0, 0, 1, 2, 1], [0, 0, 1, 0, 1, 0, 1,
  1], [0, 0, 1, 0, 1, 0, 2, 1], [0, 0, 1, 0, 2, 0, 0, 1], [0, 0, 1, 0, 3, 0, 0, 1], [0, 1, 0, 0,
  0, 1, 2, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 1, 0, 2, 1], [0, 1, 0, 0, 2, 0, 1, 1], [0,
  1, 0, 0, 2, 1, 0, 1]]), ([1, 0, 0, 1, 1, 1, 0, -1, 1], [[0, 0, 2, 0, 0, 1, 1, 1], [0, 3, 0, 0,
  2, 0, 1, 2], [0, 3, 0, 0, 2, 0, 3, 2], [0, 3, 0, 2, 0, 0, 3, 2], [0, 5, 0, 0, 2, 1, 1, 3], [0,
  5, 0, 2, 0, 1, 1, 3], [1, 3, 0, 0, 0, 1, 1, 2], [2, 0, 8, 0, 0, 1, 1, 3]]), ([0, -2, -1, 0, 0,
  0, 0, 2], [[0, 0, 2, 0, 1, 0, 1, 1], [0, 0, 2, 0, 1, 1, 0, 1], [0, 0, 2, 0, 2, 0, 0, 1], [0, 0,
  2, 1, 0, 0, 1, 1], [0, 0, 2, 1, 0, 1, 0, 1]]), ([1, 0, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 1, 1, 1,
  0, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1]]), ([0, 0, 0, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 1, 2, 0, 1, 1],
  [0, 0, 0, 1, 2, 1, 0, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0, 1, 0, 2, 1, 0, 1]])]
theorem ok67 : FacetFamily.Ok 7 (A67.map fun a => (a, 1)) U67 ![24, 24, 40, 40, 46, 63, 63] 80 4
  S67 :=
  by decide +kernel
/-- The facet family of the class 67. -/
noncomputable def F67 : FacetFamily 7 := FacetFamily.ofCheck (A67.map fun a => (a, 1)) U67 _ _ 4
  S67 ok67
/-- The packed raises of the exponents. -/
def As67 : List ℕ := [(nat_lit 20551757380475348463910912), (nat_lit 19418389424586633612624129),
  (nat_lit
  19493947293116314255687680), (nat_lit 1213666633124151313825809), (nat_lit
  80298677235436462539026), (nat_lit 155856545765117105602577), (nat_lit
  1218389004410860543672320), (nat_lit 85021048522145692385537), (nat_lit
  19343126708764872413282817), (nat_lit 1209239414545361527701537), (nat_lit
  75871458656646676414754), (nat_lit 19418684577294553056346368), (nat_lit
  151429327186327319478305), (nat_lit 5035961413675263197714), (nat_lit
  1213961785832070757548048), (nat_lit 80593829943355906261265), (nat_lit 9758332700384493044225),
  (nat_lit 19343421861472791857005056), (nat_lit 1209534567253280971423776), (nat_lit
  76166611364566120136993), (nat_lit 5331114121594706919953), (nat_lit
  20551775832004569809817600), (nat_lit 19418407876115854958530817), (nat_lit
  1213685084653372659732497), (nat_lit 80317128764657808445714), (nat_lit
  19343145160294093759189505), (nat_lit 1209257866074582873608225), (nat_lit
  75889910185868022321442), (nat_lit 5054412942896609104402), (nat_lit
  20551740086388892543025152), (nat_lit 19418372130500177691738369), (nat_lit
  19493929999029858334801920), (nat_lit 1213649339037695392940049), (nat_lit
  80281383148980541653266), (nat_lit 155839251678661184716817), (nat_lit
  1218371710324404622786560), (nat_lit 85003754435689771499777), (nat_lit
  19343109414678416492397057), (nat_lit 1209222120458905606815777), (nat_lit
  75854164570190755528994), (nat_lit 19418667283208097135460608), (nat_lit
  151412033099871398592545), (nat_lit 5018667327219342311954), (nat_lit
  1213944491745614836662288), (nat_lit 80576535856899985375505), (nat_lit 9741038613928572158465),
  (nat_lit 19343404567386335936119296), (nat_lit 1209517273166825050538016), (nat_lit
  76149317278110199251233), (nat_lit 5313820035138786034193), (nat_lit
  19342832713499718394581506), (nat_lit 1208945419280207509000226), (nat_lit
  20551758537918113888931840), (nat_lit 75577463391492657713443), (nat_lit
  19418390582029399037645057), (nat_lit 151135331921173300776994), (nat_lit
  4741966148521244496403), (nat_lit 1213667790566916738846737), (nat_lit 80299834678201887559954),
  (nat_lit 9464337435230474342914), (nat_lit 19343127866207637838303745), (nat_lit
  1209240571988126952722465), (nat_lit 75872616099412101435682), (nat_lit 5037118856440688218642),
  (nat_lit 19342851165028939740488194), (nat_lit 1208963870809428854906914), (nat_lit
  75595914920714003620131), (nat_lit 4760417677742590403091), (nat_lit
  20551741243831657968046080), (nat_lit 19418373287942943116759297), (nat_lit
  1213650496480460817960977), (nat_lit 80282540591745966674194), (nat_lit
  19343110572121181917417985), (nat_lit 1209223277901671031836705), (nat_lit
  75855322012956180549922), (nat_lit 5019824769984767332882), (nat_lit
  19342833870942483819602434), (nat_lit 1208946576722972934021154), (nat_lit
  75578620834258082734371), (nat_lit 4743123591286669517331)]
/-- The packed raises of all exponents. -/
def Es67 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 20551757380475348463910912)), ((nat_lit 0),
  (nat_lit
  19418389424586633612624129)), ((nat_lit 0), (nat_lit 19493947293116314255687680)), ((nat_lit 0),
  (nat_lit 1213666633124151313825809)), ((nat_lit 0), (nat_lit 80298677235436462539026)),
  ((nat_lit 0), (nat_lit 155856545765117105602577)), ((nat_lit 0), (nat_lit
  1218389004410860543672320)), ((nat_lit 0), (nat_lit 85021048522145692385537)), ((nat_lit 0),
  (nat_lit 19343126708764872413282817)), ((nat_lit 0), (nat_lit 1209239414545361527701537)),
  ((nat_lit 0), (nat_lit 75871458656646676414754)), ((nat_lit 0), (nat_lit
  19418684577294553056346368)), ((nat_lit 0), (nat_lit 151429327186327319478305)), ((nat_lit 0),
  (nat_lit 5035961413675263197714)), ((nat_lit 0), (nat_lit 1213961785832070757548048)), ((nat_lit
  0), (nat_lit 80593829943355906261265)), ((nat_lit 0), (nat_lit 9758332700384493044225)),
  ((nat_lit 0), (nat_lit 19343421861472791857005056)), ((nat_lit 0), (nat_lit
  1209534567253280971423776)), ((nat_lit 0), (nat_lit 76166611364566120136993)), ((nat_lit 0),
  (nat_lit 5331114121594706919953)), ((nat_lit 0), (nat_lit 20551775832004569809817600)),
  ((nat_lit 0), (nat_lit 19418407876115854958530817)), ((nat_lit 0), (nat_lit
  1213685084653372659732497)), ((nat_lit 0), (nat_lit 80317128764657808445714)), ((nat_lit 0),
  (nat_lit 19343145160294093759189505)), ((nat_lit 0), (nat_lit 1209257866074582873608225)),
  ((nat_lit 0), (nat_lit 75889910185868022321442)), ((nat_lit 0), (nat_lit
  5054412942896609104402)), ((nat_lit 0), (nat_lit 20551740086388892543025152)), ((nat_lit 0),
  (nat_lit 19418372130500177691738369)), ((nat_lit 0), (nat_lit 19493929999029858334801920)),
  ((nat_lit 0), (nat_lit 1213649339037695392940049)), ((nat_lit 0), (nat_lit
  80281383148980541653266)), ((nat_lit 0), (nat_lit 155839251678661184716817)), ((nat_lit 0),
  (nat_lit 1218371710324404622786560)), ((nat_lit 0), (nat_lit 85003754435689771499777)),
  ((nat_lit 0), (nat_lit 19343109414678416492397057)), ((nat_lit 0), (nat_lit
  1209222120458905606815777)), ((nat_lit 0), (nat_lit 75854164570190755528994)), ((nat_lit 0),
  (nat_lit 19418667283208097135460608)), ((nat_lit 0), (nat_lit 151412033099871398592545)),
  ((nat_lit 0), (nat_lit 5018667327219342311954)), ((nat_lit 0), (nat_lit
  1213944491745614836662288)), ((nat_lit 0), (nat_lit 80576535856899985375505)), ((nat_lit 0),
  (nat_lit 9741038613928572158465)), ((nat_lit 0), (nat_lit 19343404567386335936119296)),
  ((nat_lit 0), (nat_lit 1209517273166825050538016)), ((nat_lit 0), (nat_lit
  76149317278110199251233)), ((nat_lit 0), (nat_lit 5313820035138786034193)), ((nat_lit 0),
  (nat_lit 19342832713499718394581506)), ((nat_lit 0), (nat_lit 1208945419280207509000226)),
  ((nat_lit 0), (nat_lit 20551758537918113888931840)), ((nat_lit 0), (nat_lit
  75577463391492657713443)), ((nat_lit 0), (nat_lit 19418390582029399037645057)), ((nat_lit 0),
  (nat_lit 151135331921173300776994)), ((nat_lit 0), (nat_lit 4741966148521244496403)), ((nat_lit
  0), (nat_lit 1213667790566916738846737)), ((nat_lit 0), (nat_lit 80299834678201887559954)),
  ((nat_lit 0), (nat_lit 9464337435230474342914)), ((nat_lit 0), (nat_lit
  19343127866207637838303745)), ((nat_lit 0), (nat_lit 1209240571988126952722465)), ((nat_lit 0),
  (nat_lit 75872616099412101435682)), ((nat_lit 0), (nat_lit 5037118856440688218642)), ((nat_lit
  0), (nat_lit 19342851165028939740488194)), ((nat_lit 0), (nat_lit 1208963870809428854906914)),
  ((nat_lit 0), (nat_lit 75595914920714003620131)), ((nat_lit 0), (nat_lit
  4760417677742590403091)), ((nat_lit 0), (nat_lit 20551741243831657968046080)), ((nat_lit 0),
  (nat_lit 19418373287942943116759297)), ((nat_lit 0), (nat_lit 1213650496480460817960977)),
  ((nat_lit 0), (nat_lit 80282540591745966674194)), ((nat_lit 0), (nat_lit
  19343110572121181917417985)), ((nat_lit 0), (nat_lit 1209223277901671031836705)), ((nat_lit 0),
  (nat_lit 75855322012956180549922)), ((nat_lit 0), (nat_lit 5019824769984767332882)), ((nat_lit
  0), (nat_lit 19342833870942483819602434)), ((nat_lit 0), (nat_lit 1208946576722972934021154)),
  ((nat_lit 0), (nat_lit 75578620834258082734371)), ((nat_lit 0), (nat_lit
  4743123591286669517331)), ((nat_lit 268435456), (nat_lit 20551738933749966720532480)), ((nat_lit
  268435456), (nat_lit 19418370977861251869245697)), ((nat_lit 268435456), (nat_lit
  19493928846390932512309248)), ((nat_lit 268435456), (nat_lit 1213648186398769570447377)),
  ((nat_lit 268435456), (nat_lit 80280230510054719160594)), ((nat_lit 268435456), (nat_lit
  155838099039735362224145)), ((nat_lit 268435456), (nat_lit 1218370557685478800293888)),
  ((nat_lit 268435456), (nat_lit 85002601796763949007105)), ((nat_lit 268435456), (nat_lit
  19343108262039490669904385)), ((nat_lit 268435456), (nat_lit 1209220967819979784323105)),
  ((nat_lit 268435456), (nat_lit 75853011931264933036322)), ((nat_lit 268435456), (nat_lit
  19418666130569171312967936)), ((nat_lit 268435456), (nat_lit 151410880460945576099873)),
  ((nat_lit 268435456), (nat_lit 5017514688293519819282)), ((nat_lit 268435456), (nat_lit
  1213943339106689014169616)), ((nat_lit 268435456), (nat_lit 80575383217974162882833)), ((nat_lit
  268435456), (nat_lit 9739885975002749665793)), ((nat_lit 268435456), (nat_lit
  19343403414747410113626624)), ((nat_lit 268435456), (nat_lit 1209516120527899228045344)),
  ((nat_lit 268435456), (nat_lit 76148164639184376758561)), ((nat_lit 268435456), (nat_lit
  5312667396212963541521)), ((nat_lit 268435456), (nat_lit 19342831560860792572088834)), ((nat_lit
  268435456), (nat_lit 1208944266641281686507554)), ((nat_lit 268435456), (nat_lit
  20551757385279188066439168)), ((nat_lit 268435456), (nat_lit 75576310752566835220771)),
  ((nat_lit 268435456), (nat_lit 19418389429390473215152385)), ((nat_lit 268435456), (nat_lit
  151134179282247478284322)), ((nat_lit 268435456), (nat_lit 4740813509595422003731)), ((nat_lit
  268435456), (nat_lit 1213666637927990916354065)), ((nat_lit 268435456), (nat_lit
  80298682039276065067282)), ((nat_lit 268435456), (nat_lit 9463184796304651850242)), ((nat_lit
  268435456), (nat_lit 313594930805635879459)), ((nat_lit 268435456), (nat_lit
  19343126713568712015811073)), ((nat_lit 268435456), (nat_lit 1209239419349201130229793)),
  ((nat_lit 268435456), (nat_lit 75871463460486278943010)), ((nat_lit 268435456), (nat_lit
  5035966217514865725970)), ((nat_lit 268435456), (nat_lit 608747638725079601698)), ((nat_lit
  268435456), (nat_lit 19342850012390013917995522)), ((nat_lit 268435456), (nat_lit
  1208962718170503032414242)), ((nat_lit 268435456), (nat_lit 75594762281788181127459)), ((nat_lit
  268435456), (nat_lit 4759265038816767910419)), ((nat_lit 268435456), (nat_lit
  332046460026981786147)), ((nat_lit 268435456), (nat_lit 19342814266774336651203074)), ((nat_lit
  268435456), (nat_lit 1208926972554825765621794)), ((nat_lit 268435456), (nat_lit
  20551740091192732145553408)), ((nat_lit 268435456), (nat_lit 75559016666110914335011)),
  ((nat_lit 268435456), (nat_lit 19418372135304017294266625)), ((nat_lit 268435456), (nat_lit
  151116885195791557398562)), ((nat_lit 268435456), (nat_lit 4723519423139501117971)), ((nat_lit
  268435456), (nat_lit 1213649343841534995468305)), ((nat_lit 268435456), (nat_lit
  80281387952820144181522)), ((nat_lit 268435456), (nat_lit 9445890709848730964482)), ((nat_lit
  268435456), (nat_lit 296300844349714993699)), ((nat_lit 268435456), (nat_lit
  19343109419482256094925313)), ((nat_lit 268435456), (nat_lit 1209222125262745209344033)),
  ((nat_lit 268435456), (nat_lit 75854169374030358057250)), ((nat_lit 268435456), (nat_lit
  5018672131058944840210)), ((nat_lit 268435456), (nat_lit 591453552269158715938)), ((nat_lit
  268435456), (nat_lit 19599665651617178148)), ((nat_lit 268435456), (nat_lit
  19342832718303557997109762)), ((nat_lit 268435456), (nat_lit 1208945424084047111528482)),
  ((nat_lit 268435456), (nat_lit 75577468195332260241699)), ((nat_lit 268435456), (nat_lit
  4741970952360847024659)), ((nat_lit 268435456), (nat_lit 314752373571060900387)), ((nat_lit
  268435456), (nat_lit 38051194872963084836)), ((nat_lit 268435456), (nat_lit
  19342815424217102076224002)), ((nat_lit 268435456), (nat_lit 1208928129997591190642722)),
  ((nat_lit 268435456), (nat_lit 75560174108876339355939)), ((nat_lit 268435456), (nat_lit
  4724676865904926138899)), ((nat_lit 268435456), (nat_lit 297458287115140014627)), ((nat_lit
  268435456), (nat_lit 20757108417042199076)), ((nat_lit 536870912), (nat_lit
  19342813114135410828710402)), ((nat_lit 536870912), (nat_lit 1208925819915899943129122)),
  ((nat_lit 536870912), (nat_lit 20551738938553806323060736)), ((nat_lit 536870912), (nat_lit
  75557864027185091842339)), ((nat_lit 536870912), (nat_lit 19418370982665091471773953)),
  ((nat_lit 536870912), (nat_lit 151115732556865734905890)), ((nat_lit 536870912), (nat_lit
  4722366784213678625299)), ((nat_lit 536870912), (nat_lit 1213648191202609172975633)), ((nat_lit
  536870912), (nat_lit 80280235313894321688850)), ((nat_lit 536870912), (nat_lit
  9444738070922908471810)), ((nat_lit 536870912), (nat_lit 295148205423892501027)), ((nat_lit
  536870912), (nat_lit 19343108266843330272432641)), ((nat_lit 536870912), (nat_lit
  1209220972623819386851361)), ((nat_lit 536870912), (nat_lit 75853016735104535564578)), ((nat_lit
  536870912), (nat_lit 5017519492133122347538)), ((nat_lit 536870912), (nat_lit
  590300913343336223266)), ((nat_lit 536870912), (nat_lit 18447026725794685476)), ((nat_lit
  536870912), (nat_lit 19342831565664632174617090)), ((nat_lit 536870912), (nat_lit
  1208944271445121289035810)), ((nat_lit 536870912), (nat_lit 75576315556406437749027)), ((nat_lit
  536870912), (nat_lit 4740818313435024531987)), ((nat_lit 536870912), (nat_lit
  313599734645238407715)), ((nat_lit 536870912), (nat_lit 36898555947140592164)), ((nat_lit
  536870912), (nat_lit 1152940269873799716)), ((nat_lit 536870912), (nat_lit
  1208926977358665368150050)), ((nat_lit 536870912), (nat_lit 75559021469950516863267)), ((nat_lit
  536870912), (nat_lit 4723524226979103646227)), ((nat_lit 536870912), (nat_lit
  296305648189317521955)), ((nat_lit 536870912), (nat_lit 19604469491219706404)), ((nat_lit
  536870912), (nat_lit 2310383035298820644))]
/-- The packed raises of the exponents of numerators. -/
def Et67 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 20551738933749966720532480)), ((nat_lit
  268435456), (nat_lit
  19418370977861251869245697)), ((nat_lit 268435456), (nat_lit 19493928846390932512309248)),
  ((nat_lit 268435456), (nat_lit 1213648186398769570447377)), ((nat_lit 268435456), (nat_lit
  80280230510054719160594)), ((nat_lit 268435456), (nat_lit 155838099039735362224145)), ((nat_lit
  268435456), (nat_lit 1218370557685478800293888)), ((nat_lit 268435456), (nat_lit
  85002601796763949007105)), ((nat_lit 268435456), (nat_lit 19343108262039490669904385)),
  ((nat_lit 268435456), (nat_lit 1209220967819979784323105)), ((nat_lit 268435456), (nat_lit
  75853011931264933036322)), ((nat_lit 268435456), (nat_lit 19418666130569171312967936)),
  ((nat_lit 268435456), (nat_lit 151410880460945576099873)), ((nat_lit 268435456), (nat_lit
  5017514688293519819282)), ((nat_lit 268435456), (nat_lit 1213943339106689014169616)), ((nat_lit
  268435456), (nat_lit 80575383217974162882833)), ((nat_lit 268435456), (nat_lit
  9739885975002749665793)), ((nat_lit 268435456), (nat_lit 19343403414747410113626624)), ((nat_lit
  268435456), (nat_lit 1209516120527899228045344)), ((nat_lit 268435456), (nat_lit
  76148164639184376758561)), ((nat_lit 268435456), (nat_lit 5312667396212963541521)), ((nat_lit
  268435456), (nat_lit 19342831560860792572088834)), ((nat_lit 268435456), (nat_lit
  1208944266641281686507554)), ((nat_lit 268435456), (nat_lit 20551757385279188066439168)),
  ((nat_lit 268435456), (nat_lit 75576310752566835220771)), ((nat_lit 268435456), (nat_lit
  19418389429390473215152385)), ((nat_lit 268435456), (nat_lit 151134179282247478284322)),
  ((nat_lit 268435456), (nat_lit 4740813509595422003731)), ((nat_lit 268435456), (nat_lit
  1213666637927990916354065)), ((nat_lit 268435456), (nat_lit 80298682039276065067282)), ((nat_lit
  268435456), (nat_lit 9463184796304651850242)), ((nat_lit 268435456), (nat_lit
  313594930805635879459)), ((nat_lit 268435456), (nat_lit 19343126713568712015811073)), ((nat_lit
  268435456), (nat_lit 1209239419349201130229793)), ((nat_lit 268435456), (nat_lit
  75871463460486278943010)), ((nat_lit 268435456), (nat_lit 5035966217514865725970)), ((nat_lit
  268435456), (nat_lit 608747638725079601698)), ((nat_lit 268435456), (nat_lit
  19342850012390013917995522)), ((nat_lit 268435456), (nat_lit 1208962718170503032414242)),
  ((nat_lit 268435456), (nat_lit 75594762281788181127459)), ((nat_lit 268435456), (nat_lit
  4759265038816767910419)), ((nat_lit 268435456), (nat_lit 332046460026981786147)), ((nat_lit
  268435456), (nat_lit 19342814266774336651203074)), ((nat_lit 268435456), (nat_lit
  1208926972554825765621794)), ((nat_lit 268435456), (nat_lit 20551740091192732145553408)),
  ((nat_lit 268435456), (nat_lit 75559016666110914335011)), ((nat_lit 268435456), (nat_lit
  19418372135304017294266625)), ((nat_lit 268435456), (nat_lit 151116885195791557398562)),
  ((nat_lit 268435456), (nat_lit 4723519423139501117971)), ((nat_lit 268435456), (nat_lit
  1213649343841534995468305)), ((nat_lit 268435456), (nat_lit 80281387952820144181522)), ((nat_lit
  268435456), (nat_lit 9445890709848730964482)), ((nat_lit 268435456), (nat_lit
  296300844349714993699)), ((nat_lit 268435456), (nat_lit 19343109419482256094925313)), ((nat_lit
  268435456), (nat_lit 1209222125262745209344033)), ((nat_lit 268435456), (nat_lit
  75854169374030358057250)), ((nat_lit 268435456), (nat_lit 5018672131058944840210)), ((nat_lit
  268435456), (nat_lit 591453552269158715938)), ((nat_lit 268435456), (nat_lit
  19599665651617178148)), ((nat_lit 268435456), (nat_lit 19342832718303557997109762)), ((nat_lit
  268435456), (nat_lit 1208945424084047111528482)), ((nat_lit 268435456), (nat_lit
  75577468195332260241699)), ((nat_lit 268435456), (nat_lit 4741970952360847024659)), ((nat_lit
  268435456), (nat_lit 314752373571060900387)), ((nat_lit 268435456), (nat_lit
  38051194872963084836)), ((nat_lit 268435456), (nat_lit 19342815424217102076224002)), ((nat_lit
  268435456), (nat_lit 1208928129997591190642722)), ((nat_lit 268435456), (nat_lit
  75560174108876339355939)), ((nat_lit 268435456), (nat_lit 4724676865904926138899)), ((nat_lit
  268435456), (nat_lit 297458287115140014627)), ((nat_lit 268435456), (nat_lit
  20757108417042199076)), ((nat_lit 536870912), (nat_lit 19342813114135410828710402)), ((nat_lit
  536870912), (nat_lit 1208925819915899943129122)), ((nat_lit 536870912), (nat_lit
  20551738938553806323060736)), ((nat_lit 536870912), (nat_lit 75557864027185091842339)),
  ((nat_lit 536870912), (nat_lit 19418370982665091471773953)), ((nat_lit 536870912), (nat_lit
  151115732556865734905890)), ((nat_lit 536870912), (nat_lit 4722366784213678625299)), ((nat_lit
  536870912), (nat_lit 1213648191202609172975633)), ((nat_lit 536870912), (nat_lit
  80280235313894321688850)), ((nat_lit 536870912), (nat_lit 9444738070922908471810)), ((nat_lit
  536870912), (nat_lit 295148205423892501027)), ((nat_lit 536870912), (nat_lit
  19343108266843330272432641)), ((nat_lit 536870912), (nat_lit 1209220972623819386851361)),
  ((nat_lit 536870912), (nat_lit 75853016735104535564578)), ((nat_lit 536870912), (nat_lit
  5017519492133122347538)), ((nat_lit 536870912), (nat_lit 590300913343336223266)), ((nat_lit
  536870912), (nat_lit 18447026725794685476)), ((nat_lit 536870912), (nat_lit
  19342831565664632174617090)), ((nat_lit 536870912), (nat_lit 1208944271445121289035810)),
  ((nat_lit 536870912), (nat_lit 75576315556406437749027)), ((nat_lit 536870912), (nat_lit
  4740818313435024531987)), ((nat_lit 536870912), (nat_lit 313599734645238407715)), ((nat_lit
  536870912), (nat_lit 36898555947140592164)), ((nat_lit 536870912), (nat_lit
  1152940269873799716)), ((nat_lit 536870912), (nat_lit 1208926977358665368150050)), ((nat_lit
  536870912), (nat_lit 75559021469950516863267)), ((nat_lit 536870912), (nat_lit
  4723524226979103646227)), ((nat_lit 536870912), (nat_lit 296305648189317521955)), ((nat_lit
  536870912), (nat_lit 19604469491219706404)), ((nat_lit 536870912), (nat_lit
  2310383035298820644))]
/-- The rows as pairs of natural numbers. -/
def V67 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 4)], [(nat_lit 2), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C67 : Cols := ⟨[(nat_lit 1645504557321206042153576748442437363679543690476925870378317822),
  (nat_lit
  1606938044258990274149527977428020060179883294561682403098622), (nat_lit
  1569275433846668798524832442659374261705889640005577474047), (nat_lit
  1532495540864496424243433885847117008462085129213311999), (nat_lit
  1496577675234410473326164314909071580120689275830271), (nat_lit
  1461500244896786705720516405426552258230352871424), (nat_lit
  1425855257261817476318368768492940562446417920), (nat_lit
  5571100250176194397032793932626137641388036), (nat_lit
  1362459995022643153808389435034722893824)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  19342813118637906379931614), (nat_lit 1208925824418395494350334), (nat_lit
  75557868529680643063551), (nat_lit 4722371286709229846511), (nat_lit 295152707919443722239),
  (nat_lit 18451529221345906688), (nat_lit 1157442765425020928), (nat_lit 0), (nat_lit
  4803839602528256)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 14110174756277724), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
