/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 68 to 68 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 68: 7 lines -/

/-- The exponents of the class 68. -/
noncomputable def A68 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65808), (nat_lit 66064),
  (nat_lit 69633), (nat_lit 69888), (nat_lit
  70144), (nat_lit 73729), (nat_lit 73984), (nat_lit 131089), (nat_lit 131344), (nat_lit 135169),
  (nat_lit 135424), (nat_lit 1048593), (nat_lit 1048848), (nat_lit 1049104), (nat_lit 1052673),
  (nat_lit 1052928), (nat_lit 1053184), (nat_lit 1056769), (nat_lit 1057024), (nat_lit 1114113),
  (nat_lit 1114129), (nat_lit 1114368), (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118209),
  (nat_lit 1118464), (nat_lit 1179649), (nat_lit 1179904), (nat_lit 2097169), (nat_lit 2097424),
  (nat_lit 2101249), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162944), (nat_lit 16777233),
  (nat_lit 16777488), (nat_lit 16777744), (nat_lit 16781313), (nat_lit 16781568), (nat_lit
  16781824), (nat_lit 16785409), (nat_lit 16785664), (nat_lit 16842768), (nat_lit 16842769),
  (nat_lit 16843024), (nat_lit 16846848), (nat_lit 16846849), (nat_lit 16847104), (nat_lit
  16850944), (nat_lit 16908304), (nat_lit 16912384), (nat_lit 17825793), (nat_lit 17825808),
  (nat_lit 17825809), (nat_lit 17826048), (nat_lit 17826064), (nat_lit 17826304), (nat_lit
  17829888), (nat_lit 17829889), (nat_lit 17830144), (nat_lit 17833984), (nat_lit 17891328),
  (nat_lit 17891329), (nat_lit 17891344), (nat_lit 17891584), (nat_lit 17895424), (nat_lit
  17956864), (nat_lit 18874369), (nat_lit 18874384), (nat_lit 18874624), (nat_lit 18878464),
  (nat_lit 18939904), (nat_lit 33554449), (nat_lit 33554704), (nat_lit 33558529), (nat_lit
  33558784), (nat_lit 33619984), (nat_lit 33624064), (nat_lit 34603009), (nat_lit 34603024),
  (nat_lit 34603264), (nat_lit 34607104), (nat_lit 34668544)].map (digsK 7)
/-- The exponents of the class 68 with the total power of the variables off the face, packed. -/
def tE68 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65553) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf)) (nat_lit 69633)
  (nat_lit 0) (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0)
  .leaf)) (nat_lit 73729) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 73984) (nat_lit 0)
  .leaf) (nat_lit 131089) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node (.node .leaf
  (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) .leaf))) (nat_lit 1048593)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit
  1049104) (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928)
  (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) .leaf)) (nat_lit 1056769) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf)
  (nat_lit 1114129) (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit
  1114384) (nat_lit 0) .leaf)))) (nat_lit 1114624) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit
  1179649) (nat_lit 0) (.node (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 2097169)
  (nat_lit 0) .leaf)) (nat_lit 2097424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101249)
  (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node
  (.node .leaf (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit 16777233) (nat_lit 0) .leaf)))
  (nat_lit 16777488) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16777744) (nat_lit 0)
  .leaf) (nat_lit 16781313) (nat_lit 0) .leaf) (nat_lit 16781568) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16781824) (nat_lit 0) .leaf) (nat_lit 16785409) (nat_lit 0) .leaf)) (nat_lit 16785664)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16842769)
  (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0) (.node (.node .leaf (nat_lit 16846848)
  (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit 0) .leaf))))) (nat_lit 16847104) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit
  16908304) (nat_lit 0) (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf)) (nat_lit 17825793)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809)
  (nat_lit 0) .leaf)) (nat_lit 17826048) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826064)
  (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) .leaf) (nat_lit 17829888) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) .leaf)))
  (nat_lit 17833984) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17891328) (nat_lit 0)
  .leaf) (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) .leaf)) (nat_lit 17956864)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384)
  (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) (.node (.node .leaf (nat_lit 18878464)
  (nat_lit 0) .leaf) (nat_lit 18939904) (nat_lit 0) .leaf)))) (nat_lit 33554449) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 33554704) (nat_lit 0) .leaf) (nat_lit
  33558529) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0) (.node (.node .leaf (nat_lit
  33619984) (nat_lit 0) .leaf) (nat_lit 33624064) (nat_lit 0) .leaf)) (nat_lit 34603009) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit
  0) .leaf) (nat_lit 34607104) (nat_lit 0) (.node (.node .leaf (nat_lit 34668544) (nat_lit 0)
  .leaf) (nat_lit 268435473) (nat_lit 0) .leaf))) (nat_lit 268435728) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 268435984) (nat_lit 0) .leaf) (nat_lit 268439553) (nat_lit 0)
  .leaf) (nat_lit 268439808) (nat_lit 0) (.node (.node .leaf (nat_lit 268440064) (nat_lit 0)
  .leaf) (nat_lit 268443649) (nat_lit 0) .leaf)) (nat_lit 268443904) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 268500993) (nat_lit 0) .leaf) (nat_lit 268501008) (nat_lit 0) .leaf)
  (nat_lit 268501009) (nat_lit 0) (.node (.node .leaf (nat_lit 268501248) (nat_lit 0) .leaf)
  (nat_lit 268501264) (nat_lit 0) .leaf)))))) (nat_lit 268501504) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 268505088) (nat_lit 0) .leaf) (nat_lit 268505089)
  (nat_lit 0) (.node .leaf (nat_lit 268505344) (nat_lit 0) .leaf)) (nat_lit 268509184) (nat_lit 0)
  (.node (.node .leaf (nat_lit 268566529) (nat_lit 0) .leaf) (nat_lit 268566544) (nat_lit 0)
  .leaf)) (nat_lit 268566784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268570624) (nat_lit
  0) .leaf) (nat_lit 269484033) (nat_lit 0) .leaf) (nat_lit 269484048) (nat_lit 0) (.node (.node
  .leaf (nat_lit 269484049) (nat_lit 0) .leaf) (nat_lit 269484288) (nat_lit 0) .leaf))) (nat_lit
  269484304) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 269484544) (nat_lit 0) .leaf)
  (nat_lit 269488128) (nat_lit 0) .leaf) (nat_lit 269488129) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269488384) (nat_lit 0) .leaf) (nat_lit 269492224) (nat_lit 0) .leaf)) (nat_lit
  269549568) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269549569) (nat_lit 0) .leaf)
  (nat_lit 269549584) (nat_lit 0) .leaf) (nat_lit 269549824) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit 269615104) (nat_lit 0) .leaf)))) (nat_lit
  270532609) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 270532624) (nat_lit 0)
  .leaf) (nat_lit 270532864) (nat_lit 0) .leaf) (nat_lit 270536704) (nat_lit 0) (.node (.node
  .leaf (nat_lit 270598144) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) .leaf)) (nat_lit
  285212688) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285212689) (nat_lit 0) .leaf)
  (nat_lit 285212928) (nat_lit 0) .leaf) (nat_lit 285212944) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285213184) (nat_lit 0) .leaf) (nat_lit 285216768) (nat_lit 0) .leaf))) (nat_lit
  285216769) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 285217024) (nat_lit 0) .leaf)
  (nat_lit 285220864) (nat_lit 0) .leaf) (nat_lit 285278208) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285278209) (nat_lit 0) .leaf) (nat_lit 285278224) (nat_lit 0) .leaf)) (nat_lit
  285278464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285282304) (nat_lit 0) .leaf)
  (nat_lit 285343744) (nat_lit 0) .leaf) (nat_lit 286261248) (nat_lit 0) (.node (.node .leaf
  (nat_lit 286261249) (nat_lit 0) .leaf) (nat_lit 286261264) (nat_lit 0) .leaf))))) (nat_lit
  286261504) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 286265344)
  (nat_lit 0) .leaf) (nat_lit 286326784) (nat_lit 0) .leaf) (nat_lit 287309824) (nat_lit 0) (.node
  (.node .leaf (nat_lit 301989889) (nat_lit 0) .leaf) (nat_lit 301989904) (nat_lit 0) .leaf))
  (nat_lit 301990144) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 301993984) (nat_lit 0)
  .leaf) (nat_lit 302055424) (nat_lit 0) .leaf) (nat_lit 303038464) (nat_lit 0) (.node (.node
  .leaf (nat_lit 536870913) (nat_lit 0) .leaf) (nat_lit 536870928) (nat_lit 0) .leaf))) (nat_lit
  536870929) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 536871168) (nat_lit 0) .leaf)
  (nat_lit 536871184) (nat_lit 0) .leaf) (nat_lit 536871424) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536875008) (nat_lit 0) .leaf) (nat_lit 536875009) (nat_lit 0) .leaf)) (nat_lit
  536875264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 536879104) (nat_lit 0) .leaf)
  (nat_lit 536936448) (nat_lit 0) .leaf) (nat_lit 536936449) (nat_lit 0) (.node (.node .leaf
  (nat_lit 536936464) (nat_lit 0) .leaf) (nat_lit 536936704) (nat_lit 0) .leaf)))) (nat_lit
  536940544) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 537001984) (nat_lit 0)
  .leaf) (nat_lit 537919488) (nat_lit 0) .leaf) (nat_lit 537919489) (nat_lit 0) (.node (.node
  .leaf (nat_lit 537919504) (nat_lit 0) .leaf) (nat_lit 537919744) (nat_lit 0) .leaf)) (nat_lit
  537923584) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 537985024) (nat_lit 0) .leaf)
  (nat_lit 538968064) (nat_lit 0) .leaf) (nat_lit 553648128) (nat_lit 0) (.node (.node .leaf
  (nat_lit 553648129) (nat_lit 0) .leaf) (nat_lit 553648144) (nat_lit 0) .leaf))) (nat_lit
  553648384) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 553652224) (nat_lit 0) .leaf)
  (nat_lit 553713664) (nat_lit 0) .leaf) (nat_lit 554696704) (nat_lit 0) (.node (.node .leaf
  (nat_lit 570425344) (nat_lit 0) .leaf) (nat_lit 805306369) (nat_lit 0) .leaf)) (nat_lit
  805306384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 805306624) (nat_lit 0) .leaf)
  (nat_lit 805310464) (nat_lit 0) .leaf) (nat_lit 805371904) (nat_lit 0) (.node (.node .leaf
  (nat_lit 806354944) (nat_lit 0) .leaf) (nat_lit 822083584) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E68 : List (List ℕ) := (keysK tE68).map (digsK 8)
/-- The rows of the class 68, with the losses. -/
def U68 : List (List ℤ) := [[-2, 0, -1, 0, 0, 0, 0, 2], [0, -2, 0, -1, 0, 0, 0, 2], [0, 0, 0, 0,
  1, 1, 1, -1, 1], [0, 1, 0,
  1, 0, 1, 0, -1, 1], [0, 1, 0, 1, 1, 0, 1, -1, 1], [0, 1, 0, 1, 1, 1, 1, -2, 1], [1, 0, 1, 0, 0,
  0, 1, -1, 1], [1, 0, 1, 0, 1, 1, 0, -1, 1], [1, 0, 1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, 0,
  -1, 1], [1, 1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0,
  0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 68. -/
def S68 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 0, 3,
  1], [0, 0, 0, 0, 0, 3, 0, 1], [0, 0, 0,
  0, 3, 0, 0, 1], [0, 0, 0, 3, 0, 0, 0, 1], [0, 0, 3, 0, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 0, 1],
  [3, 0, 0, 0, 0, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 0, 1, 2, 1], [0, 0, 0,
  0, 0, 2, 2, 1], [0, 0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 0, 2, 2, 0, 1], [0, 0, 0, 2, 0, 1, 0, 1],
  [0, 0, 0, 2, 0, 2, 0, 1], [0, 0, 2, 0, 0, 1, 0, 1], [0, 0, 2, 0, 0, 2, 0, 1], [0, 2, 0, 0, 0, 1,
  0, 1], [0, 2, 0, 0, 0, 2, 0, 1], [2, 0, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 0, 2, 0, 1]]), ([1, 1,
  1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 0, 2, 0,
  2, 1], [0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 2, 0, 0, 1, 1], [0, 0, 0, 2, 0, 0, 2, 1], [0, 0, 1,
  0, 0, 1, 1, 1], [0, 0, 2, 0, 0, 0, 1, 1], [0, 0, 2, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 1, 1, 1],
  [0, 2, 0, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 0, 0,
  1, 1], [2, 0, 0, 0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 0, 1, 1, 2, 1], [0,
  0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 0, 1, 2,
  1], [0, 0, 1, 0, 0, 2, 1, 1], [0, 1, 0, 0, 0, 1, 2, 1], [0, 1, 0, 0, 0, 2, 1, 1], [1, 0, 0, 0,
  0, 1, 2, 1], [1, 0, 0, 0, 0, 2, 1, 1]]), ([0, 0, 0, 0, 1, 1, 1, -1, 1], [[0, 0, 0, 2, 1, 0, 0,
  1], [0, 0, 0, 3, 0, 0, 1, 1], [0, 0, 0, 3, 0, 1, 0, 1], [0, 0, 0, 3, 1, 0, 0, 1], [0, 0, 2, 0,
  1, 0, 0, 1], [0, 0, 3, 0, 0, 0, 1, 1], [0, 0, 3, 0, 0, 1, 0, 1], [0, 0, 3, 0, 1, 0, 0, 1], [0,
  2, 0, 0, 1, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 0,
  1], [2, 0, 0, 0, 1, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1, 1], [3, 0, 0, 0, 0, 1, 0, 1], [3, 0, 0, 0,
  1, 0, 0, 1]]), ([0, 1, 0, 1, 1, 0, 1, -1, 1], [[0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 1, 0, 1, 2, 0,
  1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1, 0, 2, 0, 1], [0, 0, 2, 1, 0, 1, 0, 1], [0, 1, 1, 0,
  0, 1, 0, 1], [0, 1, 1, 0, 0, 2, 0, 1], [0, 1, 2, 0, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1,
  0, 0, 0, 1, 2, 0, 1], [1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 0, 1, 0, 2, 0, 1], [1, 1, 0, 0, 0, 1, 0,
  1], [1, 1, 0, 0, 0, 2, 0, 1], [2, 0, 0, 1, 0, 1, 0, 1], [2, 1, 0, 0, 0, 1, 0, 1]]), ([1, 0, 1,
  0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0, 0, 1, 1, 0, 0, 1,
  1], [0, 0, 1, 1, 0, 0, 2, 1], [0, 0, 1, 2, 0, 0, 1, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0,
  1, 0, 2, 1], [0, 1, 1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 2, 1], [0, 2, 1, 0, 0, 0, 1, 1], [1,
  0, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 2, 1], [1, 0, 0, 2, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1,
  1], [1, 1, 0, 0, 0, 0, 2, 1], [1, 2, 0, 0, 0, 0, 1, 1]]), ([0, 1, 0, 1, 1, 1, 1, -2, 1], [[0, 0,
  1, 0, 1, 0, 1, 1], [0, 0, 1, 0, 2, 0, 0, 1], [0, 0, 1, 1, 1, 0, 0, 1], [0, 0, 2, 0, 0, 1, 1, 1],
  [0, 0, 2, 0, 1, 1, 0, 1], [0, 0, 2, 0, 2, 0, 0, 1], [0, 0, 2, 1, 0, 0, 1, 1], [0, 0, 2, 1, 1, 0,
  0, 1], [0, 1, 1, 0, 1, 0, 0, 1], [0, 1, 2, 0, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 0, 1], [1, 0, 0,
  0, 1, 0, 1, 1], [1, 0, 0, 0, 2, 0, 0, 1], [1, 0, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 0, 1],
  [2, 0, 0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 1, 1, 0, 1], [2, 0, 0, 0, 2, 0, 0, 1], [2, 0, 0, 1, 0, 0,
  1, 1], [2, 0, 0, 1, 1, 0, 0, 1], [2, 1, 0, 0, 0, 0, 1, 1], [2, 1, 0, 0, 1, 0, 0, 1]]), ([0, 1,
  0, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 0, 3, 1, 0, 1], [0, 0, 0, 1, 2, 0, 0, 1], [0, 0, 0, 1, 3, 0,
  0, 1], [0, 1, 0, 0, 2, 0, 0, 1], [0, 1, 0, 0, 3, 0, 0, 1]]), ([-2, 0, -1, 0, 0, 0, 0, 2], [[1,
  0, 0, 0, 2, 1, 0, 1], [1, 0, 0, 1, 2, 0, 0, 1], [1, 0, 0, 2, 0, 1, 0, 1], [1, 0, 0, 2, 1, 0, 0,
  1], [1, 1, 0, 0, 2, 0, 0, 1], [1, 2, 0, 0, 0, 1, 0, 1], [1, 2, 0, 0, 1, 0, 0, 1]]), ([1, 0, 1,
  0, 1, 1, 1, -2, 1], [[0, 0, 0, 1, 1, 1, 0, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 0, 2, 1, 0, 1,
  1], [0, 0, 0, 2, 2, 0, 0, 1], [0, 0, 1, 2, 0, 1, 0, 1], [0, 0, 1, 2, 1, 0, 0, 1], [0, 1, 0, 0,
  1, 1, 0, 1], [0, 2, 0, 0, 0, 1, 1, 1], [0, 2, 0, 0, 1, 0, 1, 1], [0, 2, 0, 0, 2, 0, 0, 1], [0,
  2, 1, 0, 0, 1, 0, 1], [0, 2, 1, 0, 1, 0, 0, 1]]), ([1, 0, 1, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 0,
  2, 1, 1, 1], [0, 0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 0, 2, 1, 0, 1], [0, 0, 1, 1, 2, 0, 0, 1], [0,
  1, 0, 0, 2, 0, 1, 1], [0, 1, 1, 0, 2, 0, 0, 1]]), ([0, -2, 0, -1, 0, 0, 0, 2], [])]
theorem ok68 : FacetFamily.Ok 7 (A68.map fun a => (a, 1)) U68 ![28, 28, 44, 44, 51, 60, 60] 84 4
  S68 :=
  by decide +kernel
/-- The facet family of the class 68. -/
noncomputable def F68 : FacetFamily 7 := FacetFamily.ofCheck (A68.map fun a => (a, 1)) U68 _ _ 4
  S68 ok68
/-- The packed raises of the exponents. -/
def As68 : List ℕ := [(nat_lit 1284502130103446612803584), (nat_lit 80298676971687083311105),
  (nat_lit
  85021043754796702564352), (nat_lit 1209239414282711642210320), (nat_lit 5035961150952112717841),
  (nat_lit 9758327934061731971088), (nat_lit 1209534562488126390013952), (nat_lit
  5331109356366860521473), (nat_lit 1284520577147760280731904), (nat_lit 80317124016000751239425),
  (nat_lit 1209257861327025310138640), (nat_lit 5054408195265780646161), (nat_lit
  1284484836279709278932992), (nat_lit 80281383147949749440513), (nat_lit
  85003749931059368693760), (nat_lit 1209222120458974308339728), (nat_lit 5018667327214778847249),
  (nat_lit 9741034110324398100496), (nat_lit 1209517268664389056143360), (nat_lit
  5313815532629526650881), (nat_lit 1208945419297873228464416), (nat_lit
  1284503283324022946861312), (nat_lit 4741966166113698971937), (nat_lit 80299830192263417368833),
  (nat_lit 9464332949223318225184), (nat_lit 1209240567503287976268048), (nat_lit
  5037114371528446775569), (nat_lit 1208963866342186896392736), (nat_lit 4760413210427366900257),
  (nat_lit 1284485989500285612990720), (nat_lit 80282536368526083498241), (nat_lit
  1209223273679550642397456), (nat_lit 5019820547791112904977), (nat_lit
  1208946572518449562522144), (nat_lit 4743119386690033029665), (nat_lit
  1284483755399305784000512), (nat_lit 80280302267546254508033), (nat_lit
  85002669050655873761280), (nat_lit 1209221039578570813407248), (nat_lit 5017586446811283914769),
  (nat_lit 9739953229920903168016), (nat_lit 1209516187783985561210880), (nat_lit
  5312734652226031718401), (nat_lit 75576382528750303183106), (nat_lit 1284502202443619451928832),
  (nat_lit 80298749311859922436353), (nat_lit 313666708015332589842), (nat_lit
  1209239486622884481335568), (nat_lit 5036033491124951843089), (nat_lit 608814913430080393474),
  (nat_lit 75594829573063971111426), (nat_lit 332113752329000518162), (nat_lit
  1208927044593732399661344), (nat_lit 75559088705012969312514), (nat_lit
  1284484908619882118058240), (nat_lit 4723591461972870168865), (nat_lit 80281455488122588565761),
  (nat_lit 9445958245082489422112), (nat_lit 296372884277998719250), (nat_lit
  1209222192799147147464976), (nat_lit 5018739667387617972497), (nat_lit 591521089692746522882),
  (nat_lit 19671723176918843938), (nat_lit 1208945491638046067589664), (nat_lit
  75577535749326637240834), (nat_lit 4742038506286538097185), (nat_lit 314819928591666647570),
  (nat_lit 38118767490586772258), (nat_lit 1208928197814308733719072), (nat_lit
  75560241925589303370242), (nat_lit 4724744682549204226593), (nat_lit 297526104854332776978),
  (nat_lit 20824943753252901666), (nat_lit 1284483827739478623125760), (nat_lit
  80280374607719093633281), (nat_lit 1209221111918743652532496), (nat_lit 5017658786984123040017),
  (nat_lit 75576454868923142308354), (nat_lit 313739048188171715090), (nat_lit
  1208927116933905238786592), (nat_lit 75559161045185808437762), (nat_lit 4723663802145709294113),
  (nat_lit 296445224450837844498), (nat_lit 19744063349757969186)]
/-- The packed raises of all exponents. -/
def Es68 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1284502130103446612803584)), ((nat_lit 0),
  (nat_lit
  80298676971687083311105)), ((nat_lit 0), (nat_lit 85021043754796702564352)), ((nat_lit 0),
  (nat_lit 1209239414282711642210320)), ((nat_lit 0), (nat_lit 5035961150952112717841)), ((nat_lit
  0), (nat_lit 9758327934061731971088)), ((nat_lit 0), (nat_lit 1209534562488126390013952)),
  ((nat_lit 0), (nat_lit 5331109356366860521473)), ((nat_lit 0), (nat_lit
  1284520577147760280731904)), ((nat_lit 0), (nat_lit 80317124016000751239425)), ((nat_lit 0),
  (nat_lit 1209257861327025310138640)), ((nat_lit 0), (nat_lit 5054408195265780646161)), ((nat_lit
  0), (nat_lit 1284484836279709278932992)), ((nat_lit 0), (nat_lit 80281383147949749440513)),
  ((nat_lit 0), (nat_lit 85003749931059368693760)), ((nat_lit 0), (nat_lit
  1209222120458974308339728)), ((nat_lit 0), (nat_lit 5018667327214778847249)), ((nat_lit 0),
  (nat_lit 9741034110324398100496)), ((nat_lit 0), (nat_lit 1209517268664389056143360)), ((nat_lit
  0), (nat_lit 5313815532629526650881)), ((nat_lit 0), (nat_lit 1208945419297873228464416)),
  ((nat_lit 0), (nat_lit 1284503283324022946861312)), ((nat_lit 0), (nat_lit
  4741966166113698971937)), ((nat_lit 0), (nat_lit 80299830192263417368833)), ((nat_lit 0),
  (nat_lit 9464332949223318225184)), ((nat_lit 0), (nat_lit 1209240567503287976268048)), ((nat_lit
  0), (nat_lit 5037114371528446775569)), ((nat_lit 0), (nat_lit 1208963866342186896392736)),
  ((nat_lit 0), (nat_lit 4760413210427366900257)), ((nat_lit 0), (nat_lit
  1284485989500285612990720)), ((nat_lit 0), (nat_lit 80282536368526083498241)), ((nat_lit 0),
  (nat_lit 1209223273679550642397456)), ((nat_lit 0), (nat_lit 5019820547791112904977)), ((nat_lit
  0), (nat_lit 1208946572518449562522144)), ((nat_lit 0), (nat_lit 4743119386690033029665)),
  ((nat_lit 0), (nat_lit 1284483755399305784000512)), ((nat_lit 0), (nat_lit
  80280302267546254508033)), ((nat_lit 0), (nat_lit 85002669050655873761280)), ((nat_lit 0),
  (nat_lit 1209221039578570813407248)), ((nat_lit 0), (nat_lit 5017586446811283914769)), ((nat_lit
  0), (nat_lit 9739953229920903168016)), ((nat_lit 0), (nat_lit 1209516187783985561210880)),
  ((nat_lit 0), (nat_lit 5312734652226031718401)), ((nat_lit 0), (nat_lit
  75576382528750303183106)), ((nat_lit 0), (nat_lit 1284502202443619451928832)), ((nat_lit 0),
  (nat_lit 80298749311859922436353)), ((nat_lit 0), (nat_lit 313666708015332589842)), ((nat_lit
  0), (nat_lit 1209239486622884481335568)), ((nat_lit 0), (nat_lit 5036033491124951843089)),
  ((nat_lit 0), (nat_lit 608814913430080393474)), ((nat_lit 0), (nat_lit
  75594829573063971111426)), ((nat_lit 0), (nat_lit 332113752329000518162)), ((nat_lit 0),
  (nat_lit 1208927044593732399661344)), ((nat_lit 0), (nat_lit 75559088705012969312514)),
  ((nat_lit 0), (nat_lit 1284484908619882118058240)), ((nat_lit 0), (nat_lit
  4723591461972870168865)), ((nat_lit 0), (nat_lit 80281455488122588565761)), ((nat_lit 0),
  (nat_lit 9445958245082489422112)), ((nat_lit 0), (nat_lit 296372884277998719250)), ((nat_lit 0),
  (nat_lit 1209222192799147147464976)), ((nat_lit 0), (nat_lit 5018739667387617972497)), ((nat_lit
  0), (nat_lit 591521089692746522882)), ((nat_lit 0), (nat_lit 19671723176918843938)), ((nat_lit
  0), (nat_lit 1208945491638046067589664)), ((nat_lit 0), (nat_lit 75577535749326637240834)),
  ((nat_lit 0), (nat_lit 4742038506286538097185)), ((nat_lit 0), (nat_lit 314819928591666647570)),
  ((nat_lit 0), (nat_lit 38118767490586772258)), ((nat_lit 0), (nat_lit
  1208928197814308733719072)), ((nat_lit 0), (nat_lit 75560241925589303370242)), ((nat_lit 0),
  (nat_lit 4724744682549204226593)), ((nat_lit 0), (nat_lit 297526104854332776978)), ((nat_lit 0),
  (nat_lit 20824943753252901666)), ((nat_lit 0), (nat_lit 1284483827739478623125760)), ((nat_lit
  0), (nat_lit 80280374607719093633281)), ((nat_lit 0), (nat_lit 1209221111918743652532496)),
  ((nat_lit 0), (nat_lit 5017658786984123040017)), ((nat_lit 0), (nat_lit
  75576454868923142308354)), ((nat_lit 0), (nat_lit 313739048188171715090)), ((nat_lit 0),
  (nat_lit 1208927116933905238786592)), ((nat_lit 0), (nat_lit 75559161045185808437762)),
  ((nat_lit 0), (nat_lit 4723663802145709294113)), ((nat_lit 0), (nat_lit 296445224450837844498)),
  ((nat_lit 0), (nat_lit 19744063349757969186)), ((nat_lit 268435456), (nat_lit
  1284483683359372920033280)), ((nat_lit 268435456), (nat_lit 80280230227613390540801)), ((nat_lit
  268435456), (nat_lit 85002597010723009794048)), ((nat_lit 268435456), (nat_lit
  1209220967538637949440016)), ((nat_lit 268435456), (nat_lit 5017514406878419947537)), ((nat_lit
  268435456), (nat_lit 9739881189988039200784)), ((nat_lit 268435456), (nat_lit
  1209516115744052697243648)), ((nat_lit 268435456), (nat_lit 5312662612293167751169)), ((nat_lit
  268435456), (nat_lit 1208944266377536869564704)), ((nat_lit 268435456), (nat_lit
  75576310488817439215874)), ((nat_lit 268435456), (nat_lit 1284502130403686587961600)), ((nat_lit
  268435456), (nat_lit 4740813245777340072225)), ((nat_lit 268435456), (nat_lit
  80298677271927058469121)), ((nat_lit 268435456), (nat_lit 9463180028886959325472)), ((nat_lit
  268435456), (nat_lit 313594668082468622610)), ((nat_lit 268435456), (nat_lit
  1209239414582951617368336)), ((nat_lit 268435456), (nat_lit 5035961451192087875857)), ((nat_lit
  268435456), (nat_lit 608742873497216426242)), ((nat_lit 268435456), (nat_lit
  1208962713421850537493024)), ((nat_lit 268435456), (nat_lit 75594757533131107144194)), ((nat_lit
  268435456), (nat_lit 4759260290091008000545)), ((nat_lit 268435456), (nat_lit
  332041712396136550930)), ((nat_lit 268435456), (nat_lit 1208926972553799535694112)), ((nat_lit
  268435456), (nat_lit 75559016665080105345282)), ((nat_lit 268435456), (nat_lit
  1284484836579949254091008)), ((nat_lit 268435456), (nat_lit 4723519422040006201633)), ((nat_lit
  268435456), (nat_lit 80281383448189724598529)), ((nat_lit 268435456), (nat_lit
  9445886205149625454880)), ((nat_lit 268435456), (nat_lit 296300844345134752018)), ((nat_lit
  268435456), (nat_lit 1209222120759214283497744)), ((nat_lit 268435456), (nat_lit
  5018667627454754005265)), ((nat_lit 268435456), (nat_lit 591449049759882555650)), ((nat_lit
  268435456), (nat_lit 19599683244054876706)), ((nat_lit 268435456), (nat_lit
  1208945419598113203622432)), ((nat_lit 268435456), (nat_lit 75577463709393773273602)), ((nat_lit
  268435456), (nat_lit 4741966466353674129953)), ((nat_lit 268435456), (nat_lit
  314747888658802680338)), ((nat_lit 268435456), (nat_lit 38046727557722805026)), ((nat_lit
  268435456), (nat_lit 1208928125774375869751840)), ((nat_lit 268435456), (nat_lit
  75560169885656439403010)), ((nat_lit 268435456), (nat_lit 4724672642616340259361)), ((nat_lit
  268435456), (nat_lit 297454064921468809746)), ((nat_lit 268435456), (nat_lit
  20752903820388934434)), ((nat_lit 268435456), (nat_lit 1208925891673396040761632)), ((nat_lit
  268435456), (nat_lit 75557935784676610412802)), ((nat_lit 268435456), (nat_lit
  1284483755699545759158528)), ((nat_lit 268435456), (nat_lit 4722438541636511269153)), ((nat_lit
  268435456), (nat_lit 80280302567786229666049)), ((nat_lit 268435456), (nat_lit
  9444805324746130522400)), ((nat_lit 268435456), (nat_lit 295219963941639819538)), ((nat_lit
  268435456), (nat_lit 1209221039878810788565264)), ((nat_lit 268435456), (nat_lit
  5017586747051259072785)), ((nat_lit 268435456), (nat_lit 590368169356387623170)), ((nat_lit
  268435456), (nat_lit 18518802840559944226)), ((nat_lit 268435456), (nat_lit
  1208944338717709708689952)), ((nat_lit 268435456), (nat_lit 75576382828990278341122)), ((nat_lit
  268435456), (nat_lit 4740885585950179197473)), ((nat_lit 268435456), (nat_lit
  313667008255307747858)), ((nat_lit 268435456), (nat_lit 36965847154227872546)), ((nat_lit
  268435456), (nat_lit 1224979103226073634)), ((nat_lit 268435456), (nat_lit
  1208927044893972374819360)), ((nat_lit 268435456), (nat_lit 75559089005252944470530)), ((nat_lit
  268435456), (nat_lit 4723591762212845326881)), ((nat_lit 268435456), (nat_lit
  296373184517973877266)), ((nat_lit 268435456), (nat_lit 19672023416894001954)), ((nat_lit
  268435456), (nat_lit 2378199679560131362)), ((nat_lit 268435456), (nat_lit
  1208925964013568879886880)), ((nat_lit 268435456), (nat_lit 75558008124849449538050)), ((nat_lit
  268435456), (nat_lit 4722510881809350394401)), ((nat_lit 268435456), (nat_lit
  295292304114478944786)), ((nat_lit 268435456), (nat_lit 18591143013399069474)), ((nat_lit
  268435456), (nat_lit 1297319276065198882)), ((nat_lit 536870912), (nat_lit
  1208925819633463176794400)), ((nat_lit 536870912), (nat_lit 75557863744743746445570)), ((nat_lit
  536870912), (nat_lit 1284483683659612895191296)), ((nat_lit 536870912), (nat_lit
  4722366501703647301921)), ((nat_lit 536870912), (nat_lit 80280230527853365698817)), ((nat_lit
  536870912), (nat_lit 9444733284813266555168)), ((nat_lit 536870912), (nat_lit
  295147924008775852306)), ((nat_lit 536870912), (nat_lit 1209220967838877924598032)), ((nat_lit
  536870912), (nat_lit 5017514707118395105553)), ((nat_lit 536870912), (nat_lit
  590296129423523655938)), ((nat_lit 536870912), (nat_lit 18446762907695976994)), ((nat_lit
  536870912), (nat_lit 1208944266677776844722720)), ((nat_lit 536870912), (nat_lit
  75576310789057414373890)), ((nat_lit 536870912), (nat_lit 4740813546017315230241)), ((nat_lit
  536870912), (nat_lit 313594968322443780626)), ((nat_lit 536870912), (nat_lit
  36893807221363905314)), ((nat_lit 536870912), (nat_lit 1152939170362106402)), ((nat_lit
  536870912), (nat_lit 1208926972854039510852128)), ((nat_lit 536870912), (nat_lit
  75559016965320080503298)), ((nat_lit 536870912), (nat_lit 4723519722279981359649)), ((nat_lit
  536870912), (nat_lit 296301144585109910034)), ((nat_lit 536870912), (nat_lit
  19599983484030034722)), ((nat_lit 536870912), (nat_lit 2306159746696164130)), ((nat_lit
  536870912), (nat_lit 72058766867173922)), ((nat_lit 536870912), (nat_lit
  1208925891973636015919648)), ((nat_lit 536870912), (nat_lit 75557936084916585570818)), ((nat_lit
  536870912), (nat_lit 4722438841876486427169)), ((nat_lit 536870912), (nat_lit
  295220264181614977554)), ((nat_lit 536870912), (nat_lit 18519103080535102242)), ((nat_lit
  536870912), (nat_lit 1225279343201231650)), ((nat_lit 536870912), (nat_lit 144398939706299170)),
  ((nat_lit 805306368), (nat_lit 1208925819933703151952416)), ((nat_lit 805306368), (nat_lit
  75557864044983721603586)), ((nat_lit 805306368), (nat_lit 4722366801943622459937)), ((nat_lit
  805306368), (nat_lit 295148224248751010322)), ((nat_lit 805306368), (nat_lit
  18447063147671135010)), ((nat_lit 805306368), (nat_lit 1153239410337264418)), ((nat_lit
  805306368), (nat_lit 72359006842331938))]
/-- The packed raises of the exponents of numerators. -/
def Et68 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 1284483683359372920033280)), ((nat_lit
  268435456), (nat_lit
  80280230227613390540801)), ((nat_lit 268435456), (nat_lit 85002597010723009794048)), ((nat_lit
  268435456), (nat_lit 1209220967538637949440016)), ((nat_lit 268435456), (nat_lit
  5017514406878419947537)), ((nat_lit 268435456), (nat_lit 9739881189988039200784)), ((nat_lit
  268435456), (nat_lit 1209516115744052697243648)), ((nat_lit 268435456), (nat_lit
  5312662612293167751169)), ((nat_lit 268435456), (nat_lit 1208944266377536869564704)), ((nat_lit
  268435456), (nat_lit 75576310488817439215874)), ((nat_lit 268435456), (nat_lit
  1284502130403686587961600)), ((nat_lit 268435456), (nat_lit 4740813245777340072225)), ((nat_lit
  268435456), (nat_lit 80298677271927058469121)), ((nat_lit 268435456), (nat_lit
  9463180028886959325472)), ((nat_lit 268435456), (nat_lit 313594668082468622610)), ((nat_lit
  268435456), (nat_lit 1209239414582951617368336)), ((nat_lit 268435456), (nat_lit
  5035961451192087875857)), ((nat_lit 268435456), (nat_lit 608742873497216426242)), ((nat_lit
  268435456), (nat_lit 1208962713421850537493024)), ((nat_lit 268435456), (nat_lit
  75594757533131107144194)), ((nat_lit 268435456), (nat_lit 4759260290091008000545)), ((nat_lit
  268435456), (nat_lit 332041712396136550930)), ((nat_lit 268435456), (nat_lit
  1208926972553799535694112)), ((nat_lit 268435456), (nat_lit 75559016665080105345282)), ((nat_lit
  268435456), (nat_lit 1284484836579949254091008)), ((nat_lit 268435456), (nat_lit
  4723519422040006201633)), ((nat_lit 268435456), (nat_lit 80281383448189724598529)), ((nat_lit
  268435456), (nat_lit 9445886205149625454880)), ((nat_lit 268435456), (nat_lit
  296300844345134752018)), ((nat_lit 268435456), (nat_lit 1209222120759214283497744)), ((nat_lit
  268435456), (nat_lit 5018667627454754005265)), ((nat_lit 268435456), (nat_lit
  591449049759882555650)), ((nat_lit 268435456), (nat_lit 19599683244054876706)), ((nat_lit
  268435456), (nat_lit 1208945419598113203622432)), ((nat_lit 268435456), (nat_lit
  75577463709393773273602)), ((nat_lit 268435456), (nat_lit 4741966466353674129953)), ((nat_lit
  268435456), (nat_lit 314747888658802680338)), ((nat_lit 268435456), (nat_lit
  38046727557722805026)), ((nat_lit 268435456), (nat_lit 1208928125774375869751840)), ((nat_lit
  268435456), (nat_lit 75560169885656439403010)), ((nat_lit 268435456), (nat_lit
  4724672642616340259361)), ((nat_lit 268435456), (nat_lit 297454064921468809746)), ((nat_lit
  268435456), (nat_lit 20752903820388934434)), ((nat_lit 268435456), (nat_lit
  1208925891673396040761632)), ((nat_lit 268435456), (nat_lit 75557935784676610412802)), ((nat_lit
  268435456), (nat_lit 1284483755699545759158528)), ((nat_lit 268435456), (nat_lit
  4722438541636511269153)), ((nat_lit 268435456), (nat_lit 80280302567786229666049)), ((nat_lit
  268435456), (nat_lit 9444805324746130522400)), ((nat_lit 268435456), (nat_lit
  295219963941639819538)), ((nat_lit 268435456), (nat_lit 1209221039878810788565264)), ((nat_lit
  268435456), (nat_lit 5017586747051259072785)), ((nat_lit 268435456), (nat_lit
  590368169356387623170)), ((nat_lit 268435456), (nat_lit 18518802840559944226)), ((nat_lit
  268435456), (nat_lit 1208944338717709708689952)), ((nat_lit 268435456), (nat_lit
  75576382828990278341122)), ((nat_lit 268435456), (nat_lit 4740885585950179197473)), ((nat_lit
  268435456), (nat_lit 313667008255307747858)), ((nat_lit 268435456), (nat_lit
  36965847154227872546)), ((nat_lit 268435456), (nat_lit 1224979103226073634)), ((nat_lit
  268435456), (nat_lit 1208927044893972374819360)), ((nat_lit 268435456), (nat_lit
  75559089005252944470530)), ((nat_lit 268435456), (nat_lit 4723591762212845326881)), ((nat_lit
  268435456), (nat_lit 296373184517973877266)), ((nat_lit 268435456), (nat_lit
  19672023416894001954)), ((nat_lit 268435456), (nat_lit 2378199679560131362)), ((nat_lit
  268435456), (nat_lit 1208925964013568879886880)), ((nat_lit 268435456), (nat_lit
  75558008124849449538050)), ((nat_lit 268435456), (nat_lit 4722510881809350394401)), ((nat_lit
  268435456), (nat_lit 295292304114478944786)), ((nat_lit 268435456), (nat_lit
  18591143013399069474)), ((nat_lit 268435456), (nat_lit 1297319276065198882)), ((nat_lit
  536870912), (nat_lit 1208925819633463176794400)), ((nat_lit 536870912), (nat_lit
  75557863744743746445570)), ((nat_lit 536870912), (nat_lit 1284483683659612895191296)), ((nat_lit
  536870912), (nat_lit 4722366501703647301921)), ((nat_lit 536870912), (nat_lit
  80280230527853365698817)), ((nat_lit 536870912), (nat_lit 9444733284813266555168)), ((nat_lit
  536870912), (nat_lit 295147924008775852306)), ((nat_lit 536870912), (nat_lit
  1209220967838877924598032)), ((nat_lit 536870912), (nat_lit 5017514707118395105553)), ((nat_lit
  536870912), (nat_lit 590296129423523655938)), ((nat_lit 536870912), (nat_lit
  18446762907695976994)), ((nat_lit 536870912), (nat_lit 1208944266677776844722720)), ((nat_lit
  536870912), (nat_lit 75576310789057414373890)), ((nat_lit 536870912), (nat_lit
  4740813546017315230241)), ((nat_lit 536870912), (nat_lit 313594968322443780626)), ((nat_lit
  536870912), (nat_lit 36893807221363905314)), ((nat_lit 536870912), (nat_lit
  1152939170362106402)), ((nat_lit 536870912), (nat_lit 1208926972854039510852128)), ((nat_lit
  536870912), (nat_lit 75559016965320080503298)), ((nat_lit 536870912), (nat_lit
  4723519722279981359649)), ((nat_lit 536870912), (nat_lit 296301144585109910034)), ((nat_lit
  536870912), (nat_lit 19599983484030034722)), ((nat_lit 536870912), (nat_lit
  2306159746696164130)), ((nat_lit 536870912), (nat_lit 72058766867173922)), ((nat_lit 536870912),
  (nat_lit 1208925891973636015919648)), ((nat_lit 536870912), (nat_lit 75557936084916585570818)),
  ((nat_lit 536870912), (nat_lit 4722438841876486427169)), ((nat_lit 536870912), (nat_lit
  295220264181614977554)), ((nat_lit 536870912), (nat_lit 18519103080535102242)), ((nat_lit
  536870912), (nat_lit 1225279343201231650)), ((nat_lit 536870912), (nat_lit 144398939706299170)),
  ((nat_lit 805306368), (nat_lit 1208925819933703151952416)), ((nat_lit 805306368), (nat_lit
  75557864044983721603586)), ((nat_lit 805306368), (nat_lit 4722366801943622459937)), ((nat_lit
  805306368), (nat_lit 295148224248751010322)), ((nat_lit 805306368), (nat_lit
  18447063147671135010)), ((nat_lit 805306368), (nat_lit 1153239410337264418)), ((nat_lit
  805306368), (nat_lit 72359006842331938))]
/-- The rows as pairs of natural numbers. -/
def V68 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 0), (nat_lit 2), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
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
def C68 : Cols := ⟨[(nat_lit 1606938044258990275540602293400817737968304385231372920291326),
  (nat_lit
  1569275433846670189599148415457050840019417279845392971776), (nat_lit
  1532495540865887498559406682285755285010187702268592127), (nat_lit
  1496577676625484789300228402937467640546404308352000), (nat_lit
  1461501635971103977858820278816522673730830204928), (nat_lit
  1427246332907018267305191802174366341240193024), (nat_lit
  1392436774669743629217157000482485705900032), (nat_lit
  5440527588062689840852337824830212540418), (nat_lit 1330527338889299954891005307651096576)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 1208925819914869148745726), (nat_lit
  75557864026149718396896), (nat_lit 4722366783109619253247), (nat_lit 295148205414747803632),
  (nat_lit 18447044313667928320), (nat_lit 1153220576334057728), (nat_lit 72340172839125248),
  (nat_lit 0), (nat_lit 300239975158016)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 881885922267358), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
