/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 64 to 64 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 64: 7 lines -/

/-- The exponents of the class 64. -/
noncomputable def A64 : List (List ℕ) := [(nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864),
  (nat_lit 1052673), (nat_lit 1052688),
  (nat_lit 1052704), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114113), (nat_lit 1114128),
  (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209),
  (nat_lit 1118224), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit 1179904),
  (nat_lit 1183744), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264),
  (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784), (nat_lit 16777473),
  (nat_lit 16777488), (nat_lit 16777504), (nat_lit 16781313), (nat_lit 16781328), (nat_lit
  16781344), (nat_lit 16785409), (nat_lit 16785424), (nat_lit 16842753), (nat_lit 16842768),
  (nat_lit 16842784), (nat_lit 16843008), (nat_lit 16843024), (nat_lit 16846848), (nat_lit
  16846849), (nat_lit 16846864), (nat_lit 16850944), (nat_lit 16908289), (nat_lit 16908304),
  (nat_lit 16908544), (nat_lit 16912384), (nat_lit 17826048), (nat_lit 17826049), (nat_lit
  17826064), (nat_lit 17829888), (nat_lit 17829889), (nat_lit 17829904), (nat_lit 17833984),
  (nat_lit 17891328), (nat_lit 17891329), (nat_lit 17891344), (nat_lit 17891584), (nat_lit
  17895424), (nat_lit 17956864), (nat_lit 18874624), (nat_lit 18878464), (nat_lit 18939904),
  (nat_lit 33554689), (nat_lit 33554704), (nat_lit 33558529), (nat_lit 33558544), (nat_lit
  33619969), (nat_lit 33619984), (nat_lit 33620224), (nat_lit 33624064), (nat_lit 34603264),
  (nat_lit 34607104), (nat_lit 34668544)].map (digsK 7)
/-- The exponents of the class 64 with the total power of the variables off the face, packed. -/
def tE64 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1048833) (nat_lit 0)
  .leaf) (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf)) (nat_lit 1052704)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784)
  (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) (.node (.node .leaf (nat_lit 1114128) (nat_lit
  0) .leaf) (nat_lit 1114144) (nat_lit 0) .leaf))) (nat_lit 1114368) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf)
  (nat_lit 1118209) (nat_lit 0) (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit
  1122304) (nat_lit 0) .leaf)) (nat_lit 1179649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0)
  (.node (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0) .leaf))))
  (nat_lit 2101249) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2101264)
  (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node
  (.node .leaf (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) .leaf)) (nat_lit
  16777473) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit
  16777504) (nat_lit 0) .leaf) (nat_lit 16781313) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781328) (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) .leaf))) (nat_lit 16785409) (nat_lit
  0) (.node (.node (.node (.node .leaf (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16842753)
  (nat_lit 0) .leaf) (nat_lit 16842768) (nat_lit 0) (.node (.node .leaf (nat_lit 16842784)
  (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) .leaf)) (nat_lit 16843024) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit 0) .leaf)
  (nat_lit 16846864) (nat_lit 0) (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf))))) (nat_lit
  16908289) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16908304)
  (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) .leaf) (nat_lit 16912384) (nat_lit 0) (.node
  (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) .leaf))
  (nat_lit 17826064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf)
  (nat_lit 17829889) (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17833984) (nat_lit 0) .leaf) (nat_lit 17891328) (nat_lit 0) .leaf))) (nat_lit 17891329)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit
  17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node (.node .leaf (nat_lit
  17956864) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) .leaf)) (nat_lit 18878464) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit
  0) .leaf) (nat_lit 33554704) (nat_lit 0) (.node .leaf (nat_lit 33558529) (nat_lit 0) .leaf))))
  (nat_lit 33558544) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 33619969)
  (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node
  (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0) .leaf))
  (nat_lit 34607104) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34668544) (nat_lit 0) .leaf)
  (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435728) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268435744) (nat_lit 0) .leaf) (nat_lit 268439553) (nat_lit 0) .leaf))) (nat_lit
  268439568) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 268439584) (nat_lit 0) .leaf)
  (nat_lit 268443649) (nat_lit 0) .leaf) (nat_lit 268443664) (nat_lit 0) (.node (.node .leaf
  (nat_lit 268500993) (nat_lit 0) .leaf) (nat_lit 268501008) (nat_lit 0) .leaf)) (nat_lit
  268501024) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268501248) (nat_lit 0) .leaf)
  (nat_lit 268501264) (nat_lit 0) .leaf) (nat_lit 268505088) (nat_lit 0) (.node .leaf (nat_lit
  268505089) (nat_lit 0) .leaf)))))) (nat_lit 268505104) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 268509184) (nat_lit 0) .leaf) (nat_lit 268566529) (nat_lit
  0) .leaf) (nat_lit 268566544) (nat_lit 0) (.node (.node .leaf (nat_lit 268566784) (nat_lit 0)
  .leaf) (nat_lit 268570624) (nat_lit 0) .leaf)) (nat_lit 269484033) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 269484048) (nat_lit 0) .leaf) (nat_lit 269484064) (nat_lit 0) .leaf)
  (nat_lit 269484288) (nat_lit 0) (.node (.node .leaf (nat_lit 269484289) (nat_lit 0) .leaf)
  (nat_lit 269484304) (nat_lit 0) .leaf))) (nat_lit 269488128) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 269488129) (nat_lit 0) .leaf) (nat_lit 269488144) (nat_lit 0) .leaf)
  (nat_lit 269492224) (nat_lit 0) (.node (.node .leaf (nat_lit 269549568) (nat_lit 0) .leaf)
  (nat_lit 269549569) (nat_lit 0) .leaf)) (nat_lit 269549584) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 269549824) (nat_lit 0) .leaf) (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit
  269615104) (nat_lit 0) (.node .leaf (nat_lit 270532609) (nat_lit 0) .leaf)))) (nat_lit
  270532624) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 270532864) (nat_lit 0)
  .leaf) (nat_lit 270536704) (nat_lit 0) .leaf) (nat_lit 270598144) (nat_lit 0) (.node (.node
  .leaf (nat_lit 285212673) (nat_lit 0) .leaf) (nat_lit 285212688) (nat_lit 0) .leaf)) (nat_lit
  285212704) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285212928) (nat_lit 0) .leaf)
  (nat_lit 285212929) (nat_lit 0) .leaf) (nat_lit 285212944) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285216768) (nat_lit 0) .leaf) (nat_lit 285216769) (nat_lit 0) .leaf))) (nat_lit
  285216784) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 285220864) (nat_lit 0) .leaf)
  (nat_lit 285278208) (nat_lit 0) .leaf) (nat_lit 285278209) (nat_lit 0) (.node (.node .leaf
  (nat_lit 285278224) (nat_lit 0) .leaf) (nat_lit 285278464) (nat_lit 0) .leaf)) (nat_lit
  285282304) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285343744) (nat_lit 0) .leaf)
  (nat_lit 286261248) (nat_lit 0) .leaf) (nat_lit 286261249) (nat_lit 0) (.node .leaf (nat_lit
  286261264) (nat_lit 0) .leaf))))) (nat_lit 286261504) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 286265344) (nat_lit 0) .leaf) (nat_lit 286326784) (nat_lit 0)
  .leaf) (nat_lit 287309824) (nat_lit 0) (.node (.node .leaf (nat_lit 301989889) (nat_lit 0)
  .leaf) (nat_lit 301989904) (nat_lit 0) .leaf)) (nat_lit 301990144) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 301993984) (nat_lit 0) .leaf) (nat_lit 302055424) (nat_lit 0) .leaf)
  (nat_lit 303038464) (nat_lit 0) (.node (.node .leaf (nat_lit 536870913) (nat_lit 0) .leaf)
  (nat_lit 536870928) (nat_lit 0) .leaf))) (nat_lit 536870944) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 536871168) (nat_lit 0) .leaf) (nat_lit 536871169) (nat_lit 0) .leaf)
  (nat_lit 536871184) (nat_lit 0) (.node (.node .leaf (nat_lit 536875008) (nat_lit 0) .leaf)
  (nat_lit 536875009) (nat_lit 0) .leaf)) (nat_lit 536875024) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 536879104) (nat_lit 0) .leaf) (nat_lit 536936448) (nat_lit 0) .leaf) (nat_lit
  536936449) (nat_lit 0) (.node .leaf (nat_lit 536936464) (nat_lit 0) .leaf)))) (nat_lit
  536936704) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 536940544) (nat_lit 0)
  .leaf) (nat_lit 537001984) (nat_lit 0) .leaf) (nat_lit 537919488) (nat_lit 0) (.node (.node
  .leaf (nat_lit 537919489) (nat_lit 0) .leaf) (nat_lit 537919504) (nat_lit 0) .leaf)) (nat_lit
  537919744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 537923584) (nat_lit 0) .leaf)
  (nat_lit 537985024) (nat_lit 0) .leaf) (nat_lit 538968064) (nat_lit 0) (.node (.node .leaf
  (nat_lit 553648128) (nat_lit 0) .leaf) (nat_lit 553648129) (nat_lit 0) .leaf))) (nat_lit
  553648144) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 553648384) (nat_lit 0) .leaf)
  (nat_lit 553652224) (nat_lit 0) .leaf) (nat_lit 553713664) (nat_lit 0) (.node (.node .leaf
  (nat_lit 554696704) (nat_lit 0) .leaf) (nat_lit 570425344) (nat_lit 0) .leaf)) (nat_lit
  805306369) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 805306384) (nat_lit 0) .leaf)
  (nat_lit 805371904) (nat_lit 0) .leaf) (nat_lit 806354944) (nat_lit 0) (.node .leaf (nat_lit
  822083584) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E64 : List (List ℕ) := (keysK tE64).map (digsK 8)
/-- The rows of the class 64, with the losses. -/
def U64 : List (List ℤ) := [[-2, -1, -2, -1, -1, 0, 0, 4], [-2, -1, 0, 0, 0, 0, 0, 2], [0, 0, -2,
  -1, 0, 0, 0, 2], [0, 0,
  0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 1, 1, 0, 0, -1, 1], [1, 1, 0, 0, 1, 0, 1, -1, 1], [1, 1, 0, 0,
  1, 1, 0, -1, 1], [1, 1, 0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, 1, -1, 1], [1, 1, 1, 1, 0, 1,
  0, -1, 1], [1, 1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 1, 0, -2,
  1], [1, 1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 0, 1, 0], [0,
  0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0,
  0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 64. -/
def S64 : List (List ℤ × List (List ℤ)) := [([-2, -1, -2, -1, -1, 0, 0, 4], [[0, 0, 2, 0, 0, 0, 0,
  1], [0, 0, 2, 0, 0, 0, 2, 1], [0, 0, 2,
  0, 0, 2, 0, 1], [2, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 0, 2, 1], [2, 0, 0, 0, 0, 2, 0, 1]]),
  ([1, 1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 0,
  2, 0, 0, 1], [0, 0, 0, 0, 2, 2, 0, 1], [0, 0, 0, 2, 0, 0, 0, 1], [0, 0, 0, 2, 0, 2, 0, 1], [0,
  2, 0, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 0,
  2, 0, 2, 1], [0, 0, 0, 2, 0, 0, 2, 1], [0, 2, 0, 0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 0, 1, 1, -2,
  1], [[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 2, 2, 0, 0, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0, 1, 0,
  2, 1, 0, 1], [0, 2, 0, 0, 2, 0, 0, 1], [1, 0, 0, 0, 2, 0, 1, 1], [1, 0, 0, 0, 2, 1, 0, 1]]),
  ([1, 1, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 2, 1, 1], [0, 0, 0, 0, 2, 1, 1, 1], [0, 0, 0, 1,
  1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 0, 1], [0, 0, 0, 1, 2, 1, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0,
  0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 0, 0, 1, 2, 0, 1], [0, 1, 0, 0, 2, 1, 0,
  1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 1, 2, 0, 1]]), ([1, 1, 1, 1, 0, 1, 0, -1, 1], [[0, 0,
  0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0, 0, 0, 1, 2, 0, 1, 1],
  [0, 0, 1, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 0, 1, 0,
  2, 1], [0, 1, 0, 0, 2, 0, 1, 1], [1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 0, 0, 1, 0, 2, 1]]), ([1, 1,
  0, 0, 1, 1, 1, -2, 1], [[0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 2, 2, 2, 2, 3], [0, 0, 1, 0, 0, 1,
  1, 1], [0, 0, 2, 0, 2, 2, 2, 3], [0, 0, 4, 0, 4, 0, 2, 3], [0, 0, 4, 0, 4, 2, 0, 3], [0, 1, 1,
  0, 1, 0, 0, 1], [0, 2, 0, 2, 0, 0, 0, 1], [0, 2, 1, 0, 0, 0, 0, 1], [1, 0, 0, 2, 0, 0, 1, 1],
  [1, 0, 0, 2, 0, 1, 0, 1]]), ([1, 1, 0, 0, 1, 0, 1, -1, 1], [[0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 0,
  2, 0, 1, 1, 1], [0, 0, 0, 2, 1, 1, 0, 1], [0, 0, 1, 0, 0, 2, 1, 1], [0, 0, 1, 1, 1, 1, 0, 1],
  [0, 0, 2, 0, 0, 1, 1, 1], [0, 0, 3, 0, 2, 2, 0, 2], [0, 0, 3, 0, 2, 3, 0, 2], [0, 1, 0, 1, 0, 1,
  0, 1], [0, 1, 0, 1, 0, 2, 0, 1], [0, 1, 0, 2, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1, 0, 1], [0, 1, 1,
  0, 0, 2, 0, 1], [0, 1, 1, 1, 0, 1, 0, 1], [0, 2, 3, 0, 0, 2, 0, 2], [0, 2, 3, 0, 0, 3, 0, 2],
  [1, 0, 0, 1, 0, 1, 0, 1], [1, 0, 0, 1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 2,
  0, 1]]), ([1, 1, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 0, 2, 1, 0, 1, 1], [0,
  0, 1, 0, 0, 1, 2, 1], [0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 3, 0, 2, 0, 2, 2], [0, 0, 3, 0, 2, 0, 3,
  2], [0, 1, 0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 0, 2, 1], [0, 1, 0, 2, 0, 0, 1, 1], [0, 1, 1, 0,
  0, 0, 1, 1], [0, 1, 1, 0, 0, 0, 2, 1], [0, 1, 1, 1, 0, 0, 1, 1], [0, 2, 3, 0, 0, 0, 2, 2], [0,
  2, 3, 0, 0, 0, 3, 2], [1, 0, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 0, 0, 1,
  1], [1, 0, 1, 0, 0, 0, 2, 1]]), ([-2, -1, 0, 0, 0, 0, 0, 2], [[0, 2, 1, 0, 0, 0, 1, 1], [0, 2,
  1, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 0, 2, 1, 1],
  [1, 0, 0, 1, 1, 0, 0, 1], [2, 0, 0, 0, 1, 1, 1, 2], [2, 0, 0, 1, 0, 1, 1, 2], [2, 0, 0, 1, 1, 0,
  1, 2], [2, 0, 0, 1, 1, 1, 0, 2], [2, 0, 1, 0, 0, 1, 1, 2], [2, 0, 1, 0, 1, 0, 1, 2], [2, 0, 1,
  0, 1, 1, 0, 2], [2, 2, 2, 0, 2, 0, 0, 3], [3, 0, 0, 1, 1, 1, 1, 3], [3, 0, 1, 0, 1, 1, 1, 3],
  [3, 0, 2, 0, 2, 0, 1, 3], [3, 0, 2, 0, 2, 1, 0, 3]]), ([0, 0, 1, 1, 1, 0, 0, -1, 1], [[0, 1, 0,
  1, 1, 1, 1, 2], [0, 1, 1, 0, 1, 1, 1, 2], [0, 2, 0, 0, 1, 0, 0, 1], [0, 2, 0, 0, 1, 0, 1, 1],
  [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1, 0, 0, 0, 1], [0, 2, 0, 1, 0, 0, 1, 1], [0, 2, 0, 1, 0, 1,
  0, 1], [0, 2, 0, 1, 1, 0, 1, 2], [0, 2, 0, 1, 1, 1, 0, 2], [0, 2, 1, 0, 1, 0, 1, 2], [0, 2, 1,
  0, 1, 1, 0, 2], [0, 3, 0, 1, 1, 0, 0, 2], [0, 3, 1, 0, 1, 0, 0, 2], [1, 0, 0, 1, 1, 1, 1, 2],
  [1, 0, 1, 0, 1, 1, 1, 2], [1, 2, 0, 1, 1, 0, 0, 2], [1, 2, 1, 0, 1, 0, 0, 2]]), ([0, 0, 0, 0, 0,
  1, 1, -1, 1], []), ([1, 1, 1, 1, 1, 1, 1, -3, 1], []), ([0, 0, -2, -1, 0, 0, 0, 2], [])]
theorem ok64 : FacetFamily.Ok 7 (A64.map fun a => (a, 1)) U64 ![21, 35, 24, 40, 51, 59, 59] 77 4
  S64 :=
  by decide +kernel
/-- The facet family of the class 64. -/
noncomputable def F64 : FacetFamily 7 := FacetFamily.ofCheck (A64.map fun a => (a, 1)) U64 _ _ 4
  S64 ok64
/-- The packed raises of the exponents. -/
def As64 : List ℕ := [(nat_lit 19418389424586771067305984), (nat_lit 1284502130367333446713361),
  (nat_lit
  2493427954785802223878144), (nat_lit 19347553927343726389100801), (nat_lit
  1213666633124288768508178), (nat_lit 2422592457542757545672961), (nat_lit
  19352276298630435350577152), (nat_lit 1218389004410997729984529), (nat_lit
  19343126708764863856902657), (nat_lit 1209239414545426236310034), (nat_lit
  2418165238963895013474817), (nat_lit 75871458656711098826785), (nat_lit
  1284797283075179875991568), (nat_lit 5035961413666420621602), (nat_lit
  19347849080051572818379008), (nat_lit 1213961785832135197786385), (nat_lit
  9758332700375382097953), (nat_lit 19343421861472710286180864), (nat_lit
  1209534567253272665588241), (nat_lit 76166611364557528104992), (nat_lit 5331114121512849899809),
  (nat_lit 19418407876117087897260032), (nat_lit 1284520581897650276667409), (nat_lit
  19347572378874043219054849), (nat_lit 1213685084654605598462226), (nat_lit
  19343145160295180686856705), (nat_lit 1209257866075743066264082), (nat_lit
  75889910187027928780833), (nat_lit 5054412943983250575650), (nat_lit
  19418372130500254733697024), (nat_lit 1284484836280817113104401), (nat_lit
  2493410660699285890269184), (nat_lit 19347536633257210055491841), (nat_lit
  1213649339037772434899218), (nat_lit 2422575163456241212064001), (nat_lit
  19352259004543919016968192), (nat_lit 1218371710324481396375569), (nat_lit
  19343109414678347523293697), (nat_lit 1209222120458909902701074), (nat_lit
  2418147944877378679865857), (nat_lit 75854164570194765217825), (nat_lit
  1284779988988663542382608), (nat_lit 5018667327150087012642), (nat_lit
  19347831785965056484770048), (nat_lit 1213944491745618864177425), (nat_lit
  9741038613859048488993), (nat_lit 19343404567386193952571904), (nat_lit
  1209517273166756331979281), (nat_lit 76149317278041194496032), (nat_lit 5313820034996516290849),
  (nat_lit 75577463392665165893666), (nat_lit 19418390582030571563651072), (nat_lit
  1284503287811133943058449), (nat_lit 4741966149620487688483), (nat_lit
  19347555084787526885445889), (nat_lit 1213667790568089264853266), (nat_lit
  9464337436329449164834), (nat_lit 314747570757955490339), (nat_lit 19343127866208664353247745),
  (nat_lit 1209240571989226732655122), (nat_lit 75872616100511595171873), (nat_lit
  5037118857466916966690), (nat_lit 609900278604384768546), (nat_lit 75595914922981995847714),
  (nat_lit 4760417679937317642531), (nat_lit 333199101074785444387), (nat_lit
  19418373287944055230042112), (nat_lit 1284485993724617609449489), (nat_lit
  19347537790701010551836929), (nat_lit 1213650496481572931244306), (nat_lit
  19343110572122148019638785), (nat_lit 1209223277902710399046162), (nat_lit
  75855322013995261562913), (nat_lit 5019824770950583357730), (nat_lit 75578620836465662238754),
  (nat_lit 4743123593420984033571), (nat_lit 315905014558451835427)]
/-- The packed raises of all exponents. -/
def Es64 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 19418389424586771067305984)), ((nat_lit 0),
  (nat_lit
  1284502130367333446713361)), ((nat_lit 0), (nat_lit 2493427954785802223878144)), ((nat_lit 0),
  (nat_lit 19347553927343726389100801)), ((nat_lit 0), (nat_lit 1213666633124288768508178)),
  ((nat_lit 0), (nat_lit 2422592457542757545672961)), ((nat_lit 0), (nat_lit
  19352276298630435350577152)), ((nat_lit 0), (nat_lit 1218389004410997729984529)), ((nat_lit 0),
  (nat_lit 19343126708764863856902657)), ((nat_lit 0), (nat_lit 1209239414545426236310034)),
  ((nat_lit 0), (nat_lit 2418165238963895013474817)), ((nat_lit 0), (nat_lit
  75871458656711098826785)), ((nat_lit 0), (nat_lit 1284797283075179875991568)), ((nat_lit 0),
  (nat_lit 5035961413666420621602)), ((nat_lit 0), (nat_lit 19347849080051572818379008)),
  ((nat_lit 0), (nat_lit 1213961785832135197786385)), ((nat_lit 0), (nat_lit
  9758332700375382097953)), ((nat_lit 0), (nat_lit 19343421861472710286180864)), ((nat_lit 0),
  (nat_lit 1209534567253272665588241)), ((nat_lit 0), (nat_lit 76166611364557528104992)),
  ((nat_lit 0), (nat_lit 5331114121512849899809)), ((nat_lit 0), (nat_lit
  19418407876117087897260032)), ((nat_lit 0), (nat_lit 1284520581897650276667409)), ((nat_lit 0),
  (nat_lit 19347572378874043219054849)), ((nat_lit 0), (nat_lit 1213685084654605598462226)),
  ((nat_lit 0), (nat_lit 19343145160295180686856705)), ((nat_lit 0), (nat_lit
  1209257866075743066264082)), ((nat_lit 0), (nat_lit 75889910187027928780833)), ((nat_lit 0),
  (nat_lit 5054412943983250575650)), ((nat_lit 0), (nat_lit 19418372130500254733697024)),
  ((nat_lit 0), (nat_lit 1284484836280817113104401)), ((nat_lit 0), (nat_lit
  2493410660699285890269184)), ((nat_lit 0), (nat_lit 19347536633257210055491841)), ((nat_lit 0),
  (nat_lit 1213649339037772434899218)), ((nat_lit 0), (nat_lit 2422575163456241212064001)),
  ((nat_lit 0), (nat_lit 19352259004543919016968192)), ((nat_lit 0), (nat_lit
  1218371710324481396375569)), ((nat_lit 0), (nat_lit 19343109414678347523293697)), ((nat_lit 0),
  (nat_lit 1209222120458909902701074)), ((nat_lit 0), (nat_lit 2418147944877378679865857)),
  ((nat_lit 0), (nat_lit 75854164570194765217825)), ((nat_lit 0), (nat_lit
  1284779988988663542382608)), ((nat_lit 0), (nat_lit 5018667327150087012642)), ((nat_lit 0),
  (nat_lit 19347831785965056484770048)), ((nat_lit 0), (nat_lit 1213944491745618864177425)),
  ((nat_lit 0), (nat_lit 9741038613859048488993)), ((nat_lit 0), (nat_lit
  19343404567386193952571904)), ((nat_lit 0), (nat_lit 1209517273166756331979281)), ((nat_lit 0),
  (nat_lit 76149317278041194496032)), ((nat_lit 0), (nat_lit 5313820034996516290849)), ((nat_lit
  0), (nat_lit 75577463392665165893666)), ((nat_lit 0), (nat_lit 19418390582030571563651072)),
  ((nat_lit 0), (nat_lit 1284503287811133943058449)), ((nat_lit 0), (nat_lit
  4741966149620487688483)), ((nat_lit 0), (nat_lit 19347555084787526885445889)), ((nat_lit 0),
  (nat_lit 1213667790568089264853266)), ((nat_lit 0), (nat_lit 9464337436329449164834)), ((nat_lit
  0), (nat_lit 314747570757955490339)), ((nat_lit 0), (nat_lit 19343127866208664353247745)),
  ((nat_lit 0), (nat_lit 1209240571989226732655122)), ((nat_lit 0), (nat_lit
  75872616100511595171873)), ((nat_lit 0), (nat_lit 5037118857466916966690)), ((nat_lit 0),
  (nat_lit 609900278604384768546)), ((nat_lit 0), (nat_lit 75595914922981995847714)), ((nat_lit
  0), (nat_lit 4760417679937317642531)), ((nat_lit 0), (nat_lit 333199101074785444387)), ((nat_lit
  0), (nat_lit 19418373287944055230042112)), ((nat_lit 0), (nat_lit 1284485993724617609449489)),
  ((nat_lit 0), (nat_lit 19347537790701010551836929)), ((nat_lit 0), (nat_lit
  1213650496481572931244306)), ((nat_lit 0), (nat_lit 19343110572122148019638785)), ((nat_lit 0),
  (nat_lit 1209223277902710399046162)), ((nat_lit 0), (nat_lit 75855322013995261562913)),
  ((nat_lit 0), (nat_lit 5019824770950583357730)), ((nat_lit 0), (nat_lit
  75578620836465662238754)), ((nat_lit 0), (nat_lit 4743123593420984033571)), ((nat_lit 0),
  (nat_lit 315905014558451835427)), ((nat_lit 268435456), (nat_lit 19418370977860293839880192)),
  ((nat_lit 268435456), (nat_lit 1284483683640856219287569)), ((nat_lit 268435456), (nat_lit
  2493409508059324996452352)), ((nat_lit 268435456), (nat_lit 19347535480617249161675009)),
  ((nat_lit 268435456), (nat_lit 1213648186397811541082386)), ((nat_lit 268435456), (nat_lit
  2422574010816280318247169)), ((nat_lit 268435456), (nat_lit 19352257851903958123151360)),
  ((nat_lit 268435456), (nat_lit 1218370557684520502558737)), ((nat_lit 268435456), (nat_lit
  19343108262038386629476865)), ((nat_lit 268435456), (nat_lit 1209220967818949008884242)),
  ((nat_lit 268435456), (nat_lit 2418146792237417786049025)), ((nat_lit 268435456), (nat_lit
  75853011930233871400993)), ((nat_lit 268435456), (nat_lit 1284778836348702648565776)), ((nat_lit
  268435456), (nat_lit 5017514687189193195810)), ((nat_lit 268435456), (nat_lit
  19347830633325095590953216)), ((nat_lit 268435456), (nat_lit 1213943339105657970360593)),
  ((nat_lit 268435456), (nat_lit 9739885973898154672161)), ((nat_lit 268435456), (nat_lit
  19343403414746233058755072)), ((nat_lit 268435456), (nat_lit 1209516120526795438162449)),
  ((nat_lit 268435456), (nat_lit 76148164638080300679200)), ((nat_lit 268435456), (nat_lit
  5312667395035622474017)), ((nat_lit 268435456), (nat_lit 19342831560860857030152706)), ((nat_lit
  268435456), (nat_lit 1208944266641419409560083)), ((nat_lit 268435456), (nat_lit
  2417870091059888186724866)), ((nat_lit 268435456), (nat_lit 75576310752704272076834)), ((nat_lit
  268435456), (nat_lit 19418389429390610669834240)), ((nat_lit 268435456), (nat_lit
  1284502135171173049241617)), ((nat_lit 268435456), (nat_lit 4740813509659593871651)), ((nat_lit
  268435456), (nat_lit 19347553932147565991629057)), ((nat_lit 268435456), (nat_lit
  1213666637928128371036434)), ((nat_lit 268435456), (nat_lit 9463184796368555348002)), ((nat_lit
  268435456), (nat_lit 313594930797061673507)), ((nat_lit 268435456), (nat_lit
  19343126713568703459430913)), ((nat_lit 268435456), (nat_lit 1209239419349265838838290)),
  ((nat_lit 268435456), (nat_lit 75871463460550701355041)), ((nat_lit 268435456), (nat_lit
  5035966217506023149858)), ((nat_lit 268435456), (nat_lit 608747638643490951714)), ((nat_lit
  268435456), (nat_lit 19342850012391173860106754)), ((nat_lit 268435456), (nat_lit
  1208962718171736239514131)), ((nat_lit 268435456), (nat_lit 75594762283021102030882)), ((nat_lit
  268435456), (nat_lit 4759265039976423825699)), ((nat_lit 268435456), (nat_lit
  332046461113891627555)), ((nat_lit 268435456), (nat_lit 19342814266774340696543746)), ((nat_lit
  268435456), (nat_lit 1208926972554903075951123)), ((nat_lit 268435456), (nat_lit
  2417852796973371853115906)), ((nat_lit 268435456), (nat_lit 75559016666187938467874)), ((nat_lit
  268435456), (nat_lit 19418372135304094336225280)), ((nat_lit 268435456), (nat_lit
  1284484841084656715632657)), ((nat_lit 268435456), (nat_lit 4723519423143260262691)), ((nat_lit
  268435456), (nat_lit 19347536638061049658020097)), ((nat_lit 268435456), (nat_lit
  1213649343841612037427474)), ((nat_lit 268435456), (nat_lit 9445890709852221739042)), ((nat_lit
  268435456), (nat_lit 296300844280728064547)), ((nat_lit 268435456), (nat_lit
  19343109419482187125821953)), ((nat_lit 268435456), (nat_lit 1209222125262749505229330)),
  ((nat_lit 268435456), (nat_lit 75854169374034367746081)), ((nat_lit 268435456), (nat_lit
  5018672130989689540898)), ((nat_lit 268435456), (nat_lit 591453552127157342754)), ((nat_lit
  268435456), (nat_lit 19599666751128740388)), ((nat_lit 268435456), (nat_lit
  19342832718304657526497794)), ((nat_lit 268435456), (nat_lit 1208945424085219905905171)),
  ((nat_lit 268435456), (nat_lit 75577468196504768421922)), ((nat_lit 268435456), (nat_lit
  4741970953460090216739)), ((nat_lit 268435456), (nat_lit 314752374597558018595)), ((nat_lit
  268435456), (nat_lit 38051197067958694436)), ((nat_lit 268435456), (nat_lit
  19342815424218141192888834)), ((nat_lit 268435456), (nat_lit 1208928129998703572296211)),
  ((nat_lit 268435456), (nat_lit 75560174109988434812962)), ((nat_lit 268435456), (nat_lit
  4724676866943756607779)), ((nat_lit 268435456), (nat_lit 297458288081224409635)), ((nat_lit
  268435456), (nat_lit 20757110551625085476)), ((nat_lit 536870912), (nat_lit
  19342813114134379802726914)), ((nat_lit 536870912), (nat_lit 1208925819914942182134291)),
  ((nat_lit 536870912), (nat_lit 2417851644333410959299074)), ((nat_lit 536870912), (nat_lit
  75557864026227044651042)), ((nat_lit 536870912), (nat_lit 19418370982664133442408448)),
  ((nat_lit 536870912), (nat_lit 1284483688444695821815825)), ((nat_lit 536870912), (nat_lit
  4722366783182366445859)), ((nat_lit 536870912), (nat_lit 19347535485421088764203265)), ((nat_lit
  536870912), (nat_lit 1213648191201651143610642)), ((nat_lit 536870912), (nat_lit
  9444738069891327922210)), ((nat_lit 536870912), (nat_lit 295148204319834247715)), ((nat_lit
  536870912), (nat_lit 19343108266842226232005121)), ((nat_lit 536870912), (nat_lit
  1209220972622788611412498)), ((nat_lit 536870912), (nat_lit 75853016734073473929249)), ((nat_lit
  536870912), (nat_lit 5017519491028795724066)), ((nat_lit 536870912), (nat_lit
  590300912166263525922)), ((nat_lit 536870912), (nat_lit 18447026790234923556)), ((nat_lit
  536870912), (nat_lit 19342831565664696632680962)), ((nat_lit 536870912), (nat_lit
  1208944271445259012088339)), ((nat_lit 536870912), (nat_lit 75576315556543874605090)), ((nat_lit
  536870912), (nat_lit 4740818313499196399907)), ((nat_lit 536870912), (nat_lit
  313599734636664201763)), ((nat_lit 536870912), (nat_lit 36898557107064877604)), ((nat_lit
  536870912), (nat_lit 1152940273901314596)), ((nat_lit 536870912), (nat_lit
  19342814271578180299072002)), ((nat_lit 536870912), (nat_lit 1208926977358742678479379)),
  ((nat_lit 536870912), (nat_lit 75559021470027540996130)), ((nat_lit 536870912), (nat_lit
  4723524226982862790947)), ((nat_lit 536870912), (nat_lit 296305648120330592803)), ((nat_lit
  536870912), (nat_lit 19604470590731268644)), ((nat_lit 536870912), (nat_lit
  2310384074397659684)), ((nat_lit 805306368), (nat_lit 19342813118938219405255170)), ((nat_lit
  805306368), (nat_lit 1208925824718781784662547)), ((nat_lit 805306368), (nat_lit
  295153008159436775971)), ((nat_lit 805306368), (nat_lit 18451830629837451812)), ((nat_lit
  805306368), (nat_lit 1157744113503842852))]
/-- The packed raises of the exponents of numerators. -/
def Et64 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 19418370977860293839880192)), ((nat_lit
  268435456), (nat_lit
  1284483683640856219287569)), ((nat_lit 268435456), (nat_lit 2493409508059324996452352)),
  ((nat_lit 268435456), (nat_lit 19347535480617249161675009)), ((nat_lit 268435456), (nat_lit
  1213648186397811541082386)), ((nat_lit 268435456), (nat_lit 2422574010816280318247169)),
  ((nat_lit 268435456), (nat_lit 19352257851903958123151360)), ((nat_lit 268435456), (nat_lit
  1218370557684520502558737)), ((nat_lit 268435456), (nat_lit 19343108262038386629476865)),
  ((nat_lit 268435456), (nat_lit 1209220967818949008884242)), ((nat_lit 268435456), (nat_lit
  2418146792237417786049025)), ((nat_lit 268435456), (nat_lit 75853011930233871400993)), ((nat_lit
  268435456), (nat_lit 1284778836348702648565776)), ((nat_lit 268435456), (nat_lit
  5017514687189193195810)), ((nat_lit 268435456), (nat_lit 19347830633325095590953216)), ((nat_lit
  268435456), (nat_lit 1213943339105657970360593)), ((nat_lit 268435456), (nat_lit
  9739885973898154672161)), ((nat_lit 268435456), (nat_lit 19343403414746233058755072)), ((nat_lit
  268435456), (nat_lit 1209516120526795438162449)), ((nat_lit 268435456), (nat_lit
  76148164638080300679200)), ((nat_lit 268435456), (nat_lit 5312667395035622474017)), ((nat_lit
  268435456), (nat_lit 19342831560860857030152706)), ((nat_lit 268435456), (nat_lit
  1208944266641419409560083)), ((nat_lit 268435456), (nat_lit 2417870091059888186724866)),
  ((nat_lit 268435456), (nat_lit 75576310752704272076834)), ((nat_lit 268435456), (nat_lit
  19418389429390610669834240)), ((nat_lit 268435456), (nat_lit 1284502135171173049241617)),
  ((nat_lit 268435456), (nat_lit 4740813509659593871651)), ((nat_lit 268435456), (nat_lit
  19347553932147565991629057)), ((nat_lit 268435456), (nat_lit 1213666637928128371036434)),
  ((nat_lit 268435456), (nat_lit 9463184796368555348002)), ((nat_lit 268435456), (nat_lit
  313594930797061673507)), ((nat_lit 268435456), (nat_lit 19343126713568703459430913)), ((nat_lit
  268435456), (nat_lit 1209239419349265838838290)), ((nat_lit 268435456), (nat_lit
  75871463460550701355041)), ((nat_lit 268435456), (nat_lit 5035966217506023149858)), ((nat_lit
  268435456), (nat_lit 608747638643490951714)), ((nat_lit 268435456), (nat_lit
  19342850012391173860106754)), ((nat_lit 268435456), (nat_lit 1208962718171736239514131)),
  ((nat_lit 268435456), (nat_lit 75594762283021102030882)), ((nat_lit 268435456), (nat_lit
  4759265039976423825699)), ((nat_lit 268435456), (nat_lit 332046461113891627555)), ((nat_lit
  268435456), (nat_lit 19342814266774340696543746)), ((nat_lit 268435456), (nat_lit
  1208926972554903075951123)), ((nat_lit 268435456), (nat_lit 2417852796973371853115906)),
  ((nat_lit 268435456), (nat_lit 75559016666187938467874)), ((nat_lit 268435456), (nat_lit
  19418372135304094336225280)), ((nat_lit 268435456), (nat_lit 1284484841084656715632657)),
  ((nat_lit 268435456), (nat_lit 4723519423143260262691)), ((nat_lit 268435456), (nat_lit
  19347536638061049658020097)), ((nat_lit 268435456), (nat_lit 1213649343841612037427474)),
  ((nat_lit 268435456), (nat_lit 9445890709852221739042)), ((nat_lit 268435456), (nat_lit
  296300844280728064547)), ((nat_lit 268435456), (nat_lit 19343109419482187125821953)), ((nat_lit
  268435456), (nat_lit 1209222125262749505229330)), ((nat_lit 268435456), (nat_lit
  75854169374034367746081)), ((nat_lit 268435456), (nat_lit 5018672130989689540898)), ((nat_lit
  268435456), (nat_lit 591453552127157342754)), ((nat_lit 268435456), (nat_lit
  19599666751128740388)), ((nat_lit 268435456), (nat_lit 19342832718304657526497794)), ((nat_lit
  268435456), (nat_lit 1208945424085219905905171)), ((nat_lit 268435456), (nat_lit
  75577468196504768421922)), ((nat_lit 268435456), (nat_lit 4741970953460090216739)), ((nat_lit
  268435456), (nat_lit 314752374597558018595)), ((nat_lit 268435456), (nat_lit
  38051197067958694436)), ((nat_lit 268435456), (nat_lit 19342815424218141192888834)), ((nat_lit
  268435456), (nat_lit 1208928129998703572296211)), ((nat_lit 268435456), (nat_lit
  75560174109988434812962)), ((nat_lit 268435456), (nat_lit 4724676866943756607779)), ((nat_lit
  268435456), (nat_lit 297458288081224409635)), ((nat_lit 268435456), (nat_lit
  20757110551625085476)), ((nat_lit 536870912), (nat_lit 19342813114134379802726914)), ((nat_lit
  536870912), (nat_lit 1208925819914942182134291)), ((nat_lit 536870912), (nat_lit
  2417851644333410959299074)), ((nat_lit 536870912), (nat_lit 75557864026227044651042)), ((nat_lit
  536870912), (nat_lit 19418370982664133442408448)), ((nat_lit 536870912), (nat_lit
  1284483688444695821815825)), ((nat_lit 536870912), (nat_lit 4722366783182366445859)), ((nat_lit
  536870912), (nat_lit 19347535485421088764203265)), ((nat_lit 536870912), (nat_lit
  1213648191201651143610642)), ((nat_lit 536870912), (nat_lit 9444738069891327922210)), ((nat_lit
  536870912), (nat_lit 295148204319834247715)), ((nat_lit 536870912), (nat_lit
  19343108266842226232005121)), ((nat_lit 536870912), (nat_lit 1209220972622788611412498)),
  ((nat_lit 536870912), (nat_lit 75853016734073473929249)), ((nat_lit 536870912), (nat_lit
  5017519491028795724066)), ((nat_lit 536870912), (nat_lit 590300912166263525922)), ((nat_lit
  536870912), (nat_lit 18447026790234923556)), ((nat_lit 536870912), (nat_lit
  19342831565664696632680962)), ((nat_lit 536870912), (nat_lit 1208944271445259012088339)),
  ((nat_lit 536870912), (nat_lit 75576315556543874605090)), ((nat_lit 536870912), (nat_lit
  4740818313499196399907)), ((nat_lit 536870912), (nat_lit 313599734636664201763)), ((nat_lit
  536870912), (nat_lit 36898557107064877604)), ((nat_lit 536870912), (nat_lit
  1152940273901314596)), ((nat_lit 536870912), (nat_lit 19342814271578180299072002)), ((nat_lit
  536870912), (nat_lit 1208926977358742678479379)), ((nat_lit 536870912), (nat_lit
  75559021470027540996130)), ((nat_lit 536870912), (nat_lit 4723524226982862790947)), ((nat_lit
  536870912), (nat_lit 296305648120330592803)), ((nat_lit 536870912), (nat_lit
  19604470590731268644)), ((nat_lit 536870912), (nat_lit 2310384074397659684)), ((nat_lit
  805306368), (nat_lit 19342813118938219405255170)), ((nat_lit 805306368), (nat_lit
  1208925824718781784662547)), ((nat_lit 805306368), (nat_lit 295153008159436775971)), ((nat_lit
  805306368), (nat_lit 18451830629837451812)), ((nat_lit 805306368), (nat_lit
  1157744113503842852))]
/-- The rows as pairs of natural numbers. -/
def V64 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 4)], [(nat_lit 2), (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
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
def C64 : Cols := ⟨[(nat_lit 1645504557321206042153576748442437363679543691630973274892007422),
  (nat_lit
  1606938044258990274149527977428021299330028991176204378700799), (nat_lit
  1569275433846668798524832442660613410669840587505136566270), (nat_lit
  1532495540864496424243433885847115827870465511312588799), (nat_lit
  1496577675234410473326163075760106475125785201999871), (nat_lit
  1461500244896786706988165797909552539915385831424), (nat_lit
  1425855257261818742732237882104779709213573120), (nat_lit
  5571100250174927984371425549905703032850436), (nat_lit
  1362459995022643153808389435034722893824)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  19342813118637906397757406), (nat_lit 1208925824418468777164783), (nat_lit
  75557868529753639681534), (nat_lit 4722371286708961476351), (nat_lit 295152707846429278207),
  (nat_lit 18451530316829954048), (nat_lit 1157443800496345088), (nat_lit 0), (nat_lit
  4803839602528256)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 14111205800087004), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
