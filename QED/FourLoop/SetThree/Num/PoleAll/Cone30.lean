/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 63 to 63 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 63: 7 lines -/

/-- The exponents of the class 63. -/
noncomputable def A63 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65793), (nat_lit 66049),
  (nat_lit 69648), (nat_lit 69888), (nat_lit
  70144), (nat_lit 73744), (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184),
  (nat_lit 135424), (nat_lit 1048593), (nat_lit 1048833), (nat_lit 1049089), (nat_lit 1052688),
  (nat_lit 1052928), (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114129),
  (nat_lit 1114369), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 2097169), (nat_lit 2097409),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 16842753), (nat_lit 16842768), (nat_lit
  16843008), (nat_lit 16843009), (nat_lit 16843264), (nat_lit 16846848), (nat_lit 16846864),
  (nat_lit 16847104), (nat_lit 16850944), (nat_lit 16908289), (nat_lit 16908304), (nat_lit
  16908544), (nat_lit 16912384), (nat_lit 17825793), (nat_lit 17825808), (nat_lit 17826048),
  (nat_lit 17826049), (nat_lit 17826304), (nat_lit 17829888), (nat_lit 17829904), (nat_lit
  17830144), (nat_lit 17833984), (nat_lit 17891329), (nat_lit 17891344), (nat_lit 17891584),
  (nat_lit 17895424), (nat_lit 18874369), (nat_lit 18874384), (nat_lit 18874624), (nat_lit
  18878464), (nat_lit 33619969), (nat_lit 33619984), (nat_lit 33620224), (nat_lit 33624064),
  (nat_lit 34603009), (nat_lit 34603024), (nat_lit 34603264), (nat_lit 34607104)].map (digsK 7)
/-- The exponents of the class 63 with the total power of the variables off the face, packed. -/
def tE63 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65553) (nat_lit 0) .leaf)
  (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0) (.node (.node .leaf (nat_lit
  69648) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit 0) .leaf)) (nat_lit 70144) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) .leaf)
  (nat_lit 131089) (nat_lit 0) (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf))) (nat_lit 135184)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit
  1048593) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) (.node (.node .leaf (nat_lit 1049089)
  (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf)) (nat_lit 1052928) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) .leaf)
  (nat_lit 1057024) (nat_lit 0) (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf)))) (nat_lit
  1114369) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1118224) (nat_lit 0)
  .leaf) (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit 2101504)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842768)
  (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0)
  .leaf))) (nat_lit 16843264) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16846848)
  (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) (.node
  (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit 16908289) (nat_lit 0) .leaf))
  (nat_lit 16908304) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16908544) (nat_lit 0) .leaf)
  (nat_lit 16912384) (nat_lit 0) .leaf) (nat_lit 17825793) (nat_lit 0) (.node .leaf (nat_lit
  17825808) (nat_lit 0) .leaf))))) (nat_lit 17826048) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) .leaf)
  (nat_lit 17829888) (nat_lit 0) (.node (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf)
  (nat_lit 17830144) (nat_lit 0) .leaf)) (nat_lit 17833984) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 17891329) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584)
  (nat_lit 0) (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf))) (nat_lit 18874369) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 18874384) (nat_lit 0) .leaf) (nat_lit 18874624)
  (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node (.node .leaf (nat_lit 33619969)
  (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit 0) .leaf)) (nat_lit 33620224) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) .leaf)
  (nat_lit 34603024) (nat_lit 0) (.node .leaf (nat_lit 34603264) (nat_lit 0) .leaf)))) (nat_lit
  34607104) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 268435473) (nat_lit 0)
  .leaf) (nat_lit 268435713) (nat_lit 0) .leaf) (nat_lit 268435969) (nat_lit 0) (.node (.node
  .leaf (nat_lit 268439568) (nat_lit 0) .leaf) (nat_lit 268439808) (nat_lit 0) .leaf)) (nat_lit
  268440064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268443664) (nat_lit 0) .leaf)
  (nat_lit 268443904) (nat_lit 0) .leaf) (nat_lit 268500993) (nat_lit 0) (.node .leaf (nat_lit
  268501008) (nat_lit 0) .leaf))) (nat_lit 268501009) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 268501248) (nat_lit 0) .leaf) (nat_lit 268501249) (nat_lit 0) .leaf) (nat_lit
  268501504) (nat_lit 0) (.node .leaf (nat_lit 268505088) (nat_lit 0) .leaf)) (nat_lit 268505104)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 268505344) (nat_lit 0) .leaf) (nat_lit
  268509184) (nat_lit 0) .leaf) (nat_lit 268566529) (nat_lit 0) (.node .leaf (nat_lit 268566544)
  (nat_lit 0) .leaf)))))) (nat_lit 268566784) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 268570624) (nat_lit 0) .leaf) (nat_lit 269484033) (nat_lit 0)
  .leaf) (nat_lit 269484048) (nat_lit 0) (.node (.node .leaf (nat_lit 269484049) (nat_lit 0)
  .leaf) (nat_lit 269484288) (nat_lit 0) .leaf)) (nat_lit 269484289) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 269484544) (nat_lit 0) .leaf) (nat_lit 269488128) (nat_lit 0) .leaf)
  (nat_lit 269488144) (nat_lit 0) (.node .leaf (nat_lit 269488384) (nat_lit 0) .leaf))) (nat_lit
  269492224) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 269549569) (nat_lit 0) .leaf)
  (nat_lit 269549584) (nat_lit 0) .leaf) (nat_lit 269549824) (nat_lit 0) (.node (.node .leaf
  (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit 270532609) (nat_lit 0) .leaf)) (nat_lit
  270532624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 270532864) (nat_lit 0) .leaf)
  (nat_lit 270536704) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) (.node .leaf (nat_lit
  285212688) (nat_lit 0) .leaf)))) (nat_lit 285212928) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 285212929) (nat_lit 0) .leaf) (nat_lit 285213184) (nat_lit 0) .leaf)
  (nat_lit 285216768) (nat_lit 0) (.node (.node .leaf (nat_lit 285216784) (nat_lit 0) .leaf)
  (nat_lit 285217024) (nat_lit 0) .leaf)) (nat_lit 285220864) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 285278208) (nat_lit 0) .leaf) (nat_lit 285278209) (nat_lit 0) .leaf) (nat_lit
  285278224) (nat_lit 0) (.node .leaf (nat_lit 285278464) (nat_lit 0) .leaf))) (nat_lit 285282304)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 285343744) (nat_lit 0) .leaf) (nat_lit
  286261248) (nat_lit 0) .leaf) (nat_lit 286261249) (nat_lit 0) (.node .leaf (nat_lit 286261264)
  (nat_lit 0) .leaf)) (nat_lit 286261504) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  286265344) (nat_lit 0) .leaf) (nat_lit 286326784) (nat_lit 0) .leaf) (nat_lit 287309824)
  (nat_lit 0) (.node .leaf (nat_lit 301989889) (nat_lit 0) .leaf))))) (nat_lit 301989904) (nat_lit
  0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 301990144) (nat_lit 0) .leaf)
  (nat_lit 301993984) (nat_lit 0) .leaf) (nat_lit 302055424) (nat_lit 0) (.node (.node .leaf
  (nat_lit 303038464) (nat_lit 0) .leaf) (nat_lit 536870913) (nat_lit 0) .leaf)) (nat_lit
  536870928) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 536870929) (nat_lit 0) .leaf)
  (nat_lit 536871168) (nat_lit 0) .leaf) (nat_lit 536871169) (nat_lit 0) (.node .leaf (nat_lit
  536871424) (nat_lit 0) .leaf))) (nat_lit 536875008) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 536875024) (nat_lit 0) .leaf) (nat_lit 536875264) (nat_lit 0) .leaf) (nat_lit
  536879104) (nat_lit 0) (.node (.node .leaf (nat_lit 536936448) (nat_lit 0) .leaf) (nat_lit
  536936449) (nat_lit 0) .leaf)) (nat_lit 536936464) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 536936704) (nat_lit 0) .leaf) (nat_lit 536940544) (nat_lit 0) .leaf) (nat_lit
  537001984) (nat_lit 0) (.node .leaf (nat_lit 537919488) (nat_lit 0) .leaf)))) (nat_lit
  537919489) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 537919504) (nat_lit 0)
  .leaf) (nat_lit 537919744) (nat_lit 0) .leaf) (nat_lit 537923584) (nat_lit 0) (.node (.node
  .leaf (nat_lit 537985024) (nat_lit 0) .leaf) (nat_lit 538968064) (nat_lit 0) .leaf)) (nat_lit
  553648128) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 553648129) (nat_lit 0) .leaf)
  (nat_lit 553648144) (nat_lit 0) .leaf) (nat_lit 553648384) (nat_lit 0) (.node .leaf (nat_lit
  553652224) (nat_lit 0) .leaf))) (nat_lit 553713664) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 554696704) (nat_lit 0) .leaf) (nat_lit 570425344) (nat_lit 0) .leaf) (nat_lit
  805306369) (nat_lit 0) (.node .leaf (nat_lit 805306384) (nat_lit 0) .leaf)) (nat_lit 805306624)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 805310464) (nat_lit 0) .leaf) (nat_lit
  805371904) (nat_lit 0) .leaf) (nat_lit 806354944) (nat_lit 0) (.node .leaf (nat_lit 822083584)
  (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E63 : List (List ℕ) := (keysK tE63).map (digsK 8)
/-- The rows of the class 63, with the losses. -/
def U63 : List (List ℤ) := [[-2, -2, -1, -1, 0, 0, -1, 4], [-2, 0, 0, -1, 0, 0, 0, 2], [0, -2, -1,
  0, 0, 0, 0, 2], [0, 0,
  0, 0, 1, 1, 0, -1, 1], [0, 1, 1, 0, 0, 0, 1, -1, 1], [1, 0, 0, 1, 0, 0, 1, -1, 1], [1, 1, 1, 1,
  0, 0, 0, -1, 1], [1, 1, 1, 1, 0, 0, 1, -2, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0,
  0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0,
  1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 63. -/
def S63 : List (List ℤ × List (List ℤ)) := [([-2, -2, -1, -1, 0, 0, -1, 4], [[0, 2, 0, 0, 0, 0, 0,
  1], [0, 2, 0, 0, 0, 2, 0, 1], [0, 2, 0,
  0, 2, 0, 0, 1], [2, 0, 0, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2, 0, 1], [2, 0, 0, 0, 2, 0, 0, 1]]),
  ([1, 1, 1, 1, 0, 0, 1, -2, 1], [[0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 0,
  2, 0, 2, 1], [0, 0, 0, 2, 0, 0, 0, 1], [0, 0, 0, 2, 0, 2, 0, 1], [0, 0, 0, 2, 2, 0, 0, 1], [0,
  0, 2, 0, 0, 0, 0, 1], [0, 0, 2, 0, 0, 2, 0, 1], [0, 0, 2, 0, 2, 0, 0, 1]]), ([-2, 0, 0, -1, 0,
  0, 0, 2], [[0, 0, 0, 2, 0, 0, 2, 1], [0, 0, 2, 2, 0, 0, 0, 1], [0, 1, 0, 2, 0, 0, 0, 1], [0, 1,
  0, 2, 0, 1, 0, 1], [0, 1, 0, 2, 1, 0, 0, 1], [1, 0, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 0, 2, 1],
  [1, 0, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 0, 2, 1, 1], [1, 0, 0, 0, 1, 0, 2, 1], [1, 0, 0, 0, 2, 0,
  1, 1], [1, 0, 1, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 2, 0, 1], [1, 0, 1, 0, 2, 0, 0, 1], [1, 0, 2,
  0, 0, 0, 0, 1], [1, 0, 2, 0, 0, 1, 0, 1], [1, 0, 2, 0, 1, 0, 0, 1], [1, 1, 0, 0, 0, 0, 0, 1],
  [1, 1, 0, 0, 0, 2, 0, 1], [1, 1, 0, 0, 2, 0, 0, 1]]), ([0, 1, 1, 0, 0, 0, 1, -1, 1], [[0, 0, 0,
  1, 0, 0, 1, 1], [0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 0, 1, 2, 0, 1, 1], [0, 0, 0, 2, 0, 0, 1, 1],
  [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 0, 2, 1, 0, 1, 1], [0, 0, 1, 1, 0, 0, 0, 1], [0, 0, 1, 1, 0, 2,
  0, 1], [0, 0, 1, 1, 2, 0, 0, 1], [0, 0, 1, 2, 0, 0, 0, 1], [0, 0, 1, 2, 0, 1, 0, 1], [0, 0, 1,
  2, 1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 0, 1], [0, 1, 0, 1, 0, 2, 0, 1], [0, 1, 0, 1, 2, 0, 0, 1]]),
  ([0, -2, -1, 0, 0, 0, 0, 2], [[0, 0, 2, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0,
  0, 0, 2, 1], [0, 1, 0, 0, 0, 1, 2, 1], [0, 1, 0, 0, 0, 2, 1, 1], [0, 1, 0, 0, 1, 0, 2, 1], [0,
  1, 0, 0, 2, 0, 1, 1]]), ([1, 0, 0, 1, 0, 0, 1, -1, 1], [[0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 1, 0,
  0, 2, 1, 1], [0, 0, 1, 0, 2, 0, 1, 1], [0, 0, 2, 0, 0, 0, 1, 1], [0, 0, 2, 0, 0, 1, 1, 1], [0,
  0, 2, 0, 1, 0, 1, 1], [0, 0, 2, 1, 0, 0, 0, 1], [0, 0, 2, 1, 0, 1, 0, 1], [0, 0, 2, 1, 1, 0, 0,
  1]]), ([1, 1, 1, 1, 0, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 0, 0, 3, 1]]), ([0,
  0, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 0, 1, 1,
  0, 1, 1], [0, 0, 0, 1, 1, 0, 2, 1], [0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 0, 1, 2, 1], [0, 0,
  1, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, 0, 2, 1], [0, 0, 1, 1, 0, 1, 0, 1], [0, 0, 1, 1, 1, 0, 0, 1],
  [0, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 0,
  0, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 0, 1, 1], [1, 0, 1, 0, 0, 1, 0, 1], [1, 0, 1,
  0, 1, 0, 0, 1], [1, 1, 0, 0, 0, 1, 0, 1], [1, 1, 0, 0, 1, 0, 0, 1]])]
theorem ok63 : FacetFamily.Ok 7 (A63.map fun a => (a, 1)) U63 ![21, 21, 35, 35, 45, 45, 46] 66 4
  S63 :=
  by decide +kernel
/-- The facet family of the class 63. -/
noncomputable def F63 : FacetFamily 7 := FacetFamily.ofCheck (A63.map fun a => (a, 1)) U63 _ _ 4
  S63 ok63
/-- The packed raises of the exponents. -/
def As63 : List ℕ := [(nat_lit 1224996690847596544), (nat_lit 1157442696437039361), (nat_lit
  1161946296349687808),
  (nat_lit 72356661217460241), (nat_lit 4802666806903058), (nat_lit 9306266719551505), (nat_lit
  72638136480432128), (nat_lit 5084142069874945), (nat_lit 1225014283033645056), (nat_lit
  1157460288623087873), (nat_lit 72374253403508753), (nat_lit 4820258992951570), (nat_lit
  1224980198173179904), (nat_lit 1157426203762622721), (nat_lit 1161929803675271168), (nat_lit
  72340168543043601), (nat_lit 4786174132486418), (nat_lit 9289774045134865), (nat_lit
  72621643806015488), (nat_lit 5067649395458305), (nat_lit 1224997790359228416), (nat_lit
  1157443795948671233), (nat_lit 72357760729092113), (nat_lit 4803766318534930), (nat_lit
  1224981297684811776), (nat_lit 1157427303274254593), (nat_lit 72341268054675473), (nat_lit
  4787273644118290), (nat_lit 1152939165513417217), (nat_lit 72075254943514657), (nat_lit
  4521260532957474), (nat_lit 1157442765426065664), (nat_lit 9024860445605921), (nat_lit
  299135883280914), (nat_lit 72356730206486544), (nat_lit 4802735795929361), (nat_lit
  580611146252801), (nat_lit 1152956757699465729), (nat_lit 72092847129563169), (nat_lit
  4538852719005986), (nat_lit 316728069329426), (nat_lit 1152922672839000577), (nat_lit
  72058762269098017), (nat_lit 4504767858540834), (nat_lit 1157426272751649024), (nat_lit
  9008367771189281), (nat_lit 282643208864274), (nat_lit 72340237532069904), (nat_lit
  4786243121512721), (nat_lit 564118471836161), (nat_lit 1152940265025049089), (nat_lit
  72076354455146529), (nat_lit 4522360044589346), (nat_lit 300235394912786), (nat_lit
  1152923772350632449), (nat_lit 72059861780729889), (nat_lit 4505867370172706), (nat_lit
  283742720496146), (nat_lit 1152939234502443520), (nat_lit 72075323932540960), (nat_lit
  4521329521983777), (nat_lit 299204872307217), (nat_lit 1152922741828026880), (nat_lit
  72058831258124320), (nat_lit 4504836847567137), (nat_lit 282712197890577)]
/-- The packed raises of all exponents. -/
def Es63 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1224996690847596544)), ((nat_lit 0), (nat_lit
  1157442696437039361)),
  ((nat_lit 0), (nat_lit 1161946296349687808)), ((nat_lit 0), (nat_lit 72356661217460241)),
  ((nat_lit 0), (nat_lit 4802666806903058)), ((nat_lit 0), (nat_lit 9306266719551505)), ((nat_lit
  0), (nat_lit 72638136480432128)), ((nat_lit 0), (nat_lit 5084142069874945)), ((nat_lit 0),
  (nat_lit 1225014283033645056)), ((nat_lit 0), (nat_lit 1157460288623087873)), ((nat_lit 0),
  (nat_lit 72374253403508753)), ((nat_lit 0), (nat_lit 4820258992951570)), ((nat_lit 0), (nat_lit
  1224980198173179904)), ((nat_lit 0), (nat_lit 1157426203762622721)), ((nat_lit 0), (nat_lit
  1161929803675271168)), ((nat_lit 0), (nat_lit 72340168543043601)), ((nat_lit 0), (nat_lit
  4786174132486418)), ((nat_lit 0), (nat_lit 9289774045134865)), ((nat_lit 0), (nat_lit
  72621643806015488)), ((nat_lit 0), (nat_lit 5067649395458305)), ((nat_lit 0), (nat_lit
  1224997790359228416)), ((nat_lit 0), (nat_lit 1157443795948671233)), ((nat_lit 0), (nat_lit
  72357760729092113)), ((nat_lit 0), (nat_lit 4803766318534930)), ((nat_lit 0), (nat_lit
  1224981297684811776)), ((nat_lit 0), (nat_lit 1157427303274254593)), ((nat_lit 0), (nat_lit
  72341268054675473)), ((nat_lit 0), (nat_lit 4787273644118290)), ((nat_lit 0), (nat_lit
  1152939165513417217)), ((nat_lit 0), (nat_lit 72075254943514657)), ((nat_lit 0), (nat_lit
  4521260532957474)), ((nat_lit 0), (nat_lit 1157442765426065664)), ((nat_lit 0), (nat_lit
  9024860445605921)), ((nat_lit 0), (nat_lit 299135883280914)), ((nat_lit 0), (nat_lit
  72356730206486544)), ((nat_lit 0), (nat_lit 4802735795929361)), ((nat_lit 0), (nat_lit
  580611146252801)), ((nat_lit 0), (nat_lit 1152956757699465729)), ((nat_lit 0), (nat_lit
  72092847129563169)), ((nat_lit 0), (nat_lit 4538852719005986)), ((nat_lit 0), (nat_lit
  316728069329426)), ((nat_lit 0), (nat_lit 1152922672839000577)), ((nat_lit 0), (nat_lit
  72058762269098017)), ((nat_lit 0), (nat_lit 4504767858540834)), ((nat_lit 0), (nat_lit
  1157426272751649024)), ((nat_lit 0), (nat_lit 9008367771189281)), ((nat_lit 0), (nat_lit
  282643208864274)), ((nat_lit 0), (nat_lit 72340237532069904)), ((nat_lit 0), (nat_lit
  4786243121512721)), ((nat_lit 0), (nat_lit 564118471836161)), ((nat_lit 0), (nat_lit
  1152940265025049089)), ((nat_lit 0), (nat_lit 72076354455146529)), ((nat_lit 0), (nat_lit
  4522360044589346)), ((nat_lit 0), (nat_lit 300235394912786)), ((nat_lit 0), (nat_lit
  1152923772350632449)), ((nat_lit 0), (nat_lit 72059861780729889)), ((nat_lit 0), (nat_lit
  4505867370172706)), ((nat_lit 0), (nat_lit 283742720496146)), ((nat_lit 0), (nat_lit
  1152939234502443520)), ((nat_lit 0), (nat_lit 72075323932540960)), ((nat_lit 0), (nat_lit
  4521329521983777)), ((nat_lit 0), (nat_lit 299204872307217)), ((nat_lit 0), (nat_lit
  1152922741828026880)), ((nat_lit 0), (nat_lit 72058831258124320)), ((nat_lit 0), (nat_lit
  4504836847567137)), ((nat_lit 0), (nat_lit 282712197890577)), ((nat_lit 268435456), (nat_lit
  1224979098947878912)), ((nat_lit 268435456), (nat_lit 1157425104537321729)), ((nat_lit
  268435456), (nat_lit 1161928704449970176)), ((nat_lit 268435456), (nat_lit 72339069317742609)),
  ((nat_lit 268435456), (nat_lit 4785074907185426)), ((nat_lit 268435456), (nat_lit
  9288674819833873)), ((nat_lit 268435456), (nat_lit 72620544580714496)), ((nat_lit 268435456),
  (nat_lit 5066550170157313)), ((nat_lit 268435456), (nat_lit 1152939096810721794)), ((nat_lit
  268435456), (nat_lit 72075186240819234)), ((nat_lit 268435456), (nat_lit 1224996691133927424)),
  ((nat_lit 268435456), (nat_lit 4521191830262051)), ((nat_lit 268435456), (nat_lit
  1157442696723370241)), ((nat_lit 268435456), (nat_lit 9024791742910498)), ((nat_lit 268435456),
  (nat_lit 299067180585491)), ((nat_lit 268435456), (nat_lit 72356661503791121)), ((nat_lit
  268435456), (nat_lit 4802667093233938)), ((nat_lit 268435456), (nat_lit 580542443557378)),
  ((nat_lit 268435456), (nat_lit 1152956688996770306)), ((nat_lit 268435456), (nat_lit
  72092778426867746)), ((nat_lit 268435456), (nat_lit 4538784016310563)), ((nat_lit 268435456),
  (nat_lit 316659366634003)), ((nat_lit 268435456), (nat_lit 1152922604136305154)), ((nat_lit
  268435456), (nat_lit 72058693566402594)), ((nat_lit 268435456), (nat_lit 1224980198459510784)),
  ((nat_lit 268435456), (nat_lit 4504699155845411)), ((nat_lit 268435456), (nat_lit
  1157426204048953601)), ((nat_lit 268435456), (nat_lit 9008299068493858)), ((nat_lit 268435456),
  (nat_lit 282574506168851)), ((nat_lit 268435456), (nat_lit 72340168829374481)), ((nat_lit
  268435456), (nat_lit 4786174418817298)), ((nat_lit 268435456), (nat_lit 564049769140738)),
  ((nat_lit 268435456), (nat_lit 1152940196322353666)), ((nat_lit 268435456), (nat_lit
  72076285752451106)), ((nat_lit 268435456), (nat_lit 4522291341893923)), ((nat_lit 268435456),
  (nat_lit 300166692217363)), ((nat_lit 268435456), (nat_lit 1152923703647937026)), ((nat_lit
  268435456), (nat_lit 72059793078034466)), ((nat_lit 268435456), (nat_lit 4505798667477283)),
  ((nat_lit 268435456), (nat_lit 283674017800723)), ((nat_lit 268435456), (nat_lit
  1152921573613699585)), ((nat_lit 268435456), (nat_lit 72057663043797025)), ((nat_lit 268435456),
  (nat_lit 4503668633239842)), ((nat_lit 268435456), (nat_lit 1157425173526348032)), ((nat_lit
  268435456), (nat_lit 9007268545888289)), ((nat_lit 268435456), (nat_lit 281543983563282)),
  ((nat_lit 268435456), (nat_lit 72339138306768912)), ((nat_lit 268435456), (nat_lit
  4785143896211729)), ((nat_lit 268435456), (nat_lit 563019246535169)), ((nat_lit 268435456),
  (nat_lit 17660906639907)), ((nat_lit 268435456), (nat_lit 1152939165799748097)), ((nat_lit
  268435456), (nat_lit 72075255229845537)), ((nat_lit 268435456), (nat_lit 4521260819288354)),
  ((nat_lit 268435456), (nat_lit 299136169611794)), ((nat_lit 268435456), (nat_lit
  35253092688419)), ((nat_lit 268435456), (nat_lit 1168232223267)), ((nat_lit 268435456), (nat_lit
  1152922673125331457)), ((nat_lit 268435456), (nat_lit 72058762555428897)), ((nat_lit 268435456),
  (nat_lit 4504768144871714)), ((nat_lit 268435456), (nat_lit 282643495195154)), ((nat_lit
  268435456), (nat_lit 18760418271779)), ((nat_lit 268435456), (nat_lit 2267743855139)), ((nat_lit
  268435456), (nat_lit 1152921642602725888)), ((nat_lit 268435456), (nat_lit 72057732032823328)),
  ((nat_lit 268435456), (nat_lit 4503737622266145)), ((nat_lit 268435456), (nat_lit
  281612972589585)), ((nat_lit 268435456), (nat_lit 17729895666210)), ((nat_lit 268435456),
  (nat_lit 1237221249570)), ((nat_lit 536870912), (nat_lit 1152921504911004162)), ((nat_lit
  536870912), (nat_lit 72057594341101602)), ((nat_lit 536870912), (nat_lit 1224979099234209792)),
  ((nat_lit 536870912), (nat_lit 4503599930544419)), ((nat_lit 536870912), (nat_lit
  1157425104823652609)), ((nat_lit 536870912), (nat_lit 9007199843192866)), ((nat_lit 536870912),
  (nat_lit 281475280867859)), ((nat_lit 536870912), (nat_lit 72339069604073489)), ((nat_lit
  536870912), (nat_lit 4785075193516306)), ((nat_lit 536870912), (nat_lit 562950543839746)),
  ((nat_lit 536870912), (nat_lit 17592203944484)), ((nat_lit 536870912), (nat_lit
  1152939097097052674)), ((nat_lit 536870912), (nat_lit 72075186527150114)), ((nat_lit 536870912),
  (nat_lit 4521192116592931)), ((nat_lit 536870912), (nat_lit 299067466916371)), ((nat_lit
  536870912), (nat_lit 35184389992996)), ((nat_lit 536870912), (nat_lit 1099529527844)), ((nat_lit
  536870912), (nat_lit 1152922604422636034)), ((nat_lit 536870912), (nat_lit 72058693852733474)),
  ((nat_lit 536870912), (nat_lit 4504699442176291)), ((nat_lit 536870912), (nat_lit
  282574792499731)), ((nat_lit 536870912), (nat_lit 18691715576356)), ((nat_lit 536870912),
  (nat_lit 2199041159716)), ((nat_lit 536870912), (nat_lit 69006922275)), ((nat_lit 536870912),
  (nat_lit 1152921573900030465)), ((nat_lit 536870912), (nat_lit 72057663330127905)), ((nat_lit
  536870912), (nat_lit 4503668919570722)), ((nat_lit 536870912), (nat_lit 281544269894162)),
  ((nat_lit 536870912), (nat_lit 17661192970787)), ((nat_lit 536870912), (nat_lit 1168518554147)),
  ((nat_lit 536870912), (nat_lit 137995948578)), ((nat_lit 805306368), (nat_lit
  1152921505197335042)), ((nat_lit 805306368), (nat_lit 72057594627432482)), ((nat_lit 805306368),
  (nat_lit 4503600216875299)), ((nat_lit 805306368), (nat_lit 281475567198739)), ((nat_lit
  805306368), (nat_lit 17592490275364)), ((nat_lit 805306368), (nat_lit 1099815858724)), ((nat_lit
  805306368), (nat_lit 69293253155))]
/-- The packed raises of the exponents of numerators. -/
def Et63 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 1224979098947878912)), ((nat_lit
  268435456), (nat_lit
  1157425104537321729)), ((nat_lit 268435456), (nat_lit 1161928704449970176)), ((nat_lit
  268435456), (nat_lit 72339069317742609)), ((nat_lit 268435456), (nat_lit 4785074907185426)),
  ((nat_lit 268435456), (nat_lit 9288674819833873)), ((nat_lit 268435456), (nat_lit
  72620544580714496)), ((nat_lit 268435456), (nat_lit 5066550170157313)), ((nat_lit 268435456),
  (nat_lit 1152939096810721794)), ((nat_lit 268435456), (nat_lit 72075186240819234)), ((nat_lit
  268435456), (nat_lit 1224996691133927424)), ((nat_lit 268435456), (nat_lit 4521191830262051)),
  ((nat_lit 268435456), (nat_lit 1157442696723370241)), ((nat_lit 268435456), (nat_lit
  9024791742910498)), ((nat_lit 268435456), (nat_lit 299067180585491)), ((nat_lit 268435456),
  (nat_lit 72356661503791121)), ((nat_lit 268435456), (nat_lit 4802667093233938)), ((nat_lit
  268435456), (nat_lit 580542443557378)), ((nat_lit 268435456), (nat_lit 1152956688996770306)),
  ((nat_lit 268435456), (nat_lit 72092778426867746)), ((nat_lit 268435456), (nat_lit
  4538784016310563)), ((nat_lit 268435456), (nat_lit 316659366634003)), ((nat_lit 268435456),
  (nat_lit 1152922604136305154)), ((nat_lit 268435456), (nat_lit 72058693566402594)), ((nat_lit
  268435456), (nat_lit 1224980198459510784)), ((nat_lit 268435456), (nat_lit 4504699155845411)),
  ((nat_lit 268435456), (nat_lit 1157426204048953601)), ((nat_lit 268435456), (nat_lit
  9008299068493858)), ((nat_lit 268435456), (nat_lit 282574506168851)), ((nat_lit 268435456),
  (nat_lit 72340168829374481)), ((nat_lit 268435456), (nat_lit 4786174418817298)), ((nat_lit
  268435456), (nat_lit 564049769140738)), ((nat_lit 268435456), (nat_lit 1152940196322353666)),
  ((nat_lit 268435456), (nat_lit 72076285752451106)), ((nat_lit 268435456), (nat_lit
  4522291341893923)), ((nat_lit 268435456), (nat_lit 300166692217363)), ((nat_lit 268435456),
  (nat_lit 1152923703647937026)), ((nat_lit 268435456), (nat_lit 72059793078034466)), ((nat_lit
  268435456), (nat_lit 4505798667477283)), ((nat_lit 268435456), (nat_lit 283674017800723)),
  ((nat_lit 268435456), (nat_lit 1152921573613699585)), ((nat_lit 268435456), (nat_lit
  72057663043797025)), ((nat_lit 268435456), (nat_lit 4503668633239842)), ((nat_lit 268435456),
  (nat_lit 1157425173526348032)), ((nat_lit 268435456), (nat_lit 9007268545888289)), ((nat_lit
  268435456), (nat_lit 281543983563282)), ((nat_lit 268435456), (nat_lit 72339138306768912)),
  ((nat_lit 268435456), (nat_lit 4785143896211729)), ((nat_lit 268435456), (nat_lit
  563019246535169)), ((nat_lit 268435456), (nat_lit 17660906639907)), ((nat_lit 268435456),
  (nat_lit 1152939165799748097)), ((nat_lit 268435456), (nat_lit 72075255229845537)), ((nat_lit
  268435456), (nat_lit 4521260819288354)), ((nat_lit 268435456), (nat_lit 299136169611794)),
  ((nat_lit 268435456), (nat_lit 35253092688419)), ((nat_lit 268435456), (nat_lit 1168232223267)),
  ((nat_lit 268435456), (nat_lit 1152922673125331457)), ((nat_lit 268435456), (nat_lit
  72058762555428897)), ((nat_lit 268435456), (nat_lit 4504768144871714)), ((nat_lit 268435456),
  (nat_lit 282643495195154)), ((nat_lit 268435456), (nat_lit 18760418271779)), ((nat_lit
  268435456), (nat_lit 2267743855139)), ((nat_lit 268435456), (nat_lit 1152921642602725888)),
  ((nat_lit 268435456), (nat_lit 72057732032823328)), ((nat_lit 268435456), (nat_lit
  4503737622266145)), ((nat_lit 268435456), (nat_lit 281612972589585)), ((nat_lit 268435456),
  (nat_lit 17729895666210)), ((nat_lit 268435456), (nat_lit 1237221249570)), ((nat_lit 536870912),
  (nat_lit 1152921504911004162)), ((nat_lit 536870912), (nat_lit 72057594341101602)), ((nat_lit
  536870912), (nat_lit 1224979099234209792)), ((nat_lit 536870912), (nat_lit 4503599930544419)),
  ((nat_lit 536870912), (nat_lit 1157425104823652609)), ((nat_lit 536870912), (nat_lit
  9007199843192866)), ((nat_lit 536870912), (nat_lit 281475280867859)), ((nat_lit 536870912),
  (nat_lit 72339069604073489)), ((nat_lit 536870912), (nat_lit 4785075193516306)), ((nat_lit
  536870912), (nat_lit 562950543839746)), ((nat_lit 536870912), (nat_lit 17592203944484)),
  ((nat_lit 536870912), (nat_lit 1152939097097052674)), ((nat_lit 536870912), (nat_lit
  72075186527150114)), ((nat_lit 536870912), (nat_lit 4521192116592931)), ((nat_lit 536870912),
  (nat_lit 299067466916371)), ((nat_lit 536870912), (nat_lit 35184389992996)), ((nat_lit
  536870912), (nat_lit 1099529527844)), ((nat_lit 536870912), (nat_lit 1152922604422636034)),
  ((nat_lit 536870912), (nat_lit 72058693852733474)), ((nat_lit 536870912), (nat_lit
  4504699442176291)), ((nat_lit 536870912), (nat_lit 282574792499731)), ((nat_lit 536870912),
  (nat_lit 18691715576356)), ((nat_lit 536870912), (nat_lit 2199041159716)), ((nat_lit 536870912),
  (nat_lit 69006922275)), ((nat_lit 536870912), (nat_lit 1152921573900030465)), ((nat_lit
  536870912), (nat_lit 72057663330127905)), ((nat_lit 536870912), (nat_lit 4503668919570722)),
  ((nat_lit 536870912), (nat_lit 281544269894162)), ((nat_lit 536870912), (nat_lit
  17661192970787)), ((nat_lit 536870912), (nat_lit 1168518554147)), ((nat_lit 536870912), (nat_lit
  137995948578)), ((nat_lit 805306368), (nat_lit 1152921505197335042)), ((nat_lit 805306368),
  (nat_lit 72057594627432482)), ((nat_lit 805306368), (nat_lit 4503600216875299)), ((nat_lit
  805306368), (nat_lit 281475567198739)), ((nat_lit 805306368), (nat_lit 17592490275364)),
  ((nat_lit 805306368), (nat_lit 1099815858724)), ((nat_lit 805306368), (nat_lit 69293253155))]
/-- The rows as pairs of natural numbers. -/
def V63 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 4)], [(nat_lit 2), (nat_lit 2), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C63 : Cols := ⟨[(nat_lit 1427247692705959881057078225375548629133031422), (nat_lit
  1393796574908163945138238316969214947098622), (nat_lit
  1361129467683752646109423358419426869247), (nat_lit 1329227995783708128829860553030630399),
  (nat_lit 1298074213424781087517995981340672), (nat_lit 1267649391302409786868602241024),
  (nat_lit 1236732294058513362554191871), (nat_lit 4833340941168576779257860), (nat_lit
  1181745669222510362624)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1152921504893108190), (nat_lit
  72057594323205630), (nat_lit 4503599912648447), (nat_lit 281475262971887), (nat_lit
  17592186048512), (nat_lit 1099511631872), (nat_lit 68989026303), (nat_lit 0), (nat_lit
  286330880)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 554765788), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
