/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 62 to 62 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 62: 7 lines -/

/-- The exponents of the class 62. -/
noncomputable def A62 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114144),
  (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118208),
  (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 2162689), (nat_lit 2162704),
  (nat_lit 2162944), (nat_lit 2166784), (nat_lit 16777233), (nat_lit 16777249), (nat_lit
  16777473), (nat_lit 16777489), (nat_lit 16777729), (nat_lit 16781328), (nat_lit 16781344),
  (nat_lit 16781568), (nat_lit 16781584), (nat_lit 16781824), (nat_lit 16785424), (nat_lit
  16785664), (nat_lit 17825793), (nat_lit 17825808), (nat_lit 17825809), (nat_lit 17825824),
  (nat_lit 17826048), (nat_lit 17826049), (nat_lit 17826064), (nat_lit 17826304), (nat_lit
  17829888), (nat_lit 17829904), (nat_lit 17830144), (nat_lit 17833984), (nat_lit 18874369),
  (nat_lit 18874384), (nat_lit 18874624), (nat_lit 18878464), (nat_lit 33554449), (nat_lit
  33554689), (nat_lit 33558544), (nat_lit 33558784), (nat_lit 34603009), (nat_lit 34603024),
  (nat_lit 34603264), (nat_lit 34607104)].map (digsK 7)
/-- The exponents of the class 62 with the total power of the variables off the face, packed. -/
def tE62 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65553) (nat_lit 0) .leaf)
  (nat_lit 65569) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) (.node (.node .leaf (nat_lit
  65809) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0) .leaf)) (nat_lit 69648) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit 0) .leaf)
  (nat_lit 69904) (nat_lit 0) (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf))) (nat_lit 73744)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit
  1114113) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) (.node (.node .leaf (nat_lit 1114129)
  (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) .leaf)) (nat_lit 1114368) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) .leaf)
  (nat_lit 1114624) (nat_lit 0) (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf)))) (nat_lit
  1118224) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1118464) (nat_lit 0)
  .leaf) (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) .leaf)) (nat_lit 2166784)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777233) (nat_lit 0) .leaf) (nat_lit 16777249)
  (nat_lit 0) .leaf) (nat_lit 16777473) (nat_lit 0) (.node .leaf (nat_lit 16777489) (nat_lit 0)
  .leaf))) (nat_lit 16777729) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16781328)
  (nat_lit 0) .leaf) (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit 16781568) (nat_lit 0) (.node
  .leaf (nat_lit 16781584) (nat_lit 0) .leaf)) (nat_lit 16781824) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) .leaf) (nat_lit
  17825793) (nat_lit 0) (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf))))) (nat_lit 17825809)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 17825824) (nat_lit 0)
  .leaf) (nat_lit 17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node (.node .leaf
  (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) .leaf)) (nat_lit 17829888)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144)
  (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) (.node .leaf (nat_lit 18874369) (nat_lit 0)
  .leaf))) (nat_lit 18874384) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 18874624)
  (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit 33554449) (nat_lit 0) (.node
  (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0) .leaf))
  (nat_lit 33558784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 34603009) (nat_lit 0) .leaf)
  (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0) (.node .leaf (nat_lit
  34607104) (nat_lit 0) .leaf)))) (nat_lit 268435473) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 268435489) (nat_lit 0) .leaf) (nat_lit 268435713) (nat_lit 0) .leaf)
  (nat_lit 268435729) (nat_lit 0) (.node (.node .leaf (nat_lit 268435969) (nat_lit 0) .leaf)
  (nat_lit 268439568) (nat_lit 0) .leaf)) (nat_lit 268439584) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 268439808) (nat_lit 0) .leaf) (nat_lit 268439824) (nat_lit 0) .leaf) (nat_lit
  268440064) (nat_lit 0) (.node .leaf (nat_lit 268443664) (nat_lit 0) .leaf))) (nat_lit 268443904)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 268500993) (nat_lit 0) .leaf) (nat_lit
  268501008) (nat_lit 0) .leaf) (nat_lit 268501009) (nat_lit 0) (.node .leaf (nat_lit 268501024)
  (nat_lit 0) .leaf)) (nat_lit 268501248) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  268501249) (nat_lit 0) .leaf) (nat_lit 268501264) (nat_lit 0) .leaf) (nat_lit 268501504)
  (nat_lit 0) (.node .leaf (nat_lit 268505088) (nat_lit 0) .leaf)))))) (nat_lit 268505104)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 268505344) (nat_lit
  0) .leaf) (nat_lit 268509184) (nat_lit 0) .leaf) (nat_lit 269484033) (nat_lit 0) (.node (.node
  .leaf (nat_lit 269484048) (nat_lit 0) .leaf) (nat_lit 269484049) (nat_lit 0) .leaf)) (nat_lit
  269484064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 269484288) (nat_lit 0) .leaf)
  (nat_lit 269484289) (nat_lit 0) .leaf) (nat_lit 269484304) (nat_lit 0) (.node .leaf (nat_lit
  269484544) (nat_lit 0) .leaf))) (nat_lit 269488128) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 269488144) (nat_lit 0) .leaf) (nat_lit 269488384) (nat_lit 0) .leaf) (nat_lit
  269492224) (nat_lit 0) (.node (.node .leaf (nat_lit 269549568) (nat_lit 0) .leaf) (nat_lit
  269549569) (nat_lit 0) .leaf)) (nat_lit 269549584) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 269549824) (nat_lit 0) .leaf) (nat_lit 269553664) (nat_lit 0) .leaf) (nat_lit
  270532609) (nat_lit 0) (.node .leaf (nat_lit 270532624) (nat_lit 0) .leaf)))) (nat_lit
  270532864) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 270536704) (nat_lit 0)
  .leaf) (nat_lit 270598144) (nat_lit 0) .leaf) (nat_lit 285212673) (nat_lit 0) (.node (.node
  .leaf (nat_lit 285212688) (nat_lit 0) .leaf) (nat_lit 285212689) (nat_lit 0) .leaf)) (nat_lit
  285212704) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 285212928) (nat_lit 0) .leaf)
  (nat_lit 285212929) (nat_lit 0) .leaf) (nat_lit 285212944) (nat_lit 0) (.node .leaf (nat_lit
  285213184) (nat_lit 0) .leaf))) (nat_lit 285216768) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 285216784) (nat_lit 0) .leaf) (nat_lit 285217024) (nat_lit 0) .leaf) (nat_lit
  285220864) (nat_lit 0) (.node .leaf (nat_lit 286261248) (nat_lit 0) .leaf)) (nat_lit 286261249)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 286261264) (nat_lit 0) .leaf) (nat_lit
  286261504) (nat_lit 0) .leaf) (nat_lit 286265344) (nat_lit 0) (.node .leaf (nat_lit 287309824)
  (nat_lit 0) .leaf))))) (nat_lit 301989889) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 301989904) (nat_lit 0) .leaf) (nat_lit 301990144) (nat_lit 0) .leaf) (nat_lit
  301993984) (nat_lit 0) (.node (.node .leaf (nat_lit 303038464) (nat_lit 0) .leaf) (nat_lit
  536870913) (nat_lit 0) .leaf)) (nat_lit 536870928) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 536870929) (nat_lit 0) .leaf) (nat_lit 536870944) (nat_lit 0) .leaf) (nat_lit
  536871168) (nat_lit 0) (.node .leaf (nat_lit 536871169) (nat_lit 0) .leaf))) (nat_lit 536871184)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 536871424) (nat_lit 0) .leaf) (nat_lit
  536875008) (nat_lit 0) .leaf) (nat_lit 536875024) (nat_lit 0) (.node (.node .leaf (nat_lit
  536875264) (nat_lit 0) .leaf) (nat_lit 536879104) (nat_lit 0) .leaf)) (nat_lit 536936448)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 536936449) (nat_lit 0) .leaf) (nat_lit
  536936464) (nat_lit 0) .leaf) (nat_lit 536936704) (nat_lit 0) (.node .leaf (nat_lit 536940544)
  (nat_lit 0) .leaf)))) (nat_lit 537919488) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 537919489) (nat_lit 0) .leaf) (nat_lit 537919504) (nat_lit 0) .leaf) (nat_lit
  537919744) (nat_lit 0) (.node (.node .leaf (nat_lit 537923584) (nat_lit 0) .leaf) (nat_lit
  537985024) (nat_lit 0) .leaf)) (nat_lit 538968064) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 553648128) (nat_lit 0) .leaf) (nat_lit 553648129) (nat_lit 0) .leaf) (nat_lit
  553648144) (nat_lit 0) (.node .leaf (nat_lit 553648384) (nat_lit 0) .leaf))) (nat_lit 553652224)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 554696704) (nat_lit 0) .leaf) (nat_lit
  570425344) (nat_lit 0) .leaf) (nat_lit 805306369) (nat_lit 0) (.node .leaf (nat_lit 805306384)
  (nat_lit 0) .leaf)) (nat_lit 805306624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  805310464) (nat_lit 0) .leaf) (nat_lit 805371904) (nat_lit 0) .leaf) (nat_lit 806354944)
  (nat_lit 0) (.node .leaf (nat_lit 822083584) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E62 : List (List ℕ) := (keysK tE62).map (digsK 8)
/-- The rows of the class 62, with the losses. -/
def U62 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 0, 2], [0, 0, 0, 0, -2, 0, -1, 2], [0, 0, 0, 0,
  1, 0, 1, -1, 1], [0, 1, 1,
  0, 0, 1, 0, -1, 1], [1, 0, 0, 1, 0, 1, 0, -1, 1], [1, 1, 1, 1, 0, 0, 0, -1, 1], [1, 1, 1, 1, 0,
  1, 0, -2, 1], [-1, -1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0,
  0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0,
  0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 62. -/
def S62 : List (List ℤ × List (List ℤ)) := [([-2, 0, 0, -1, 0, 0, 0, 2], [[0, 0, 0, 2, 0, 0, 0,
  1], [0, 0, 0, 2, 0, 0, 2, 1], [0, 0, 0, 2,
  0, 2, 0, 1], [0, 0, 0, 2, 2, 0, 0, 1], [0, 0, 2, 2, 0, 0, 0, 1], [0, 2, 0, 2, 0, 0, 0, 1], [1,
  0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 0, 3, 0, 1], [1, 0, 0, 0, 3, 0, 0,
  1], [1, 0, 3, 0, 0, 0, 0, 1], [1, 3, 0, 0, 0, 0, 0, 1]]), ([1, 0, 0, 1, 0, 1, 0, -1, 1], [[0, 0,
  0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 0, 3, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 3, 1], [0, 0, 0, 1, 3, 0, 0, 1], [0, 0, 3, 0, 0, 1, 0, 1], [0, 0, 3, 1, 0, 0,
  0, 1], [0, 3, 0, 0, 0, 1, 0, 1], [0, 3, 0, 1, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 0, 0, -1, 1], [[0,
  0, 0, 1, 0, 3, 0, 1], [0, 0, 1, 0, 0, 1, 0, 1], [0, 0, 1, 0, 0, 1, 2, 1], [0, 0, 1, 0, 0, 3, 0,
  1], [0, 0, 1, 0, 2, 1, 0, 1], [0, 1, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 1, 2, 1], [0, 1, 0, 0,
  0, 3, 0, 1], [0, 1, 0, 0, 2, 1, 0, 1]]), ([1, 1, 1, 1, 0, 1, 0, -2, 1], [[0, 0, 0, 1, 0, 1, 0,
  1], [0, 0, 0, 1, 0, 1, 2, 1], [0, 0, 0, 1, 2, 1, 0, 1], [0, 0, 1, 1, 0, 0, 0, 1], [0, 0, 1, 1,
  0, 0, 2, 1], [0, 0, 1, 1, 2, 0, 0, 1], [0, 1, 0, 1, 0, 0, 0, 1], [0, 1, 0, 1, 0, 0, 2, 1], [0,
  1, 0, 1, 2, 0, 0, 1], [1, 0, 0, 0, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 2, 1, 0,
  1], [1, 0, 1, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 0, 2, 1], [1, 0, 1, 0, 2, 0, 0, 1], [1, 1, 0, 0,
  0, 0, 0, 1], [1, 1, 0, 0, 0, 0, 2, 1], [1, 1, 0, 0, 2, 0, 0, 1]]), ([0, 1, 1, 0, 0, 1, 0, -1,
  1], [[0, 0, 0, 2, 0, 1, 0, 1], [0, 0, 0, 2, 0, 1, 1, 1], [0, 0, 0, 2, 1, 1, 0, 1], [0, 0, 1, 2,
  0, 0, 0, 1], [0, 0, 1, 2, 0, 0, 1, 1], [0, 0, 1, 2, 1, 0, 0, 1], [0, 1, 0, 2, 0, 0, 0, 1], [0,
  1, 0, 2, 0, 0, 1, 1], [0, 1, 0, 2, 1, 0, 0, 1]]), ([0, 0, 0, 0, -2, 0, -1, 2], [[0, 0, 0, 1, 1,
  1, 0, 1], [0, 0, 0, 1, 1, 2, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 1, 0, 1, 2, 0, 1], [0, 0,
  1, 1, 1, 0, 0, 1], [0, 0, 2, 0, 1, 1, 0, 1], [0, 0, 2, 1, 1, 0, 0, 1], [0, 1, 0, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 2, 0, 1], [0, 1, 0, 1, 1, 0, 0, 1], [0, 2, 0, 0, 1, 1, 0, 1], [0, 2, 0, 1, 1, 0,
  0, 1], [1, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 0, 1, 2, 0, 1], [1, 0, 1, 0, 1, 0, 0, 1], [1, 0, 2,
  0, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 0, 1], [1, 2, 0, 0, 1, 0, 0, 1]]), ([0, 0, 0, 0, 1, 0, 1, -1,
  1], [[0, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 1, 0, 2, 1, 1], [0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0,
  0, 2, 1, 1], [0, 0, 1, 1, 0, 0, 1, 1], [0, 0, 2, 0, 0, 1, 1, 1], [0, 0, 2, 1, 0, 0, 1, 1], [0,
  1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 0, 0, 2, 1, 1], [0, 1, 0, 1, 0, 0, 1, 1], [0, 2, 0, 0, 0, 1, 1,
  1], [0, 2, 0, 1, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1, 1, 1], [1, 0, 0, 0, 0, 2, 1, 1], [1, 0, 1, 0,
  0, 0, 1, 1], [1, 0, 2, 0, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 1, 1], [1, 2, 0, 0, 0, 0, 1, 1]])]
theorem ok62 : FacetFamily.Ok 7 (A62.map fun a => (a, 1)) U62 ![21, 35, 35, 33, 28, 44, 44] 64 4
  S62 :=
  by decide +kernel
/-- The facet family of the class 62. -/
noncomputable def F62 : FacetFamily 7 := FacetFamily.ofCheck (A62.map fun a => (a, 1)) U62 _ _ 4
  S62 ok62
/-- The packed raises of the exponents. -/
def As62 : List ℕ := [(nat_lit 4785143324606464), (nat_lit 5066618319147008), (nat_lit
  4521260533940224), (nat_lit
  4802735528480768), (nat_lit 4538852737814528), (nat_lit 282643208863745), (nat_lit
  564118203404289), (nat_lit 18760418197505), (nat_lit 300235412738049), (nat_lit 36352622071809),
  (nat_lit 283742738382848), (nat_lit 19859947716608), (nat_lit 4503672641880064), (nat_lit
  281547991158786), (nat_lit 4785147636420608), (nat_lit 563022985699330), (nat_lit
  17665200492546), (nat_lit 4521264845754368), (nat_lit 299140195033090), (nat_lit
  35257404366850), (nat_lit 1172526137345), (nat_lit 282647520677889), (nat_lit 18764730011649),
  (nat_lit 2272055656448), (nat_lit 4503676953694208), (nat_lit 281552302972930), (nat_lit
  17669512306690), (nat_lit 1176837951489), (nat_lit 76842668643057680), (nat_lit
  77124143637598224), (nat_lit 76578785852391440), (nat_lit 76860260846931984), (nat_lit
  76596378056265744), (nat_lit 72340168527314961), (nat_lit 72621643521855505), (nat_lit
  72076285736648721), (nat_lit 72357760731189265), (nat_lit 72093877940523025), (nat_lit
  72341268056834064), (nat_lit 72077385266167824), (nat_lit 76561197960331280), (nat_lit
  72339073309610002), (nat_lit 76842672954871824), (nat_lit 72620548304150546), (nat_lit
  72075190518943762), (nat_lit 76578790164205584), (nat_lit 72356665513484306), (nat_lit
  72092782722818066), (nat_lit 72058697844588561), (nat_lit 72340172839129105), (nat_lit
  72076290048462865), (nat_lit 72059797374107664), (nat_lit 76561202272145424), (nat_lit
  72339077621424146), (nat_lit 72075194830757906), (nat_lit 72058702156402705), (nat_lit
  148900262680985856), (nat_lit 148636379890319616), (nat_lit 144397762565243137), (nat_lit
  144133879774576897), (nat_lit 148618791998259456), (nat_lit 144396667347538178), (nat_lit
  144132784556871938), (nat_lit 144116291882516737)]
/-- The packed raises of all exponents. -/
def Es62 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4785143324606464)), ((nat_lit 0), (nat_lit
  5066618319147008)), ((nat_lit
  0), (nat_lit 4521260533940224)), ((nat_lit 0), (nat_lit 4802735528480768)), ((nat_lit 0),
  (nat_lit 4538852737814528)), ((nat_lit 0), (nat_lit 282643208863745)), ((nat_lit 0), (nat_lit
  564118203404289)), ((nat_lit 0), (nat_lit 18760418197505)), ((nat_lit 0), (nat_lit
  300235412738049)), ((nat_lit 0), (nat_lit 36352622071809)), ((nat_lit 0), (nat_lit
  283742738382848)), ((nat_lit 0), (nat_lit 19859947716608)), ((nat_lit 0), (nat_lit
  4503672641880064)), ((nat_lit 0), (nat_lit 281547991158786)), ((nat_lit 0), (nat_lit
  4785147636420608)), ((nat_lit 0), (nat_lit 563022985699330)), ((nat_lit 0), (nat_lit
  17665200492546)), ((nat_lit 0), (nat_lit 4521264845754368)), ((nat_lit 0), (nat_lit
  299140195033090)), ((nat_lit 0), (nat_lit 35257404366850)), ((nat_lit 0), (nat_lit
  1172526137345)), ((nat_lit 0), (nat_lit 282647520677889)), ((nat_lit 0), (nat_lit
  18764730011649)), ((nat_lit 0), (nat_lit 2272055656448)), ((nat_lit 0), (nat_lit
  4503676953694208)), ((nat_lit 0), (nat_lit 281552302972930)), ((nat_lit 0), (nat_lit
  17669512306690)), ((nat_lit 0), (nat_lit 1176837951489)), ((nat_lit 0), (nat_lit
  76842668643057680)), ((nat_lit 0), (nat_lit 77124143637598224)), ((nat_lit 0), (nat_lit
  76578785852391440)), ((nat_lit 0), (nat_lit 76860260846931984)), ((nat_lit 0), (nat_lit
  76596378056265744)), ((nat_lit 0), (nat_lit 72340168527314961)), ((nat_lit 0), (nat_lit
  72621643521855505)), ((nat_lit 0), (nat_lit 72076285736648721)), ((nat_lit 0), (nat_lit
  72357760731189265)), ((nat_lit 0), (nat_lit 72093877940523025)), ((nat_lit 0), (nat_lit
  72341268056834064)), ((nat_lit 0), (nat_lit 72077385266167824)), ((nat_lit 0), (nat_lit
  76561197960331280)), ((nat_lit 0), (nat_lit 72339073309610002)), ((nat_lit 0), (nat_lit
  76842672954871824)), ((nat_lit 0), (nat_lit 72620548304150546)), ((nat_lit 0), (nat_lit
  72075190518943762)), ((nat_lit 0), (nat_lit 76578790164205584)), ((nat_lit 0), (nat_lit
  72356665513484306)), ((nat_lit 0), (nat_lit 72092782722818066)), ((nat_lit 0), (nat_lit
  72058697844588561)), ((nat_lit 0), (nat_lit 72340172839129105)), ((nat_lit 0), (nat_lit
  72076290048462865)), ((nat_lit 0), (nat_lit 72059797374107664)), ((nat_lit 0), (nat_lit
  76561202272145424)), ((nat_lit 0), (nat_lit 72339077621424146)), ((nat_lit 0), (nat_lit
  72075194830757906)), ((nat_lit 0), (nat_lit 72058702156402705)), ((nat_lit 0), (nat_lit
  148900262680985856)), ((nat_lit 0), (nat_lit 148636379890319616)), ((nat_lit 0), (nat_lit
  144397762565243137)), ((nat_lit 0), (nat_lit 144133879774576897)), ((nat_lit 0), (nat_lit
  148618791998259456)), ((nat_lit 0), (nat_lit 144396667347538178)), ((nat_lit 0), (nat_lit
  144132784556871938)), ((nat_lit 0), (nat_lit 144116291882516737)), ((nat_lit 268435456),
  (nat_lit 4785074623025184)), ((nat_lit 268435456), (nat_lit 5066549617565728)), ((nat_lit
  268435456), (nat_lit 4521191832358944)), ((nat_lit 268435456), (nat_lit 4802666826899488)),
  ((nat_lit 268435456), (nat_lit 4538784036233248)), ((nat_lit 268435456), (nat_lit
  282574507282465)), ((nat_lit 268435456), (nat_lit 564049501823009)), ((nat_lit 268435456),
  (nat_lit 18691716616225)), ((nat_lit 268435456), (nat_lit 300166711156769)), ((nat_lit
  268435456), (nat_lit 36283920490529)), ((nat_lit 268435456), (nat_lit 283674036801568)),
  ((nat_lit 268435456), (nat_lit 19791246135328)), ((nat_lit 268435456), (nat_lit
  4503668347961600)), ((nat_lit 268435456), (nat_lit 281543697240322)), ((nat_lit 268435456),
  (nat_lit 4785143342502144)), ((nat_lit 268435456), (nat_lit 563018691780866)), ((nat_lit
  268435456), (nat_lit 17660906574082)), ((nat_lit 268435456), (nat_lit 4521260551835904)),
  ((nat_lit 268435456), (nat_lit 299135901114626)), ((nat_lit 268435456), (nat_lit
  35253110448386)), ((nat_lit 268435456), (nat_lit 1168232218881)), ((nat_lit 268435456), (nat_lit
  282643226759425)), ((nat_lit 268435456), (nat_lit 18760436093185)), ((nat_lit 268435456),
  (nat_lit 2267761737984)), ((nat_lit 268435456), (nat_lit 4503603940298784)), ((nat_lit
  268435456), (nat_lit 281479289577506)), ((nat_lit 268435456), (nat_lit 4785078934839328)),
  ((nat_lit 268435456), (nat_lit 562954284118050)), ((nat_lit 268435456), (nat_lit
  17596498911266)), ((nat_lit 268435456), (nat_lit 4521196144173088)), ((nat_lit 268435456),
  (nat_lit 299071493451810)), ((nat_lit 268435456), (nat_lit 35188702785570)), ((nat_lit
  268435456), (nat_lit 1103824556065)), ((nat_lit 268435456), (nat_lit 282578819096609)),
  ((nat_lit 268435456), (nat_lit 18696028430369)), ((nat_lit 268435456), (nat_lit 2203354075168)),
  ((nat_lit 268435456), (nat_lit 73014513922)), ((nat_lit 268435456), (nat_lit 4503672659775744)),
  ((nat_lit 268435456), (nat_lit 281548009054466)), ((nat_lit 268435456), (nat_lit
  17665218388226)), ((nat_lit 268435456), (nat_lit 1172544033025)), ((nat_lit 268435456), (nat_lit
  4503608252112928)), ((nat_lit 268435456), (nat_lit 281483601391650)), ((nat_lit 268435456),
  (nat_lit 17600810725410)), ((nat_lit 268435456), (nat_lit 1108136370209)), ((nat_lit 268435456),
  (nat_lit 77326328066)), ((nat_lit 268435456), (nat_lit 76561193666412816)), ((nat_lit
  268435456), (nat_lit 72339069015691538)), ((nat_lit 268435456), (nat_lit 76842668660953360)),
  ((nat_lit 268435456), (nat_lit 72620544010232082)), ((nat_lit 268435456), (nat_lit
  72075186225025298)), ((nat_lit 268435456), (nat_lit 76578785870287120)), ((nat_lit 268435456),
  (nat_lit 72356661219565842)), ((nat_lit 268435456), (nat_lit 72092778428899602)), ((nat_lit
  268435456), (nat_lit 72058693550670097)), ((nat_lit 268435456), (nat_lit 72340168545210641)),
  ((nat_lit 268435456), (nat_lit 72076285754544401)), ((nat_lit 268435456), (nat_lit
  72059793080189200)), ((nat_lit 268435456), (nat_lit 72057598332965138)), ((nat_lit 268435456),
  (nat_lit 76561197978226960)), ((nat_lit 268435456), (nat_lit 72339073327505682)), ((nat_lit
  268435456), (nat_lit 72075190536839442)), ((nat_lit 268435456), (nat_lit 72058697862484241)),
  ((nat_lit 268435456), (nat_lit 72057602644779282)), ((nat_lit 268435456), (nat_lit
  148618787704340992)), ((nat_lit 268435456), (nat_lit 144396663053619714)), ((nat_lit 268435456),
  (nat_lit 144132780262953474)), ((nat_lit 268435456), (nat_lit 144116287588598273)), ((nat_lit
  268435456), (nat_lit 144115192370893314)), ((nat_lit 536870912), (nat_lit 4503599646380320)),
  ((nat_lit 536870912), (nat_lit 281474995659042)), ((nat_lit 536870912), (nat_lit
  4785074640920864)), ((nat_lit 536870912), (nat_lit 562949990199586)), ((nat_lit 536870912),
  (nat_lit 17592204992802)), ((nat_lit 536870912), (nat_lit 4521191850254624)), ((nat_lit
  536870912), (nat_lit 299067199533346)), ((nat_lit 536870912), (nat_lit 35184408867106)),
  ((nat_lit 536870912), (nat_lit 1099530637601)), ((nat_lit 536870912), (nat_lit
  282574525178145)), ((nat_lit 536870912), (nat_lit 18691734511905)), ((nat_lit 536870912),
  (nat_lit 2199060156704)), ((nat_lit 536870912), (nat_lit 68720595458)), ((nat_lit 536870912),
  (nat_lit 4503668365857280)), ((nat_lit 536870912), (nat_lit 281543715136002)), ((nat_lit
  536870912), (nat_lit 17660924469762)), ((nat_lit 536870912), (nat_lit 1168250114561)), ((nat_lit
  536870912), (nat_lit 4312932642)), ((nat_lit 536870912), (nat_lit 4503603958194464)), ((nat_lit
  536870912), (nat_lit 281479307473186)), ((nat_lit 536870912), (nat_lit 17596516806946)),
  ((nat_lit 536870912), (nat_lit 1103842451745)), ((nat_lit 536870912), (nat_lit 73032409602)),
  ((nat_lit 536870912), (nat_lit 8624746786)), ((nat_lit 536870912), (nat_lit 72057594039046674)),
  ((nat_lit 536870912), (nat_lit 76561193684308496)), ((nat_lit 536870912), (nat_lit
  72339069033587218)), ((nat_lit 536870912), (nat_lit 72075186242920978)), ((nat_lit 536870912),
  (nat_lit 72058693568565777)), ((nat_lit 536870912), (nat_lit 72057598350860818)), ((nat_lit
  536870912), (nat_lit 144115188076974850)), ((nat_lit 805306368), (nat_lit 4503599664276000)),
  ((nat_lit 805306368), (nat_lit 281475013554722)), ((nat_lit 805306368), (nat_lit
  17592222888482)), ((nat_lit 805306368), (nat_lit 1099548533281)), ((nat_lit 805306368), (nat_lit
  68738491138)), ((nat_lit 805306368), (nat_lit 4330828322)), ((nat_lit 805306368), (nat_lit
  72057594056942354))]
/-- The packed raises of the exponents of numerators. -/
def Et62 : List (ℕ × ℕ) := [((nat_lit 268435456), (nat_lit 4785074623025184)), ((nat_lit
  268435456), (nat_lit
  5066549617565728)), ((nat_lit 268435456), (nat_lit 4521191832358944)), ((nat_lit 268435456),
  (nat_lit 4802666826899488)), ((nat_lit 268435456), (nat_lit 4538784036233248)), ((nat_lit
  268435456), (nat_lit 282574507282465)), ((nat_lit 268435456), (nat_lit 564049501823009)),
  ((nat_lit 268435456), (nat_lit 18691716616225)), ((nat_lit 268435456), (nat_lit
  300166711156769)), ((nat_lit 268435456), (nat_lit 36283920490529)), ((nat_lit 268435456),
  (nat_lit 283674036801568)), ((nat_lit 268435456), (nat_lit 19791246135328)), ((nat_lit
  268435456), (nat_lit 4503668347961600)), ((nat_lit 268435456), (nat_lit 281543697240322)),
  ((nat_lit 268435456), (nat_lit 4785143342502144)), ((nat_lit 268435456), (nat_lit
  563018691780866)), ((nat_lit 268435456), (nat_lit 17660906574082)), ((nat_lit 268435456),
  (nat_lit 4521260551835904)), ((nat_lit 268435456), (nat_lit 299135901114626)), ((nat_lit
  268435456), (nat_lit 35253110448386)), ((nat_lit 268435456), (nat_lit 1168232218881)), ((nat_lit
  268435456), (nat_lit 282643226759425)), ((nat_lit 268435456), (nat_lit 18760436093185)),
  ((nat_lit 268435456), (nat_lit 2267761737984)), ((nat_lit 268435456), (nat_lit
  4503603940298784)), ((nat_lit 268435456), (nat_lit 281479289577506)), ((nat_lit 268435456),
  (nat_lit 4785078934839328)), ((nat_lit 268435456), (nat_lit 562954284118050)), ((nat_lit
  268435456), (nat_lit 17596498911266)), ((nat_lit 268435456), (nat_lit 4521196144173088)),
  ((nat_lit 268435456), (nat_lit 299071493451810)), ((nat_lit 268435456), (nat_lit
  35188702785570)), ((nat_lit 268435456), (nat_lit 1103824556065)), ((nat_lit 268435456), (nat_lit
  282578819096609)), ((nat_lit 268435456), (nat_lit 18696028430369)), ((nat_lit 268435456),
  (nat_lit 2203354075168)), ((nat_lit 268435456), (nat_lit 73014513922)), ((nat_lit 268435456),
  (nat_lit 4503672659775744)), ((nat_lit 268435456), (nat_lit 281548009054466)), ((nat_lit
  268435456), (nat_lit 17665218388226)), ((nat_lit 268435456), (nat_lit 1172544033025)), ((nat_lit
  268435456), (nat_lit 4503608252112928)), ((nat_lit 268435456), (nat_lit 281483601391650)),
  ((nat_lit 268435456), (nat_lit 17600810725410)), ((nat_lit 268435456), (nat_lit 1108136370209)),
  ((nat_lit 268435456), (nat_lit 77326328066)), ((nat_lit 268435456), (nat_lit
  76561193666412816)), ((nat_lit 268435456), (nat_lit 72339069015691538)), ((nat_lit 268435456),
  (nat_lit 76842668660953360)), ((nat_lit 268435456), (nat_lit 72620544010232082)), ((nat_lit
  268435456), (nat_lit 72075186225025298)), ((nat_lit 268435456), (nat_lit 76578785870287120)),
  ((nat_lit 268435456), (nat_lit 72356661219565842)), ((nat_lit 268435456), (nat_lit
  72092778428899602)), ((nat_lit 268435456), (nat_lit 72058693550670097)), ((nat_lit 268435456),
  (nat_lit 72340168545210641)), ((nat_lit 268435456), (nat_lit 72076285754544401)), ((nat_lit
  268435456), (nat_lit 72059793080189200)), ((nat_lit 268435456), (nat_lit 72057598332965138)),
  ((nat_lit 268435456), (nat_lit 76561197978226960)), ((nat_lit 268435456), (nat_lit
  72339073327505682)), ((nat_lit 268435456), (nat_lit 72075190536839442)), ((nat_lit 268435456),
  (nat_lit 72058697862484241)), ((nat_lit 268435456), (nat_lit 72057602644779282)), ((nat_lit
  268435456), (nat_lit 148618787704340992)), ((nat_lit 268435456), (nat_lit 144396663053619714)),
  ((nat_lit 268435456), (nat_lit 144132780262953474)), ((nat_lit 268435456), (nat_lit
  144116287588598273)), ((nat_lit 268435456), (nat_lit 144115192370893314)), ((nat_lit 536870912),
  (nat_lit 4503599646380320)), ((nat_lit 536870912), (nat_lit 281474995659042)), ((nat_lit
  536870912), (nat_lit 4785074640920864)), ((nat_lit 536870912), (nat_lit 562949990199586)),
  ((nat_lit 536870912), (nat_lit 17592204992802)), ((nat_lit 536870912), (nat_lit
  4521191850254624)), ((nat_lit 536870912), (nat_lit 299067199533346)), ((nat_lit 536870912),
  (nat_lit 35184408867106)), ((nat_lit 536870912), (nat_lit 1099530637601)), ((nat_lit 536870912),
  (nat_lit 282574525178145)), ((nat_lit 536870912), (nat_lit 18691734511905)), ((nat_lit
  536870912), (nat_lit 2199060156704)), ((nat_lit 536870912), (nat_lit 68720595458)), ((nat_lit
  536870912), (nat_lit 4503668365857280)), ((nat_lit 536870912), (nat_lit 281543715136002)),
  ((nat_lit 536870912), (nat_lit 17660924469762)), ((nat_lit 536870912), (nat_lit 1168250114561)),
  ((nat_lit 536870912), (nat_lit 4312932642)), ((nat_lit 536870912), (nat_lit 4503603958194464)),
  ((nat_lit 536870912), (nat_lit 281479307473186)), ((nat_lit 536870912), (nat_lit
  17596516806946)), ((nat_lit 536870912), (nat_lit 1103842451745)), ((nat_lit 536870912), (nat_lit
  73032409602)), ((nat_lit 536870912), (nat_lit 8624746786)), ((nat_lit 536870912), (nat_lit
  72057594039046674)), ((nat_lit 536870912), (nat_lit 76561193684308496)), ((nat_lit 536870912),
  (nat_lit 72339069033587218)), ((nat_lit 536870912), (nat_lit 72075186242920978)), ((nat_lit
  536870912), (nat_lit 72058693568565777)), ((nat_lit 536870912), (nat_lit 72057598350860818)),
  ((nat_lit 536870912), (nat_lit 144115188076974850)), ((nat_lit 805306368), (nat_lit
  4503599664276000)), ((nat_lit 805306368), (nat_lit 281475013554722)), ((nat_lit 805306368),
  (nat_lit 17592222888482)), ((nat_lit 805306368), (nat_lit 1099548533281)), ((nat_lit 805306368),
  (nat_lit 68738491138)), ((nat_lit 805306368), (nat_lit 4330828322)), ((nat_lit 805306368),
  (nat_lit 72057594056942354))]
/-- The rows as pairs of natural numbers. -/
def V62 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 1), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C62 : Cols := ⟨[(nat_lit 1361129467683753852674060857513686859774), (nat_lit
  1329227995784914693466233748456472576), (nat_lit 1298074214632527469559312258433024), (nat_lit
  1267650599048791829283317219327), (nat_lit 1237938858693759557488867328), (nat_lit
  1207746380916516955619328), (nat_lit 1393796574908163946344801800419805183867904), (nat_lit
  4720059512859938260994), (nat_lit 1154048505100107776)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  4503599645261822), (nat_lit 281474994540544), (nat_lit 17592203874304), (nat_lit 1099529519103),
  (nat_lit 68719476960), (nat_lit 4311814144), (nat_lit 72057594037928176), (nat_lit 0), (nat_lit
  17895680)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 34672862), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
