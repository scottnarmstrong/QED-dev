/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 21 to 22 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-! ### The class 21: 6 lines -/

/-- The exponents of the class 21. -/
noncomputable def A21 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit
  1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit
  1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit 1056769), (nat_lit 1056784), (nat_lit
  1057024), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit
  1114144), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1122304), (nat_lit
  2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2101504), (nat_lit
  2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 21 with the total power of the variables off the face, packed. -/
def tE21 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69634) (nat_lit 0) (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf))) (nat_lit
  69649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888)
  (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)) (nat_lit 69904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0) (.node .leaf
  (nat_lit 73984) (nat_lit 0) .leaf)))) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) (.node .leaf (nat_lit
  1048849) (nat_lit 0) .leaf)) (nat_lit 1048864) (nat_lit 0) (.node (.node .leaf (nat_lit 1052673)
  (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit 0) (.node .leaf (nat_lit 1052688) (nat_lit 0)
  .leaf))) (nat_lit 1052689) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052704) (nat_lit 0)
  .leaf) (nat_lit 1052928) (nat_lit 0) (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf)) (nat_lit
  1052944) (nat_lit 0) (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784)
  (nat_lit 0) (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf))))) (nat_lit 1114113) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit
  1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit 0) (.node .leaf (nat_lit 1114144)
  (nat_lit 0) .leaf)) (nat_lit 1118208) (nat_lit 0) (.node (.node .leaf (nat_lit 1118209) (nat_lit
  0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf)))
  (nat_lit 2097409) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf)
  (nat_lit 2101249) (nat_lit 0) (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit
  2101504) (nat_lit 0) (.node (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704)
  (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf)))) (nat_lit 16777473) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 16777474) (nat_lit 0) .leaf) (nat_lit 16777488)
  (nat_lit 0) (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf)) (nat_lit 16777504) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16781313) (nat_lit 0) .leaf) (nat_lit 16781314) (nat_lit 0) (.node
  .leaf (nat_lit 16781328) (nat_lit 0) .leaf))) (nat_lit 16781329) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit 16781568) (nat_lit 0) (.node .leaf
  (nat_lit 16781569) (nat_lit 0) .leaf)) (nat_lit 16781584) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16785409) (nat_lit 0) .leaf) (nat_lit 16785424) (nat_lit 0) (.node .leaf (nat_lit
  16785664) (nat_lit 0) .leaf)))))) (nat_lit 16842753) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16842754) (nat_lit 0) .leaf) (nat_lit 16842768) (nat_lit 0)
  .leaf) (nat_lit 16842769) (nat_lit 0) (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf))
  (nat_lit 16843008) (nat_lit 0) (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)
  (nat_lit 16846848) (nat_lit 0) (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf))) (nat_lit
  16846864) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf) (nat_lit
  17825793) (nat_lit 0) (.node .leaf (nat_lit 17825794) (nat_lit 0) .leaf)) (nat_lit 17825808)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17825809) (nat_lit 0) .leaf) (nat_lit 17825824)
  (nat_lit 0) (.node .leaf (nat_lit 17826048) (nat_lit 0) .leaf)))) (nat_lit 17826049) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17829888)
  (nat_lit 0) (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf)) (nat_lit 17829904) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) (.node
  .leaf (nat_lit 17891328) (nat_lit 0) .leaf))) (nat_lit 17891329) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) (.node .leaf
  (nat_lit 18874369) (nat_lit 0) .leaf)) (nat_lit 18874384) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node .leaf (nat_lit
  18939904) (nat_lit 0) .leaf))))) (nat_lit 33554433) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 33554434) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) (.node .leaf
  (nat_lit 33554449) (nat_lit 0) .leaf)) (nat_lit 33554464) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node .leaf (nat_lit
  33554704) (nat_lit 0) .leaf))) (nat_lit 33558528) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33558529) (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0) (.node .leaf (nat_lit
  33558784) (nat_lit 0) .leaf)) (nat_lit 33562624) (nat_lit 0) (.node (.node .leaf (nat_lit
  33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node .leaf (nat_lit 33619984)
  (nat_lit 0) .leaf)))) (nat_lit 33624064) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  34603008) (nat_lit 0) .leaf) (nat_lit 34603009) (nat_lit 0) (.node .leaf (nat_lit 34603024)
  (nat_lit 0) .leaf)) (nat_lit 34603264) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104)
  (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0)
  .leaf))) (nat_lit 50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit
  0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf))
  (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf)
  (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E21 : List (List ℕ) := (keysK tE21).map (digsK 7)
/-- The rows of the class 21, with the losses. -/
def U21 : List (List ℤ) := [[0, 0, -2, 0, -2, -1, 4], [0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0,
  1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1,
  1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0,
  0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 21. -/
def S21 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 1], [0,
  0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 3, 0, 1],
  [0, 0, 1, 3, 0, 0, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 1, 0, 0, 0, 1]]), ([0, 0, 1, 1, 1, 0, -1,
  1], [[0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 3, 1],
  [0, 3, 0, 0, 1, 0, 1], [0, 3, 0, 1, 0, 0, 1], [3, 0, 0, 0, 1, 0, 1], [3, 0, 0, 1, 0, 0, 1]]),
  ([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 3, 1, 0, 1], [0, 0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 2, 1],
  [0, 0, 1, 2, 1, 0, 1], [0, 2, 1, 0, 1, 0, 1], [2, 0, 1, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 1, 0, 0, 1, 1], [0, 0, 1, 2, 0, 1, 1],
  [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 0, 1, 1]]),
  ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1], [0, 2, 0, 0, 1, 1,
  1], [0, 2, 0, 1, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 0, 1, 1, 0, 1]]), ([1, 1, 1, 0, 1, 0,
  -1, 1], [[0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 0, 1, 0, 1,
  1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 2, 0, 1, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1,
  1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 2, 1, 0,
  1]]), ([0, 0, -2, 0, -2, -1, 4], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 1, 0, 0,
  2, 1], [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 0, 1, 2, 8, 3], [0, 1, 1, 0, 0, 2,
  1], [0, 1, 2, 1, 0, 8, 3], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 2, 8, 3], [1, 0, 1, 0, 0, 2, 1],
  [1, 0, 2, 1, 0, 8, 3]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 0, 1,
  1], [0, 0, 1, 1, 1, 0, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 1, 1, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2,
  1], [[0, 0, 1, 1, 2, 2, 2], [0, 0, 2, 1, 1, 2, 2], [0, 1, 1, 0, 2, 2, 2], [0, 1, 2, 0, 1, 2, 2],
  [1, 0, 1, 0, 2, 2, 2], [1, 0, 2, 0, 1, 2, 2]]), ([1, 1, 0, 1, 0, 0, -1, 1], [])]
theorem ok21 : FacetFamily.Ok 6 (A21.map fun a => (a, 1)) U21 ![28, 28, 21, 37, 28, 41] 49 4 S21 :=
  by decide +kernel
/-- The facet family of the class 21. -/
noncomputable def F21 : FacetFamily 6 := FacetFamily.ofCheck (A21.map fun a => (a, 1)) U21 _ _ 4
  S21 ok21
/-- The packed raises of the exponents. -/
def As21 : List ℕ := [(nat_lit 18519083216275570688), (nat_lit 36965828462796406784), (nat_lit
  1225260647172866048),
  (nat_lit 19672005893693702144), (nat_lit 2378183324590997504), (nat_lit 18451529217318387730),
  (nat_lit 36898274463839223826), (nat_lit 1157706648215683090), (nat_lit 19604451894736519186),
  (nat_lit 2310629325633814546), (nat_lit 76842737631100928), (nat_lit 18523587984151937024),
  (nat_lit 1229765415049232384), (nat_lit 18456033985194754066), (nat_lit 1162211416092049426),
  (nat_lit 81347505507467264), (nat_lit 313666706851663708417), (nat_lit 332113452098184544513),
  (nat_lit 296372884282561003777), (nat_lit 314819629529081839873), (nat_lit
  297525806959979135233), (nat_lit 313599152852706525459), (nat_lit 332045898099227361555),
  (nat_lit 296305330283603820819), (nat_lit 314752075530124656915), (nat_lit
  297458252961021952275), (nat_lit 295224466373019238657), (nat_lit 313671211619540074753),
  (nat_lit 296377389050437370113), (nat_lit 313603657620582891795), (nat_lit
  296309835051480187155), (nat_lit 295228971140895604993), (nat_lit 313594930732602494993),
  (nat_lit 332041675979123331089), (nat_lit 296301108163499790353), (nat_lit
  314747853410020626449), (nat_lit 297454030840917921809), (nat_lit 295152690253958025233),
  (nat_lit 313599435500478861329), (nat_lit 296305612931376156689), (nat_lit
  295157195021834391569), (nat_lit 608814613134824182016), (nat_lit 591520790565721477376),
  (nat_lit 608747059135866999058), (nat_lit 591453236566764294418), (nat_lit
  590372372656179712256), (nat_lit 608742837015762968592), (nat_lit 591449014446660263952),
  (nat_lit 590300596537118498832)]
/-- The packed raises of all exponents. -/
def Es21 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18519083216275570688)), ((nat_lit 0), (nat_lit
  36965828462796406784)),
  ((nat_lit 0), (nat_lit 1225260647172866048)), ((nat_lit 0), (nat_lit 19672005893693702144)),
  ((nat_lit 0), (nat_lit 2378183324590997504)), ((nat_lit 0), (nat_lit 18451529217318387730)),
  ((nat_lit 0), (nat_lit 36898274463839223826)), ((nat_lit 0), (nat_lit 1157706648215683090)),
  ((nat_lit 0), (nat_lit 19604451894736519186)), ((nat_lit 0), (nat_lit 2310629325633814546)),
  ((nat_lit 0), (nat_lit 76842737631100928)), ((nat_lit 0), (nat_lit 18523587984151937024)),
  ((nat_lit 0), (nat_lit 1229765415049232384)), ((nat_lit 0), (nat_lit 18456033985194754066)),
  ((nat_lit 0), (nat_lit 1162211416092049426)), ((nat_lit 0), (nat_lit 81347505507467264)),
  ((nat_lit 0), (nat_lit 313666706851663708417)), ((nat_lit 0), (nat_lit 332113452098184544513)),
  ((nat_lit 0), (nat_lit 296372884282561003777)), ((nat_lit 0), (nat_lit 314819629529081839873)),
  ((nat_lit 0), (nat_lit 297525806959979135233)), ((nat_lit 0), (nat_lit 313599152852706525459)),
  ((nat_lit 0), (nat_lit 332045898099227361555)), ((nat_lit 0), (nat_lit 296305330283603820819)),
  ((nat_lit 0), (nat_lit 314752075530124656915)), ((nat_lit 0), (nat_lit 297458252961021952275)),
  ((nat_lit 0), (nat_lit 295224466373019238657)), ((nat_lit 0), (nat_lit 313671211619540074753)),
  ((nat_lit 0), (nat_lit 296377389050437370113)), ((nat_lit 0), (nat_lit 313603657620582891795)),
  ((nat_lit 0), (nat_lit 296309835051480187155)), ((nat_lit 0), (nat_lit 295228971140895604993)),
  ((nat_lit 0), (nat_lit 313594930732602494993)), ((nat_lit 0), (nat_lit 332041675979123331089)),
  ((nat_lit 0), (nat_lit 296301108163499790353)), ((nat_lit 0), (nat_lit 314747853410020626449)),
  ((nat_lit 0), (nat_lit 297454030840917921809)), ((nat_lit 0), (nat_lit 295152690253958025233)),
  ((nat_lit 0), (nat_lit 313599435500478861329)), ((nat_lit 0), (nat_lit 296305612931376156689)),
  ((nat_lit 0), (nat_lit 295157195021834391569)), ((nat_lit 0), (nat_lit 608814613134824182016)),
  ((nat_lit 0), (nat_lit 591520790565721477376)), ((nat_lit 0), (nat_lit 608747059135866999058)),
  ((nat_lit 0), (nat_lit 591453236566764294418)), ((nat_lit 0), (nat_lit 590372372656179712256)),
  ((nat_lit 0), (nat_lit 608742837015762968592)), ((nat_lit 0), (nat_lit 591449014446660263952)),
  ((nat_lit 0), (nat_lit 590300596537118498832)), ((nat_lit 16777216), (nat_lit
  18518801741315637506)), ((nat_lit 16777216), (nat_lit 36965546987836473602)), ((nat_lit
  16777216), (nat_lit 1224979172212932866)), ((nat_lit 16777216), (nat_lit 19671724418733768962)),
  ((nat_lit 16777216), (nat_lit 2377901849631064322)), ((nat_lit 16777216), (nat_lit
  18451247742358454548)), ((nat_lit 16777216), (nat_lit 36897992988879290644)), ((nat_lit
  16777216), (nat_lit 1157425173255749908)), ((nat_lit 16777216), (nat_lit 19604170419776586004)),
  ((nat_lit 16777216), (nat_lit 2310347850673881364)), ((nat_lit 16777216), (nat_lit
  76561262671167746)), ((nat_lit 16777216), (nat_lit 18523306509192003842)), ((nat_lit 16777216),
  (nat_lit 1229483940089299202)), ((nat_lit 16777216), (nat_lit 18455752510234820884)), ((nat_lit
  16777216), (nat_lit 1161929941132116244)), ((nat_lit 16777216), (nat_lit 81066030547534082)),
  ((nat_lit 16777216), (nat_lit 18447025622254424082)), ((nat_lit 16777216), (nat_lit
  36893770868775260178)), ((nat_lit 16777216), (nat_lit 1153203053151719442)), ((nat_lit
  16777216), (nat_lit 19599948299672555538)), ((nat_lit 16777216), (nat_lit 2306125730569850898)),
  ((nat_lit 16777216), (nat_lit 72339142567137280)), ((nat_lit 16777216), (nat_lit
  18519084389087973376)), ((nat_lit 16777216), (nat_lit 4785143609954322)), ((nat_lit 16777216),
  (nat_lit 18451530390130790418)), ((nat_lit 16777216), (nat_lit 1157707821028085778)), ((nat_lit
  16777216), (nat_lit 9289911486320658)), ((nat_lit 16777216), (nat_lit 313594649257642561811)),
  ((nat_lit 16777216), (nat_lit 332041394504163397907)), ((nat_lit 16777216), (nat_lit
  296300826688539857171)), ((nat_lit 16777216), (nat_lit 314747571935060693267)), ((nat_lit
  16777216), (nat_lit 297453749365957988627)), ((nat_lit 16777216), (nat_lit
  295219962777955275009)), ((nat_lit 16777216), (nat_lit 313666708024476111105)), ((nat_lit
  16777216), (nat_lit 296372885455373406465)), ((nat_lit 16777216), (nat_lit
  295152408778998092051)), ((nat_lit 16777216), (nat_lit 313599154025518928147)), ((nat_lit
  16777216), (nat_lit 296305331456416223507)), ((nat_lit 16777216), (nat_lit
  295224467545831641345)), ((nat_lit 16777216), (nat_lit 295156913546874458387)), ((nat_lit
  16777216), (nat_lit 295148186658894061585)), ((nat_lit 16777216), (nat_lit
  313594931905414897681)), ((nat_lit 16777216), (nat_lit 296301109336312193041)), ((nat_lit
  16777216), (nat_lit 295152691426770427921)), ((nat_lit 16777216), (nat_lit
  608742555540803035410)), ((nat_lit 16777216), (nat_lit 591448732971700330770)), ((nat_lit
  16777216), (nat_lit 590367869061115748608)), ((nat_lit 16777216), (nat_lit
  590300315062158565650)), ((nat_lit 16777216), (nat_lit 590296092942054535184)), ((nat_lit
  33554432), (nat_lit 18446744147294490900)), ((nat_lit 33554432), (nat_lit
  36893489393815326996)), ((nat_lit 33554432), (nat_lit 1152921578191786260)), ((nat_lit
  33554432), (nat_lit 19599666824712622356)), ((nat_lit 33554432), (nat_lit 2305844255609917716)),
  ((nat_lit 33554432), (nat_lit 72057667607204098)), ((nat_lit 33554432), (nat_lit
  18518802914128040194)), ((nat_lit 33554432), (nat_lit 1224980345025335554)), ((nat_lit
  33554432), (nat_lit 4503668650021140)), ((nat_lit 33554432), (nat_lit 18451248915170857236)),
  ((nat_lit 33554432), (nat_lit 1157426346068152596)), ((nat_lit 33554432), (nat_lit
  76562435483570434)), ((nat_lit 33554432), (nat_lit 9008436526387476)), ((nat_lit 33554432),
  (nat_lit 281548545990674)), ((nat_lit 33554432), (nat_lit 18447026795066826770)), ((nat_lit
  33554432), (nat_lit 1153204225964122130)), ((nat_lit 33554432), (nat_lit 4786316422357010)),
  ((nat_lit 33554432), (nat_lit 295147905183934128403)), ((nat_lit 33554432), (nat_lit
  313594650430454964499)), ((nat_lit 33554432), (nat_lit 296300827861352259859)), ((nat_lit
  33554432), (nat_lit 295219963950767677697)), ((nat_lit 33554432), (nat_lit
  295152409951810494739)), ((nat_lit 33554432), (nat_lit 295148187831706464273)), ((nat_lit
  33554432), (nat_lit 590295811467094602002)), ((nat_lit 50331648), (nat_lit 73586057492)),
  ((nat_lit 50331648), (nat_lit 18446745320106893588)), ((nat_lit 50331648), (nat_lit
  1152922751004188948)), ((nat_lit 50331648), (nat_lit 72058840419606786)), ((nat_lit 50331648),
  (nat_lit 4504841462423828)), ((nat_lit 50331648), (nat_lit 282721358393362)), ((nat_lit
  50331648), (nat_lit 295147906356746531091)), ((nat_lit 67108864), (nat_lit 1246398460180))]
/-- The packed raises of the exponents of numerators. -/
def Et21 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 18518801741315637506)), ((nat_lit
  16777216), (nat_lit
  36965546987836473602)), ((nat_lit 16777216), (nat_lit 1224979172212932866)), ((nat_lit
  16777216), (nat_lit 19671724418733768962)), ((nat_lit 16777216), (nat_lit 2377901849631064322)),
  ((nat_lit 16777216), (nat_lit 18451247742358454548)), ((nat_lit 16777216), (nat_lit
  36897992988879290644)), ((nat_lit 16777216), (nat_lit 1157425173255749908)), ((nat_lit
  16777216), (nat_lit 19604170419776586004)), ((nat_lit 16777216), (nat_lit 2310347850673881364)),
  ((nat_lit 16777216), (nat_lit 76561262671167746)), ((nat_lit 16777216), (nat_lit
  18523306509192003842)), ((nat_lit 16777216), (nat_lit 1229483940089299202)), ((nat_lit
  16777216), (nat_lit 18455752510234820884)), ((nat_lit 16777216), (nat_lit 1161929941132116244)),
  ((nat_lit 16777216), (nat_lit 81066030547534082)), ((nat_lit 16777216), (nat_lit
  18447025622254424082)), ((nat_lit 16777216), (nat_lit 36893770868775260178)), ((nat_lit
  16777216), (nat_lit 1153203053151719442)), ((nat_lit 16777216), (nat_lit 19599948299672555538)),
  ((nat_lit 16777216), (nat_lit 2306125730569850898)), ((nat_lit 16777216), (nat_lit
  72339142567137280)), ((nat_lit 16777216), (nat_lit 18519084389087973376)), ((nat_lit 16777216),
  (nat_lit 4785143609954322)), ((nat_lit 16777216), (nat_lit 18451530390130790418)), ((nat_lit
  16777216), (nat_lit 1157707821028085778)), ((nat_lit 16777216), (nat_lit 9289911486320658)),
  ((nat_lit 16777216), (nat_lit 313594649257642561811)), ((nat_lit 16777216), (nat_lit
  332041394504163397907)), ((nat_lit 16777216), (nat_lit 296300826688539857171)), ((nat_lit
  16777216), (nat_lit 314747571935060693267)), ((nat_lit 16777216), (nat_lit
  297453749365957988627)), ((nat_lit 16777216), (nat_lit 295219962777955275009)), ((nat_lit
  16777216), (nat_lit 313666708024476111105)), ((nat_lit 16777216), (nat_lit
  296372885455373406465)), ((nat_lit 16777216), (nat_lit 295152408778998092051)), ((nat_lit
  16777216), (nat_lit 313599154025518928147)), ((nat_lit 16777216), (nat_lit
  296305331456416223507)), ((nat_lit 16777216), (nat_lit 295224467545831641345)), ((nat_lit
  16777216), (nat_lit 295156913546874458387)), ((nat_lit 16777216), (nat_lit
  295148186658894061585)), ((nat_lit 16777216), (nat_lit 313594931905414897681)), ((nat_lit
  16777216), (nat_lit 296301109336312193041)), ((nat_lit 16777216), (nat_lit
  295152691426770427921)), ((nat_lit 16777216), (nat_lit 608742555540803035410)), ((nat_lit
  16777216), (nat_lit 591448732971700330770)), ((nat_lit 16777216), (nat_lit
  590367869061115748608)), ((nat_lit 16777216), (nat_lit 590300315062158565650)), ((nat_lit
  16777216), (nat_lit 590296092942054535184)), ((nat_lit 33554432), (nat_lit
  18446744147294490900)), ((nat_lit 33554432), (nat_lit 36893489393815326996)), ((nat_lit
  33554432), (nat_lit 1152921578191786260)), ((nat_lit 33554432), (nat_lit 19599666824712622356)),
  ((nat_lit 33554432), (nat_lit 2305844255609917716)), ((nat_lit 33554432), (nat_lit
  72057667607204098)), ((nat_lit 33554432), (nat_lit 18518802914128040194)), ((nat_lit 33554432),
  (nat_lit 1224980345025335554)), ((nat_lit 33554432), (nat_lit 4503668650021140)), ((nat_lit
  33554432), (nat_lit 18451248915170857236)), ((nat_lit 33554432), (nat_lit 1157426346068152596)),
  ((nat_lit 33554432), (nat_lit 76562435483570434)), ((nat_lit 33554432), (nat_lit
  9008436526387476)), ((nat_lit 33554432), (nat_lit 281548545990674)), ((nat_lit 33554432),
  (nat_lit 18447026795066826770)), ((nat_lit 33554432), (nat_lit 1153204225964122130)), ((nat_lit
  33554432), (nat_lit 4786316422357010)), ((nat_lit 33554432), (nat_lit 295147905183934128403)),
  ((nat_lit 33554432), (nat_lit 313594650430454964499)), ((nat_lit 33554432), (nat_lit
  296300827861352259859)), ((nat_lit 33554432), (nat_lit 295219963950767677697)), ((nat_lit
  33554432), (nat_lit 295152409951810494739)), ((nat_lit 33554432), (nat_lit
  295148187831706464273)), ((nat_lit 33554432), (nat_lit 590295811467094602002)), ((nat_lit
  50331648), (nat_lit 73586057492)), ((nat_lit 50331648), (nat_lit 18446745320106893588)),
  ((nat_lit 50331648), (nat_lit 1152922751004188948)), ((nat_lit 50331648), (nat_lit
  72058840419606786)), ((nat_lit 50331648), (nat_lit 4504841462423828)), ((nat_lit 50331648),
  (nat_lit 282721358393362)), ((nat_lit 50331648), (nat_lit 295147906356746531091)), ((nat_lit
  67108864), (nat_lit 1246398460180))]
/-- The rows as pairs of natural numbers. -/
def V21 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C21 : Cols := ⟨[(nat_lit 1461501637330901621398359949384454825654645424128), (nat_lit
  1427247692704663075733402637621301135095627776), (nat_lit
  1393796573611358621462649412052016118627326), (nat_lit
  1361128170878427760415260127378618187776), (nat_lit 1327931190460032539923818554877542398),
  (nat_lit 1496577676626844586943766705876920955137077700198399), (nat_lit
  5188491428435030983541075655787524), (nat_lit 1268889750375080065623287398400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246520836096), (nat_lit 1152922677418131456), (nat_lit 72058766833549294),
  (nat_lit 4504767876366336), (nat_lit 282647772335870), (nat_lit 295147906283160473599), (nat_lit
  0), (nat_lit 1172812402688)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3444851150572), (nat_lit 0)]⟩
/-! ### The class 22: 6 lines -/

/-- The exponents of the class 22. -/
noncomputable def A22 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184), (nat_lit 135424),
  (nat_lit 1048593), (nat_lit 1048609), (nat_lit 1048833), (nat_lit 1048849), (nat_lit 1049089),
  (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052944), (nat_lit 1053184),
  (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit 1114128), (nat_lit 1114129),
  (nat_lit 1114144), (nat_lit 1114368), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1114624),
  (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649),
  (nat_lit 1179664), (nat_lit 1179904), (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409),
  (nat_lit 2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 22 with the total power of the variables off the face, packed. -/
def tE22 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65553) (nat_lit 0) .leaf)
  (nat_lit 65569) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 66049) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0)
  .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf))) (nat_lit
  69904) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 73744)
  (nat_lit 0) (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf)) (nat_lit 131089) (nat_lit 0) (.node
  (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) (.node .leaf
  (nat_lit 135424) (nat_lit 0) .leaf)))) (nat_lit 1048593) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 1048609) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit
  1048849) (nat_lit 0) (.node .leaf (nat_lit 1049089) (nat_lit 0) .leaf)) (nat_lit 1052688)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit
  0) (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf))) (nat_lit 1053184) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node
  .leaf (nat_lit 1114113) (nat_lit 0) .leaf)) (nat_lit 1114128) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) (.node .leaf (nat_lit
  1114368) (nat_lit 0) .leaf))))) (nat_lit 1114369) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit
  1118208) (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf)) (nat_lit 1118464)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit
  0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf))) (nat_lit 1179904) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node
  .leaf (nat_lit 2097409) (nat_lit 0) .leaf)) (nat_lit 2101264) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit
  2162704) (nat_lit 0) .leaf)))) (nat_lit 2162944) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777233) (nat_lit 0) .leaf) (nat_lit
  16777249) (nat_lit 0) (.node .leaf (nat_lit 16777473) (nat_lit 0) .leaf)) (nat_lit 16777489)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit 16781328)
  (nat_lit 0) (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf))) (nat_lit 16781568) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf) (nat_lit 16781824) (nat_lit 0)
  (.node .leaf (nat_lit 16785424) (nat_lit 0) .leaf)) (nat_lit 16785664) (nat_lit 0) (.node (.node
  .leaf (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842768) (nat_lit 0) (.node .leaf (nat_lit
  16842769) (nat_lit 0) .leaf)))))) (nat_lit 16842784) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf) (nat_lit 16843009) (nat_lit 0)
  .leaf) (nat_lit 16843024) (nat_lit 0) (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf))
  (nat_lit 16846848) (nat_lit 0) (.node (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf)
  (nat_lit 16847104) (nat_lit 0) (.node .leaf (nat_lit 16850944) (nat_lit 0) .leaf))) (nat_lit
  16908289) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit
  16908544) (nat_lit 0) (.node .leaf (nat_lit 16912384) (nat_lit 0) .leaf)) (nat_lit 17825793)
  (nat_lit 0) (.node (.node .leaf (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809)
  (nat_lit 0) (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf)))) (nat_lit 17826048) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit
  17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) (.node .leaf (nat_lit 17829888)
  (nat_lit 0) .leaf)) (nat_lit 17829904) (nat_lit 0) (.node (.node .leaf (nat_lit 17830144)
  (nat_lit 0) .leaf) (nat_lit 17833984) (nat_lit 0) (.node .leaf (nat_lit 17891328) (nat_lit 0)
  .leaf))) (nat_lit 17891329) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17891344) (nat_lit
  0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf (nat_lit 17895424) (nat_lit 0) .leaf))
  (nat_lit 17956864) (nat_lit 0) (.node (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf)
  (nat_lit 18874384) (nat_lit 0) (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf))))) (nat_lit
  18878464) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 18939904)
  (nat_lit 0) .leaf) (nat_lit 33554433) (nat_lit 0) .leaf) (nat_lit 33554448) (nat_lit 0) (.node
  .leaf (nat_lit 33554449) (nat_lit 0) .leaf)) (nat_lit 33554464) (nat_lit 0) (.node (.node .leaf
  (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit 33554689) (nat_lit 0) (.node .leaf (nat_lit
  33554704) (nat_lit 0) .leaf))) (nat_lit 33554944) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558544) (nat_lit 0) (.node .leaf (nat_lit
  33558784) (nat_lit 0) .leaf)) (nat_lit 33562624) (nat_lit 0) (.node (.node .leaf (nat_lit
  33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node .leaf (nat_lit 33619984)
  (nat_lit 0) .leaf)))) (nat_lit 33620224) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  33624064) (nat_lit 0) .leaf) (nat_lit 33685504) (nat_lit 0) (.node .leaf (nat_lit 34603008)
  (nat_lit 0) .leaf)) (nat_lit 34603009) (nat_lit 0) (.node (.node .leaf (nat_lit 34603024)
  (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0) (.node .leaf (nat_lit 34607104) (nat_lit 0)
  .leaf))) (nat_lit 34668544) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 35651584) (nat_lit
  0) .leaf) (nat_lit 50331649) (nat_lit 0) (.node .leaf (nat_lit 50331664) (nat_lit 0) .leaf))
  (nat_lit 50331904) (nat_lit 0) (.node (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf)
  (nat_lit 50397184) (nat_lit 0) (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E22 : List (List ℕ) := (keysK tE22).map (digsK 7)
/-- The rows of the class 22, with the losses. -/
def U22 : List (List ℤ) := [[-2, 0, 0, -1, 0, 0, 2], [0, 0, 0, 0, 1, 1, -1, 1], [0, 1, 1, 0, 0, 1,
  -1, 1], [0, 1, 1, 0, 1,
  0, -1, 1], [0, 1, 1, 0, 1, 1, -2, 1], [1, 0, 0, 1, 0, 1, -1, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1,
  0, 0, 1, 1, 1, -2, 1], [1, 1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0,
  -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0,
  0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0,
  0, 0, 0]]
/-- The completeness of the rows of the class 22. -/
def S22 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1,
  -2, 1], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 2, 2, 1], [0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 2, 2, 0,
  1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 2, 0, 2, 0, 1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 0, 2, 0, 1],
  [2, 0, 0, 0, 1, 0, 1], [2, 0, 0, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 1,
  1], [0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 2, 0, 0, 1, 1],
  [0, 0, 2, 0, 0, 2, 1], [0, 1, 0, 0, 1, 1, 1], [0, 2, 0, 0, 0, 1, 1], [0, 2, 0, 0, 0, 2, 1], [1,
  0, 0, 0, 1, 1, 1], [2, 0, 0, 0, 0, 1, 1], [2, 0, 0, 0, 0, 2, 1]]), ([1, 1, 1, 1, 0, 0, -1, 1],
  [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 1, 2, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0, 0, 1, 0, 2, 1, 1], [0,
  1, 0, 0, 1, 2, 1], [0, 1, 0, 0, 2, 1, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 0, 2, 1, 1]]), ([0,
  0, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 3, 0, 1, 1], [0, 0, 0, 3, 1, 0, 1], [0, 0, 3, 0, 0, 1, 1], [0,
  0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 0, 1, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 0, 1, 1], [3, 0,
  0, 0, 1, 0, 1]]), ([0, 1, 1, 0, 0, 1, -1, 1], [[0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 2, 0, 1], [0,
  0, 1, 2, 1, 0, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 0, 1, 2, 0, 1], [0, 1, 0, 2, 1, 0, 1], [1, 0,
  1, 0, 1, 0, 1], [1, 0, 1, 0, 2, 0, 1], [1, 1, 0, 0, 1, 0, 1], [1, 1, 0, 0, 2, 0, 1], [2, 0, 1,
  0, 1, 0, 1], [2, 1, 0, 0, 1, 0, 1]]), ([0, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0,
  1, 1, 0, 1, 1], [0, 0, 1, 2, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 2, 0, 1, 1], [1, 0, 1,
  0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 1, 0, 0, 1, 1], [2, 1, 0, 0,
  0, 1, 1]]), ([0, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 1], [1, 0, 1,
  0, 0, 2, 1], [1, 1, 0, 0, 0, 2, 1]]), ([-2, 0, 0, -1, 0, 0, 2], [[1, 0, 2, 0, 0, 1, 1], [1, 0,
  2, 0, 1, 0, 1], [1, 2, 0, 0, 0, 1, 1], [1, 2, 0, 0, 1, 0, 1]]), ([1, 0, 0, 1, 0, 1, -1, 1], [[0,
  0, 2, 1, 1, 0, 1], [0, 2, 0, 1, 1, 0, 1]]), ([1, 0, 0, 1, 1, 1, -2, 1], [[0, 0, 2, 0, 1, 1, 1],
  [0, 0, 2, 1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1]]), ([1, 0, 0, 1, 1, 0, -1,
  1], [])]
theorem ok22 : FacetFamily.Ok 6 (A22.map fun a => (a, 1)) U22 ![19, 30, 30, 29, 44, 44] 52 4 S22 :=
  by decide +kernel
/-- The facet family of the class 22. -/
noncomputable def F22 : FacetFamily 6 := FacetFamily.ofCheck (A22.map fun a => (a, 1)) U22 _ _ 4
  S22 ok22
/-- The packed raises of the exponents. -/
def As22 : List ℕ := [(nat_lit 5017586446746859343872), (nat_lit 5312734370690924355840), (nat_lit
  4740885285641216069632), (nat_lit 5036033209585281081600), (nat_lit 4759332048479637807360),
  (nat_lit 296372885381820977153), (nat_lit 591520809325885989121), (nat_lit
  19671724276177702913), (nat_lit 314819648220242714881), (nat_lit 38118487114599440641), (nat_lit
  297525825651426201600), (nat_lit 20824664545782927360), (nat_lit 5017658523032880226320),
  (nat_lit 4740957361927236952080), (nat_lit 296444961667841859601), (nat_lit
  19743800562198585361), (nat_lit 5017518891721640902912), (nat_lit 5312666815665705914880),
  (nat_lit 4740817730615997628672), (nat_lit 5035965654560062640640), (nat_lit
  4759264493454419366400), (nat_lit 296305330356602536193), (nat_lit 591453254300667548161),
  (nat_lit 19604169250959261953), (nat_lit 314752093195024273921), (nat_lit 38050932089380999681),
  (nat_lit 297458270626207760640), (nat_lit 20757109520564486400), (nat_lit
  4722443044063596773392), (nat_lit 295224466373018194194), (nat_lit 5017590968007661785360),
  (nat_lit 590372390317083206162), (nat_lit 18523305267374919954), (nat_lit
  4740889806902018511120), (nat_lit 313671229211439931922), (nat_lit 36970068105796657682),
  (nat_lit 1229482698558406673), (nat_lit 296377406642623418641), (nat_lit 19676245536980144401),
  (nat_lit 2382422968163631120), (nat_lit 4722515120349617655840), (nat_lit
  295296542659039076642), (nat_lit 18595381553395802402), (nat_lit 1301558984579289121), (nat_lit
  5017523412982443344400), (nat_lit 4740822251876800070160), (nat_lit 296309851617404977681),
  (nat_lit 19608690511761703441), (nat_lit 4722447565324399214880), (nat_lit
  295228987633820635682), (nat_lit 18527826528177361442), (nat_lit 1234003959360848161)]
/-- The packed raises of all exponents. -/
def Es22 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 5017586446746859343872)), ((nat_lit 0), (nat_lit
  5312734370690924355840)), ((nat_lit 0), (nat_lit 4740885285641216069632)), ((nat_lit 0),
  (nat_lit 5036033209585281081600)), ((nat_lit 0), (nat_lit 4759332048479637807360)), ((nat_lit
  0), (nat_lit 296372885381820977153)), ((nat_lit 0), (nat_lit 591520809325885989121)), ((nat_lit
  0), (nat_lit 19671724276177702913)), ((nat_lit 0), (nat_lit 314819648220242714881)), ((nat_lit
  0), (nat_lit 38118487114599440641)), ((nat_lit 0), (nat_lit 297525825651426201600)), ((nat_lit
  0), (nat_lit 20824664545782927360)), ((nat_lit 0), (nat_lit 5017658523032880226320)), ((nat_lit
  0), (nat_lit 4740957361927236952080)), ((nat_lit 0), (nat_lit 296444961667841859601)), ((nat_lit
  0), (nat_lit 19743800562198585361)), ((nat_lit 0), (nat_lit 5017518891721640902912)), ((nat_lit
  0), (nat_lit 5312666815665705914880)), ((nat_lit 0), (nat_lit 4740817730615997628672)),
  ((nat_lit 0), (nat_lit 5035965654560062640640)), ((nat_lit 0), (nat_lit
  4759264493454419366400)), ((nat_lit 0), (nat_lit 296305330356602536193)), ((nat_lit 0), (nat_lit
  591453254300667548161)), ((nat_lit 0), (nat_lit 19604169250959261953)), ((nat_lit 0), (nat_lit
  314752093195024273921)), ((nat_lit 0), (nat_lit 38050932089380999681)), ((nat_lit 0), (nat_lit
  297458270626207760640)), ((nat_lit 0), (nat_lit 20757109520564486400)), ((nat_lit 0), (nat_lit
  4722443044063596773392)), ((nat_lit 0), (nat_lit 295224466373018194194)), ((nat_lit 0), (nat_lit
  5017590968007661785360)), ((nat_lit 0), (nat_lit 590372390317083206162)), ((nat_lit 0), (nat_lit
  18523305267374919954)), ((nat_lit 0), (nat_lit 4740889806902018511120)), ((nat_lit 0), (nat_lit
  313671229211439931922)), ((nat_lit 0), (nat_lit 36970068105796657682)), ((nat_lit 0), (nat_lit
  1229482698558406673)), ((nat_lit 0), (nat_lit 296377406642623418641)), ((nat_lit 0), (nat_lit
  19676245536980144401)), ((nat_lit 0), (nat_lit 2382422968163631120)), ((nat_lit 0), (nat_lit
  4722515120349617655840)), ((nat_lit 0), (nat_lit 295296542659039076642)), ((nat_lit 0), (nat_lit
  18595381553395802402)), ((nat_lit 0), (nat_lit 1301558984579289121)), ((nat_lit 0), (nat_lit
  5017523412982443344400)), ((nat_lit 0), (nat_lit 4740822251876800070160)), ((nat_lit 0),
  (nat_lit 296309851617404977681)), ((nat_lit 0), (nat_lit 19608690511761703441)), ((nat_lit 0),
  (nat_lit 4722447565324399214880)), ((nat_lit 0), (nat_lit 295228987633820635682)), ((nat_lit 0),
  (nat_lit 18527826528177361442)), ((nat_lit 0), (nat_lit 1234003959360848161)), ((nat_lit
  16777216), (nat_lit 5017514389225836908800)), ((nat_lit 16777216), (nat_lit
  5312662313169901920768)), ((nat_lit 16777216), (nat_lit 4740813228120193634560)), ((nat_lit
  16777216), (nat_lit 5035961152064258646528)), ((nat_lit 16777216), (nat_lit
  4759259990958615372288)), ((nat_lit 16777216), (nat_lit 296300827860798542081)), ((nat_lit
  16777216), (nat_lit 591448751804863554049)), ((nat_lit 16777216), (nat_lit
  19599666755155267841)), ((nat_lit 16777216), (nat_lit 314747590699220279809)), ((nat_lit
  16777216), (nat_lit 38046429593577005569)), ((nat_lit 16777216), (nat_lit
  297453768130403766528)), ((nat_lit 16777216), (nat_lit 20752607024760492288)), ((nat_lit
  16777216), (nat_lit 4722438541567792779280)), ((nat_lit 16777216), (nat_lit
  295219963877214200082)), ((nat_lit 16777216), (nat_lit 5017586465511857791248)), ((nat_lit
  16777216), (nat_lit 590367887821279212050)), ((nat_lit 16777216), (nat_lit
  18518802771570925842)), ((nat_lit 16777216), (nat_lit 4740885304406214517008)), ((nat_lit
  16777216), (nat_lit 313666726715635937810)), ((nat_lit 16777216), (nat_lit
  36965565609992663570)), ((nat_lit 16777216), (nat_lit 1224980202754412561)), ((nat_lit
  16777216), (nat_lit 296372904146819424529)), ((nat_lit 16777216), (nat_lit
  19671743041176150289)), ((nat_lit 16777216), (nat_lit 2377920472359637008)), ((nat_lit
  16777216), (nat_lit 4722510617853813661728)), ((nat_lit 16777216), (nat_lit
  295292040163235082530)), ((nat_lit 16777216), (nat_lit 18590879057591808290)), ((nat_lit
  16777216), (nat_lit 1297056488775295009)), ((nat_lit 16777216), (nat_lit
  4722370986542574338320)), ((nat_lit 16777216), (nat_lit 295152408851995759122)), ((nat_lit
  16777216), (nat_lit 5017518910486639350288)), ((nat_lit 16777216), (nat_lit
  590300332796060771090)), ((nat_lit 16777216), (nat_lit 18451247746352484882)), ((nat_lit
  16777216), (nat_lit 4740817749380996076048)), ((nat_lit 16777216), (nat_lit
  313599171690417496850)), ((nat_lit 16777216), (nat_lit 36898010584774222610)), ((nat_lit
  16777216), (nat_lit 1157425177535971601)), ((nat_lit 16777216), (nat_lit
  296305349121600983569)), ((nat_lit 16777216), (nat_lit 19604188015957709329)), ((nat_lit
  16777216), (nat_lit 2310365447141196048)), ((nat_lit 16777216), (nat_lit 76561193951629602)),
  ((nat_lit 16777216), (nat_lit 4722443062828595220768)), ((nat_lit 16777216), (nat_lit
  295224485138016641570)), ((nat_lit 16777216), (nat_lit 18523324032373367330)), ((nat_lit
  16777216), (nat_lit 1229501463556854049)), ((nat_lit 16777216), (nat_lit 148637479972512050)),
  ((nat_lit 16777216), (nat_lit 4722375507803376779808)), ((nat_lit 16777216), (nat_lit
  295156930112798200610)), ((nat_lit 16777216), (nat_lit 18455769007154926370)), ((nat_lit
  16777216), (nat_lit 1161946438338413089)), ((nat_lit 16777216), (nat_lit 81082454754071090)),
  ((nat_lit 33554432), (nat_lit 4722366484046770344208)), ((nat_lit 33554432), (nat_lit
  295147906356191765010)), ((nat_lit 33554432), (nat_lit 5017514407990835356176)), ((nat_lit
  33554432), (nat_lit 590295830300256776978)), ((nat_lit 33554432), (nat_lit
  18446745250548490770)), ((nat_lit 33554432), (nat_lit 4740813246885192081936)), ((nat_lit
  33554432), (nat_lit 313594669194613502738)), ((nat_lit 33554432), (nat_lit
  36893508088970228498)), ((nat_lit 33554432), (nat_lit 1152922681731977489)), ((nat_lit
  33554432), (nat_lit 296300846625796989457)), ((nat_lit 33554432), (nat_lit
  19599685520153715217)), ((nat_lit 33554432), (nat_lit 2305862951337201936)), ((nat_lit
  33554432), (nat_lit 72058698147635490)), ((nat_lit 33554432), (nat_lit 4722438560332791226656)),
  ((nat_lit 33554432), (nat_lit 295219982642212647458)), ((nat_lit 33554432), (nat_lit
  18518821536569373218)), ((nat_lit 33554432), (nat_lit 1224998967752859937)), ((nat_lit
  33554432), (nat_lit 144134984168517938)), ((nat_lit 33554432), (nat_lit 4503672929194530)),
  ((nat_lit 33554432), (nat_lit 4722371005307572785696)), ((nat_lit 33554432), (nat_lit
  295152427616994206498)), ((nat_lit 33554432), (nat_lit 18451266511350932258)), ((nat_lit
  33554432), (nat_lit 1157443942534418977)), ((nat_lit 33554432), (nat_lit 76579958950076978)),
  ((nat_lit 33554432), (nat_lit 9024933731636018)), ((nat_lit 50331648), (nat_lit
  4722366502811768791584)), ((nat_lit 50331648), (nat_lit 295147925121190212386)), ((nat_lit
  50331648), (nat_lit 18446764015546938146)), ((nat_lit 50331648), (nat_lit 1152941446730424865)),
  ((nat_lit 50331648), (nat_lit 72077463146082866)), ((nat_lit 50331648), (nat_lit
  4522437927641906))]
/-- The packed raises of the exponents of numerators. -/
def Et22 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 5017514389225836908800)), ((nat_lit
  16777216), (nat_lit
  5312662313169901920768)), ((nat_lit 16777216), (nat_lit 4740813228120193634560)), ((nat_lit
  16777216), (nat_lit 5035961152064258646528)), ((nat_lit 16777216), (nat_lit
  4759259990958615372288)), ((nat_lit 16777216), (nat_lit 296300827860798542081)), ((nat_lit
  16777216), (nat_lit 591448751804863554049)), ((nat_lit 16777216), (nat_lit
  19599666755155267841)), ((nat_lit 16777216), (nat_lit 314747590699220279809)), ((nat_lit
  16777216), (nat_lit 38046429593577005569)), ((nat_lit 16777216), (nat_lit
  297453768130403766528)), ((nat_lit 16777216), (nat_lit 20752607024760492288)), ((nat_lit
  16777216), (nat_lit 4722438541567792779280)), ((nat_lit 16777216), (nat_lit
  295219963877214200082)), ((nat_lit 16777216), (nat_lit 5017586465511857791248)), ((nat_lit
  16777216), (nat_lit 590367887821279212050)), ((nat_lit 16777216), (nat_lit
  18518802771570925842)), ((nat_lit 16777216), (nat_lit 4740885304406214517008)), ((nat_lit
  16777216), (nat_lit 313666726715635937810)), ((nat_lit 16777216), (nat_lit
  36965565609992663570)), ((nat_lit 16777216), (nat_lit 1224980202754412561)), ((nat_lit
  16777216), (nat_lit 296372904146819424529)), ((nat_lit 16777216), (nat_lit
  19671743041176150289)), ((nat_lit 16777216), (nat_lit 2377920472359637008)), ((nat_lit
  16777216), (nat_lit 4722510617853813661728)), ((nat_lit 16777216), (nat_lit
  295292040163235082530)), ((nat_lit 16777216), (nat_lit 18590879057591808290)), ((nat_lit
  16777216), (nat_lit 1297056488775295009)), ((nat_lit 16777216), (nat_lit
  4722370986542574338320)), ((nat_lit 16777216), (nat_lit 295152408851995759122)), ((nat_lit
  16777216), (nat_lit 5017518910486639350288)), ((nat_lit 16777216), (nat_lit
  590300332796060771090)), ((nat_lit 16777216), (nat_lit 18451247746352484882)), ((nat_lit
  16777216), (nat_lit 4740817749380996076048)), ((nat_lit 16777216), (nat_lit
  313599171690417496850)), ((nat_lit 16777216), (nat_lit 36898010584774222610)), ((nat_lit
  16777216), (nat_lit 1157425177535971601)), ((nat_lit 16777216), (nat_lit
  296305349121600983569)), ((nat_lit 16777216), (nat_lit 19604188015957709329)), ((nat_lit
  16777216), (nat_lit 2310365447141196048)), ((nat_lit 16777216), (nat_lit 76561193951629602)),
  ((nat_lit 16777216), (nat_lit 4722443062828595220768)), ((nat_lit 16777216), (nat_lit
  295224485138016641570)), ((nat_lit 16777216), (nat_lit 18523324032373367330)), ((nat_lit
  16777216), (nat_lit 1229501463556854049)), ((nat_lit 16777216), (nat_lit 148637479972512050)),
  ((nat_lit 16777216), (nat_lit 4722375507803376779808)), ((nat_lit 16777216), (nat_lit
  295156930112798200610)), ((nat_lit 16777216), (nat_lit 18455769007154926370)), ((nat_lit
  16777216), (nat_lit 1161946438338413089)), ((nat_lit 16777216), (nat_lit 81082454754071090)),
  ((nat_lit 33554432), (nat_lit 4722366484046770344208)), ((nat_lit 33554432), (nat_lit
  295147906356191765010)), ((nat_lit 33554432), (nat_lit 5017514407990835356176)), ((nat_lit
  33554432), (nat_lit 590295830300256776978)), ((nat_lit 33554432), (nat_lit
  18446745250548490770)), ((nat_lit 33554432), (nat_lit 4740813246885192081936)), ((nat_lit
  33554432), (nat_lit 313594669194613502738)), ((nat_lit 33554432), (nat_lit
  36893508088970228498)), ((nat_lit 33554432), (nat_lit 1152922681731977489)), ((nat_lit
  33554432), (nat_lit 296300846625796989457)), ((nat_lit 33554432), (nat_lit
  19599685520153715217)), ((nat_lit 33554432), (nat_lit 2305862951337201936)), ((nat_lit
  33554432), (nat_lit 72058698147635490)), ((nat_lit 33554432), (nat_lit 4722438560332791226656)),
  ((nat_lit 33554432), (nat_lit 295219982642212647458)), ((nat_lit 33554432), (nat_lit
  18518821536569373218)), ((nat_lit 33554432), (nat_lit 1224998967752859937)), ((nat_lit
  33554432), (nat_lit 144134984168517938)), ((nat_lit 33554432), (nat_lit 4503672929194530)),
  ((nat_lit 33554432), (nat_lit 4722371005307572785696)), ((nat_lit 33554432), (nat_lit
  295152427616994206498)), ((nat_lit 33554432), (nat_lit 18451266511350932258)), ((nat_lit
  33554432), (nat_lit 1157443942534418977)), ((nat_lit 33554432), (nat_lit 76579958950076978)),
  ((nat_lit 33554432), (nat_lit 9024933731636018)), ((nat_lit 50331648), (nat_lit
  4722366502811768791584)), ((nat_lit 50331648), (nat_lit 295147925121190212386)), ((nat_lit
  50331648), (nat_lit 18446764015546938146)), ((nat_lit 50331648), (nat_lit 1152941446730424865)),
  ((nat_lit 50331648), (nat_lit 72077463146082866)), ((nat_lit 50331648), (nat_lit
  4522437927641906))]
/-- The rows as pairs of natural numbers. -/
def V22 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 2), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C22 : Cols := ⟨[(nat_lit 1532495540865888857030418374469777392702129208687591422), (nat_lit
  1496577676626843260311920588168501149850740089421824), (nat_lit
  1461501637329574989551004299743620742721097957376), (nat_lit
  1427247691378031228377754178532885222886735871), (nat_lit
  1393795246979510026665226369310905702810624), (nat_lit
  1359801537763421512907379883282604753920), (nat_lit 5313015222717470547707361157060754434),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4722366501634643591166),
  (nat_lit 295147923944065011968), (nat_lit 18446762838421737728), (nat_lit 1152940269605224447),
  (nat_lit 72076286020882448), (nat_lit 4521260802441488), (nat_lit 0), (nat_lit 18764998447376)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  55117870141710), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleKey
