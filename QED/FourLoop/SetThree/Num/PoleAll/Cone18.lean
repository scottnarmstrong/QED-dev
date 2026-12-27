/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 47 to 48 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 47: 6 lines -/

/-- The exponents of the class 47. -/
noncomputable def A47 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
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
/-- The exponents of the class 47 with the total power of the variables off the face, packed. -/
def tE47 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69634) (nat_lit 0) (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf))) (nat_lit
  69649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888)
  (nat_lit 0) (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)) (nat_lit 69904) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0) (.node .leaf
  (nat_lit 73984) (nat_lit 0) .leaf)))) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit
  1048849) (nat_lit 0) (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf)) (nat_lit 1052673)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1052674) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit
  0) (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf))) (nat_lit 1052704) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0) (.node
  .leaf (nat_lit 1052944) (nat_lit 0) .leaf)) (nat_lit 1056769) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024) (nat_lit 0) (.node .leaf (nat_lit
  1114113) (nat_lit 0) .leaf))))) (nat_lit 1114114) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit
  1114144) (nat_lit 0) (.node .leaf (nat_lit 1118208) (nat_lit 0) .leaf)) (nat_lit 1118209)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit
  0) (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf))) (nat_lit 2097424) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node
  .leaf (nat_lit 2101504) (nat_lit 0) .leaf)) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf)))) (nat_lit 16777474) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 16777488) (nat_lit 0) .leaf) (nat_lit 16777489) (nat_lit 0) (.node .leaf (nat_lit
  16777504) (nat_lit 0) .leaf)) (nat_lit 16781313) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781314) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) (.node .leaf (nat_lit 16781329)
  (nat_lit 0) .leaf))) (nat_lit 16781344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16781568) (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) (.node .leaf (nat_lit 16781584)
  (nat_lit 0) .leaf)) (nat_lit 16785409) (nat_lit 0) (.node (.node .leaf (nat_lit 16785424)
  (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node .leaf (nat_lit 16842753) (nat_lit 0)
  .leaf)))))) (nat_lit 16842754) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit
  16842784) (nat_lit 0) (.node .leaf (nat_lit 16843008) (nat_lit 0) .leaf)) (nat_lit 16843009)
  (nat_lit 0) (.node (.node .leaf (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16846848)
  (nat_lit 0) (.node .leaf (nat_lit 16846849) (nat_lit 0) .leaf))) (nat_lit 16846864) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 16847104) (nat_lit 0) .leaf) (nat_lit 16850944) (nat_lit 0)
  (.node .leaf (nat_lit 17825793) (nat_lit 0) .leaf)) (nat_lit 17825794) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17825808) (nat_lit 0) .leaf) (nat_lit 17825809) (nat_lit 0) (.node .leaf (nat_lit
  17825824) (nat_lit 0) .leaf)))) (nat_lit 17826048) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) .leaf)
  (nat_lit 17829888) (nat_lit 0) (.node .leaf (nat_lit 17829889) (nat_lit 0) .leaf)) (nat_lit
  17829904) (nat_lit 0) (.node (.node .leaf (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit
  17833984) (nat_lit 0) (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf))) (nat_lit 17891329)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17895424)
  (nat_lit 0) (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf)) (nat_lit 18874384) (nat_lit 0)
  (.node (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0) (.node
  .leaf (nat_lit 18939904) (nat_lit 0) .leaf))))) (nat_lit 33554433) (nat_lit 0) (.node (.node
  (.node (.node (.node (.node .leaf (nat_lit 33554434) (nat_lit 0) .leaf) (nat_lit 33554448)
  (nat_lit 0) .leaf) (nat_lit 33554449) (nat_lit 0) (.node .leaf (nat_lit 33554464) (nat_lit 0)
  .leaf)) (nat_lit 33554688) (nat_lit 0) (.node (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf)
  (nat_lit 33554704) (nat_lit 0) (.node .leaf (nat_lit 33558528) (nat_lit 0) .leaf))) (nat_lit
  33558529) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf) (nat_lit
  33558784) (nat_lit 0) (.node .leaf (nat_lit 33562624) (nat_lit 0) .leaf)) (nat_lit 33619968)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit 33619984)
  (nat_lit 0) (.node .leaf (nat_lit 33620224) (nat_lit 0) .leaf)))) (nat_lit 33624064) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 34603008) (nat_lit 0) .leaf) (nat_lit 34603009)
  (nat_lit 0) (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf)) (nat_lit 34603264) (nat_lit 0)
  (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf) (nat_lit 34668544) (nat_lit 0) (.node
  .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit 50331648) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit 50331664) (nat_lit 0) (.node .leaf
  (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744) (nat_lit 0) (.node (.node .leaf
  (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224) (nat_lit 0) (.node .leaf (nat_lit
  67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E47 : List (List ℕ) := (keysK tE47).map (digsK 7)
/-- The rows of the class 47, with the losses. -/
def U47 : List (List ℤ) := [[0, 0, -2, 0, -2, -1, 4], [0, 0, -1, 0, 0, 0, 1], [0, 0, 0, 0, -1, 0,
  1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 1, 0, -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1,
  1, 0, 1, 0, -1, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3,
  1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0,
  0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 47. -/
def S47 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 0, 1], [[0, 0, 1, 0, 0, 0, 1], [0,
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
theorem ok47 : FacetFamily.Ok 6 (A47.map fun a => (a, 1)) U47 ![28, 28, 21, 37, 28, 41] 49 4 S47 :=
  by decide +kernel
/-- The facet family of the class 47. -/
noncomputable def F47 : FacetFamily 6 := FacetFamily.ofCheck (A47.map fun a => (a, 1)) U47 _ _ 4
  S47 ok47
/-- The packed raises of the exponents. -/
def As47 : List ℕ := [(nat_lit 18519083216275570688), (nat_lit 36965828462796406784), (nat_lit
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
def Es47 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18519083216275570688)), ((nat_lit 0), (nat_lit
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
  18519084389087973376)), ((nat_lit 16777216), (nat_lit 1225261819985268736)), ((nat_lit
  16777216), (nat_lit 4785143609954322)), ((nat_lit 16777216), (nat_lit 18451530390130790418)),
  ((nat_lit 16777216), (nat_lit 1157707821028085778)), ((nat_lit 16777216), (nat_lit
  76843910443503616)), ((nat_lit 16777216), (nat_lit 9289911486320658)), ((nat_lit 16777216),
  (nat_lit 313594649257642561811)), ((nat_lit 16777216), (nat_lit 332041394504163397907)),
  ((nat_lit 16777216), (nat_lit 296300826688539857171)), ((nat_lit 16777216), (nat_lit
  314747571935060693267)), ((nat_lit 16777216), (nat_lit 297453749365957988627)), ((nat_lit
  16777216), (nat_lit 295219962777955275009)), ((nat_lit 16777216), (nat_lit
  313666708024476111105)), ((nat_lit 16777216), (nat_lit 296372885455373406465)), ((nat_lit
  16777216), (nat_lit 295152408778998092051)), ((nat_lit 16777216), (nat_lit
  313599154025518928147)), ((nat_lit 16777216), (nat_lit 296305331456416223507)), ((nat_lit
  16777216), (nat_lit 295224467545831641345)), ((nat_lit 16777216), (nat_lit
  295156913546874458387)), ((nat_lit 16777216), (nat_lit 295148186658894061585)), ((nat_lit
  16777216), (nat_lit 313594931905414897681)), ((nat_lit 16777216), (nat_lit
  296301109336312193041)), ((nat_lit 16777216), (nat_lit 295152691426770427921)), ((nat_lit
  16777216), (nat_lit 608742555540803035410)), ((nat_lit 16777216), (nat_lit
  591448732971700330770)), ((nat_lit 16777216), (nat_lit 590367869061115748608)), ((nat_lit
  16777216), (nat_lit 590300315062158565650)), ((nat_lit 16777216), (nat_lit
  590296092942054535184)), ((nat_lit 33554432), (nat_lit 18446744147294490900)), ((nat_lit
  33554432), (nat_lit 36893489393815326996)), ((nat_lit 33554432), (nat_lit 1152921578191786260)),
  ((nat_lit 33554432), (nat_lit 19599666824712622356)), ((nat_lit 33554432), (nat_lit
  2305844255609917716)), ((nat_lit 33554432), (nat_lit 72057667607204098)), ((nat_lit 33554432),
  (nat_lit 18518802914128040194)), ((nat_lit 33554432), (nat_lit 1224980345025335554)), ((nat_lit
  33554432), (nat_lit 4503668650021140)), ((nat_lit 33554432), (nat_lit 18451248915170857236)),
  ((nat_lit 33554432), (nat_lit 1157426346068152596)), ((nat_lit 33554432), (nat_lit
  76562435483570434)), ((nat_lit 33554432), (nat_lit 9008436526387476)), ((nat_lit 33554432),
  (nat_lit 281548545990674)), ((nat_lit 33554432), (nat_lit 18447026795066826770)), ((nat_lit
  33554432), (nat_lit 1153204225964122130)), ((nat_lit 33554432), (nat_lit 72340315379539968)),
  ((nat_lit 33554432), (nat_lit 4786316422357010)), ((nat_lit 33554432), (nat_lit
  295147905183934128403)), ((nat_lit 33554432), (nat_lit 313594650430454964499)), ((nat_lit
  33554432), (nat_lit 296300827861352259859)), ((nat_lit 33554432), (nat_lit
  295219963950767677697)), ((nat_lit 33554432), (nat_lit 295152409951810494739)), ((nat_lit
  33554432), (nat_lit 295148187831706464273)), ((nat_lit 33554432), (nat_lit
  590295811467094602002)), ((nat_lit 50331648), (nat_lit 73586057492)), ((nat_lit 50331648),
  (nat_lit 18446745320106893588)), ((nat_lit 50331648), (nat_lit 1152922751004188948)), ((nat_lit
  50331648), (nat_lit 72058840419606786)), ((nat_lit 50331648), (nat_lit 4504841462423828)),
  ((nat_lit 50331648), (nat_lit 282721358393362)), ((nat_lit 50331648), (nat_lit
  295147906356746531091)), ((nat_lit 67108864), (nat_lit 1246398460180))]
/-- The packed raises of the exponents of numerators. -/
def Et47 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 18518801741315637506)), ((nat_lit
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
  (nat_lit 1225261819985268736)), ((nat_lit 16777216), (nat_lit 4785143609954322)), ((nat_lit
  16777216), (nat_lit 18451530390130790418)), ((nat_lit 16777216), (nat_lit 1157707821028085778)),
  ((nat_lit 16777216), (nat_lit 76843910443503616)), ((nat_lit 16777216), (nat_lit
  9289911486320658)), ((nat_lit 16777216), (nat_lit 313594649257642561811)), ((nat_lit 16777216),
  (nat_lit 332041394504163397907)), ((nat_lit 16777216), (nat_lit 296300826688539857171)),
  ((nat_lit 16777216), (nat_lit 314747571935060693267)), ((nat_lit 16777216), (nat_lit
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
  33554432), (nat_lit 72340315379539968)), ((nat_lit 33554432), (nat_lit 4786316422357010)),
  ((nat_lit 33554432), (nat_lit 295147905183934128403)), ((nat_lit 33554432), (nat_lit
  313594650430454964499)), ((nat_lit 33554432), (nat_lit 296300827861352259859)), ((nat_lit
  33554432), (nat_lit 295219963950767677697)), ((nat_lit 33554432), (nat_lit
  295152409951810494739)), ((nat_lit 33554432), (nat_lit 295148187831706464273)), ((nat_lit
  33554432), (nat_lit 590295811467094602002)), ((nat_lit 50331648), (nat_lit 73586057492)),
  ((nat_lit 50331648), (nat_lit 18446745320106893588)), ((nat_lit 50331648), (nat_lit
  1152922751004188948)), ((nat_lit 50331648), (nat_lit 72058840419606786)), ((nat_lit 50331648),
  (nat_lit 4504841462423828)), ((nat_lit 50331648), (nat_lit 282721358393362)), ((nat_lit
  50331648), (nat_lit 295147906356746531091)), ((nat_lit 67108864), (nat_lit 1246398460180))]
/-- The rows as pairs of natural numbers. -/
def V47 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C47 : Cols := ⟨[(nat_lit 1461501637330901621398359949384454825654645424128), (nat_lit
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
/-! ### The class 48: 6 lines -/

/-- The exponents of the class 48. -/
noncomputable def A48 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  66049), (nat_lit 66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649),
  (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 70144), (nat_lit
  1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849), (nat_lit 1048864), (nat_lit
  1049089), (nat_lit 1049104), (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit
  1052689), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit 1052944), (nat_lit
  1053184), (nat_lit 1114113), (nat_lit 1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit
  1114144), (nat_lit 1114369), (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit
  1118224), (nat_lit 1118464), (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit
  2101264), (nat_lit 2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2166784)].map (digsK
  6)
/-- The exponents of the class 48 with the total power of the variables off the face, packed. -/
def tE48 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 65824) (nat_lit 0) (.node (.node .leaf (nat_lit 66049) (nat_lit 0)
  .leaf) (nat_lit 66064) (nat_lit 0) (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf))) (nat_lit
  69634) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit
  69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0)
  .leaf)) (nat_lit 69889) (nat_lit 0) (.node (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf)
  (nat_lit 70144) (nat_lit 0) (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf)))) (nat_lit
  1048834) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1048848) (nat_lit 0)
  .leaf) (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node .leaf (nat_lit
  1049089) (nat_lit 0) .leaf)) (nat_lit 1049104) (nat_lit 0) (.node (.node .leaf (nat_lit 1052673)
  (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit 0) (.node .leaf (nat_lit 1052688) (nat_lit 0)
  .leaf))) (nat_lit 1052689) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052704) (nat_lit 0)
  .leaf) (nat_lit 1052928) (nat_lit 0) (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf)) (nat_lit
  1052944) (nat_lit 0) (.node (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit 1114113)
  (nat_lit 0) (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf))))) (nat_lit 1114128) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit
  1114144) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node .leaf (nat_lit 1114384)
  (nat_lit 0) .leaf)) (nat_lit 1118208) (nat_lit 0) (.node (.node .leaf (nat_lit 1118209) (nat_lit
  0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464) (nat_lit 0) .leaf)))
  (nat_lit 2097409) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf)
  (nat_lit 2101249) (nat_lit 0) (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit
  2101504) (nat_lit 0) (.node (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704)
  (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf)))) (nat_lit 16777473) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 16777474) (nat_lit 0) .leaf) (nat_lit
  16777488) (nat_lit 0) .leaf) (nat_lit 16777489) (nat_lit 0) (.node .leaf (nat_lit 16777504)
  (nat_lit 0) .leaf)) (nat_lit 16777729) (nat_lit 0) (.node (.node .leaf (nat_lit 16777744)
  (nat_lit 0) .leaf) (nat_lit 16781313) (nat_lit 0) (.node .leaf (nat_lit 16781314) (nat_lit 0)
  .leaf))) (nat_lit 16781328) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16781329) (nat_lit
  0) .leaf) (nat_lit 16781344) (nat_lit 0) (.node .leaf (nat_lit 16781568) (nat_lit 0) .leaf))
  (nat_lit 16781569) (nat_lit 0) (.node (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf)
  (nat_lit 16781824) (nat_lit 0) (.node .leaf (nat_lit 16842753) (nat_lit 0) .leaf)))))) (nat_lit
  16842754) (nat_lit 0) (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16842768)
  (nat_lit 0) .leaf) (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit 16842784) (nat_lit 0) (.node
  .leaf (nat_lit 16843008) (nat_lit 0) .leaf)) (nat_lit 16843009) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16843024) (nat_lit 0) .leaf) (nat_lit 16843264) (nat_lit 0) (.node .leaf (nat_lit
  16846848) (nat_lit 0) .leaf))) (nat_lit 16846849) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) (.node .leaf (nat_lit
  17825793) (nat_lit 0) .leaf)) (nat_lit 17825794) (nat_lit 0) (.node (.node .leaf (nat_lit
  17825808) (nat_lit 0) .leaf) (nat_lit 17825809) (nat_lit 0) (.node .leaf (nat_lit 17825824)
  (nat_lit 0) .leaf)))) (nat_lit 17826048) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit 17826064) (nat_lit 0) .leaf) (nat_lit 17826304)
  (nat_lit 0) (.node .leaf (nat_lit 17829888) (nat_lit 0) .leaf)) (nat_lit 17829889) (nat_lit 0)
  (.node (.node .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) (.node
  .leaf (nat_lit 17891328) (nat_lit 0) .leaf))) (nat_lit 17891329) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf) (nat_lit 17891584) (nat_lit 0) (.node .leaf
  (nat_lit 17895424) (nat_lit 0) .leaf)) (nat_lit 18874369) (nat_lit 0) (.node (.node .leaf
  (nat_lit 18874384) (nat_lit 0) .leaf) (nat_lit 18874624) (nat_lit 0) (.node .leaf (nat_lit
  18878464) (nat_lit 0) .leaf))))) (nat_lit 18939904) (nat_lit 0) (.node (.node (.node (.node
  (.node (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf) (nat_lit 33554434) (nat_lit 0) .leaf)
  (nat_lit 33554448) (nat_lit 0) (.node .leaf (nat_lit 33554449) (nat_lit 0) .leaf)) (nat_lit
  33554464) (nat_lit 0) (.node (.node .leaf (nat_lit 33554688) (nat_lit 0) .leaf) (nat_lit
  33554689) (nat_lit 0) (.node .leaf (nat_lit 33554704) (nat_lit 0) .leaf))) (nat_lit 33554944)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 33558528) (nat_lit 0) .leaf) (nat_lit 33558529)
  (nat_lit 0) (.node .leaf (nat_lit 33558544) (nat_lit 0) .leaf)) (nat_lit 33558784) (nat_lit 0)
  (.node (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node
  .leaf (nat_lit 33619984) (nat_lit 0) .leaf)))) (nat_lit 33620224) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0)
  .leaf) (nat_lit 34603009) (nat_lit 0) (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf))
  (nat_lit 34603264) (nat_lit 0) (.node (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)
  (nat_lit 34668544) (nat_lit 0) (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf))) (nat_lit
  50331648) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf) (nat_lit
  50331664) (nat_lit 0) (.node .leaf (nat_lit 50331904) (nat_lit 0) .leaf)) (nat_lit 50335744)
  (nat_lit 0) (.node (.node .leaf (nat_lit 50397184) (nat_lit 0) .leaf) (nat_lit 51380224)
  (nat_lit 0) (.node .leaf (nat_lit 67108864) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E48 : List (List ℕ) := (keysK tE48).map (digsK 7)
/-- The rows of the class 48, with the losses. -/
def U48 : List (List ℤ) := [[0, 0, 0, -1, 0, 0, 1], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1, -1,
  1], [0, 0, 1, 1, 1, 0,
  -1, 1], [0, 0, 1, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, 0, -1, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1,
  1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 48. -/
def S48 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, -1, 0, 0, 1], [[0, 0, 0, 1, 0, 0, 1], [0,
  0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 3, 0, 1],
  [0, 0, 3, 1, 0, 0, 1], [0, 3, 0, 1, 0, 0, 1], [3, 0, 0, 1, 0, 0, 1]]), ([0, 0, 1, 1, 1, 0, -1,
  1], [[0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 3, 1], [0, 0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 3, 1],
  [0, 3, 0, 0, 1, 0, 1], [0, 3, 1, 0, 0, 0, 1], [3, 0, 0, 0, 1, 0, 1], [3, 0, 1, 0, 0, 0, 1]]),
  ([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 2, 1, 1, 0, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 2, 0, 1, 1, 0, 1], [2, 0, 0, 1, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 0, 1, 1], [0, 0, 2, 1, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1],
  [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1], [2, 0, 0, 1, 0, 1, 1], [2, 0, 1, 0, 0, 1, 1]]),
  ([0, 0, 1, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 1], [0, 2, 0, 0, 1, 1,
  1], [0, 2, 1, 0, 1, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 0, 1]]), ([1, 1, 0, 1, 0, 0,
  -1, 1], [[0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 2, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 2,
  1], [0, 1, 1, 0, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1],
  [1, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 1, 0, 1], [1,
  0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 1, 0, 1, 1],
  [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [1, 0, 0, 1, 0, 1, 1], [1,
  0, 0, 1, 0, 2, 1]]), ([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1, 0, 1],
  [0, 1, 0, 1, 1, 0, 1], [1, 0, 0, 1, 1, 0, 1]])]
theorem ok48 : FacetFamily.Ok 6 (A48.map fun a => (a, 1)) U48 ![29, 29, 34, 26, 30, 43] 51 4 S48 :=
  by decide +kernel
/-- The facet family of the class 48. -/
noncomputable def F48 : FacetFamily 6 := FacetFamily.ofCheck (A48.map fun a => (a, 1)) U48 _ _ 4
  S48 ok48
/-- The packed raises of the exponents. -/
def As48 : List ℕ := [(nat_lit 4521260549672961), (nat_lit 9024860463304705), (nat_lit
  299135899013121), (nat_lit
  4802735812644865), (nat_lit 580611161985025), (nat_lit 4538853020999681), (nat_lit
  316728370339841), (nat_lit 4504767876304896), (nat_lit 9008367789936640), (nat_lit
  282643225645056), (nat_lit 4786243139276800), (nat_lit 564118488616960), (nat_lit
  18760433999872), (nat_lit 4522360347631616), (nat_lit 300235696971776), (nat_lit
  36352905326592), (nat_lit 76578785851342865), (nat_lit 81082385764974609), (nat_lit
  72356661200683025), (nat_lit 76860261114314769), (nat_lit 72638136463654929), (nat_lit
  76596378322669585), (nat_lit 72374253672009745), (nat_lit 76562293177974800), (nat_lit
  81065893091606544), (nat_lit 72340168527314960), (nat_lit 76843768440946704), (nat_lit
  72621643790286864), (nat_lit 72076285735669776), (nat_lit 76579885649301520), (nat_lit
  72357760998641680), (nat_lit 72093878206996496), (nat_lit 76561262384775425), (nat_lit
  81064862298407169), (nat_lit 72339137734115585), (nat_lit 76842737647747329), (nat_lit
  72620612997087489), (nat_lit 76578854856102145), (nat_lit 72356730205442305), (nat_lit
  72058762269102336), (nat_lit 76562362182734080), (nat_lit 72340237532074240), (nat_lit
  72076354740429056), (nat_lit 148636380157772049), (nat_lit 144414255507112209), (nat_lit
  148619887484403984), (nat_lit 144397762833744144), (nat_lit 144133880042098960), (nat_lit
  148618856691204609), (nat_lit 144396732040544769), (nat_lit 144116356575531520)]
/-- The packed raises of all exponents. -/
def Es48 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4521260549672961)), ((nat_lit 0), (nat_lit
  9024860463304705)), ((nat_lit
  0), (nat_lit 299135899013121)), ((nat_lit 0), (nat_lit 4802735812644865)), ((nat_lit 0),
  (nat_lit 580611161985025)), ((nat_lit 0), (nat_lit 4538853020999681)), ((nat_lit 0), (nat_lit
  316728370339841)), ((nat_lit 0), (nat_lit 4504767876304896)), ((nat_lit 0), (nat_lit
  9008367789936640)), ((nat_lit 0), (nat_lit 282643225645056)), ((nat_lit 0), (nat_lit
  4786243139276800)), ((nat_lit 0), (nat_lit 564118488616960)), ((nat_lit 0), (nat_lit
  18760433999872)), ((nat_lit 0), (nat_lit 4522360347631616)), ((nat_lit 0), (nat_lit
  300235696971776)), ((nat_lit 0), (nat_lit 36352905326592)), ((nat_lit 0), (nat_lit
  76578785851342865)), ((nat_lit 0), (nat_lit 81082385764974609)), ((nat_lit 0), (nat_lit
  72356661200683025)), ((nat_lit 0), (nat_lit 76860261114314769)), ((nat_lit 0), (nat_lit
  72638136463654929)), ((nat_lit 0), (nat_lit 76596378322669585)), ((nat_lit 0), (nat_lit
  72374253672009745)), ((nat_lit 0), (nat_lit 76562293177974800)), ((nat_lit 0), (nat_lit
  81065893091606544)), ((nat_lit 0), (nat_lit 72340168527314960)), ((nat_lit 0), (nat_lit
  76843768440946704)), ((nat_lit 0), (nat_lit 72621643790286864)), ((nat_lit 0), (nat_lit
  72076285735669776)), ((nat_lit 0), (nat_lit 76579885649301520)), ((nat_lit 0), (nat_lit
  72357760998641680)), ((nat_lit 0), (nat_lit 72093878206996496)), ((nat_lit 0), (nat_lit
  76561262384775425)), ((nat_lit 0), (nat_lit 81064862298407169)), ((nat_lit 0), (nat_lit
  72339137734115585)), ((nat_lit 0), (nat_lit 76842737647747329)), ((nat_lit 0), (nat_lit
  72620612997087489)), ((nat_lit 0), (nat_lit 76578854856102145)), ((nat_lit 0), (nat_lit
  72356730205442305)), ((nat_lit 0), (nat_lit 72058762269102336)), ((nat_lit 0), (nat_lit
  76562362182734080)), ((nat_lit 0), (nat_lit 72340237532074240)), ((nat_lit 0), (nat_lit
  72076354740429056)), ((nat_lit 0), (nat_lit 148636380157772049)), ((nat_lit 0), (nat_lit
  144414255507112209)), ((nat_lit 0), (nat_lit 148619887484403984)), ((nat_lit 0), (nat_lit
  144397762833744144)), ((nat_lit 0), (nat_lit 144133880042098960)), ((nat_lit 0), (nat_lit
  148618856691204609)), ((nat_lit 0), (nat_lit 144396732040544769)), ((nat_lit 0), (nat_lit
  144116356575531520)), ((nat_lit 16777216), (nat_lit 4521191831244817)), ((nat_lit 16777216),
  (nat_lit 9024791744876561)), ((nat_lit 16777216), (nat_lit 299067180584977)), ((nat_lit
  16777216), (nat_lit 4802667094216721)), ((nat_lit 16777216), (nat_lit 580542443556881)),
  ((nat_lit 16777216), (nat_lit 4538784302571537)), ((nat_lit 16777216), (nat_lit
  316659651911697)), ((nat_lit 16777216), (nat_lit 4504699157876752)), ((nat_lit 16777216),
  (nat_lit 9008299071508496)), ((nat_lit 16777216), (nat_lit 282574507216912)), ((nat_lit
  16777216), (nat_lit 4786174420848656)), ((nat_lit 16777216), (nat_lit 564049770188816)),
  ((nat_lit 16777216), (nat_lit 18691715571728)), ((nat_lit 16777216), (nat_lit
  4522291629203472)), ((nat_lit 16777216), (nat_lit 300166978543632)), ((nat_lit 16777216),
  (nat_lit 36284186898448)), ((nat_lit 16777216), (nat_lit 4503668364677377)), ((nat_lit
  16777216), (nat_lit 9007268278309121)), ((nat_lit 16777216), (nat_lit 281543714017537)),
  ((nat_lit 16777216), (nat_lit 4785143627649281)), ((nat_lit 16777216), (nat_lit
  563018976989441)), ((nat_lit 16777216), (nat_lit 17660922372353)), ((nat_lit 16777216), (nat_lit
  4521260836004097)), ((nat_lit 16777216), (nat_lit 299136185344257)), ((nat_lit 16777216),
  (nat_lit 35253393699073)), ((nat_lit 16777216), (nat_lit 1168249004288)), ((nat_lit 16777216),
  (nat_lit 4504768162636032)), ((nat_lit 16777216), (nat_lit 282643511976192)), ((nat_lit
  16777216), (nat_lit 18760720331008)), ((nat_lit 16777216), (nat_lit 76561193666347281)),
  ((nat_lit 16777216), (nat_lit 81064793579979025)), ((nat_lit 16777216), (nat_lit
  72339069015687441)), ((nat_lit 16777216), (nat_lit 76842668929319185)), ((nat_lit 16777216),
  (nat_lit 72620544278659345)), ((nat_lit 16777216), (nat_lit 72075186224042257)), ((nat_lit
  16777216), (nat_lit 76578786137674001)), ((nat_lit 16777216), (nat_lit 72356661487014161)),
  ((nat_lit 16777216), (nat_lit 72092778695368977)), ((nat_lit 16777216), (nat_lit
  72058693550674192)), ((nat_lit 16777216), (nat_lit 76562293464305936)), ((nat_lit 16777216),
  (nat_lit 72340168813646096)), ((nat_lit 16777216), (nat_lit 72076286022000912)), ((nat_lit
  16777216), (nat_lit 72057662757474817)), ((nat_lit 16777216), (nat_lit 76561262671106561)),
  ((nat_lit 16777216), (nat_lit 72339138020446721)), ((nat_lit 16777216), (nat_lit
  72075255228801537)), ((nat_lit 16777216), (nat_lit 72058762555433472)), ((nat_lit 16777216),
  (nat_lit 148618787972776465)), ((nat_lit 16777216), (nat_lit 144396663322116625)), ((nat_lit
  16777216), (nat_lit 144132780530471441)), ((nat_lit 16777216), (nat_lit 144116287857103376)),
  ((nat_lit 16777216), (nat_lit 144115257063904001)), ((nat_lit 33554432), (nat_lit
  4503599646249233)), ((nat_lit 33554432), (nat_lit 9007199559880977)), ((nat_lit 33554432),
  (nat_lit 281474995589393)), ((nat_lit 33554432), (nat_lit 4785074909221137)), ((nat_lit
  33554432), (nat_lit 562950258561297)), ((nat_lit 33554432), (nat_lit 17592203944209)), ((nat_lit
  33554432), (nat_lit 4521192117575953)), ((nat_lit 33554432), (nat_lit 299067466916113)),
  ((nat_lit 33554432), (nat_lit 35184675270929)), ((nat_lit 33554432), (nat_lit 1099530576144)),
  ((nat_lit 33554432), (nat_lit 4504699444207888)), ((nat_lit 33554432), (nat_lit
  282574793548048)), ((nat_lit 33554432), (nat_lit 18692001902864)), ((nat_lit 33554432), (nat_lit
  68737376769)), ((nat_lit 33554432), (nat_lit 4503668651008513)), ((nat_lit 33554432), (nat_lit
  281544000348673)), ((nat_lit 33554432), (nat_lit 17661208703489)), ((nat_lit 33554432), (nat_lit
  1168535335424)), ((nat_lit 33554432), (nat_lit 72057594039046673)), ((nat_lit 33554432),
  (nat_lit 76561193952678417)), ((nat_lit 33554432), (nat_lit 72339069302018577)), ((nat_lit
  33554432), (nat_lit 72075186510373393)), ((nat_lit 33554432), (nat_lit 72058693837005328)),
  ((nat_lit 33554432), (nat_lit 72057663043805953)), ((nat_lit 33554432), (nat_lit
  144115188345475857)), ((nat_lit 50331648), (nat_lit 18948625)), ((nat_lit 50331648), (nat_lit
  4503599932580369)), ((nat_lit 50331648), (nat_lit 281475281920529)), ((nat_lit 50331648),
  (nat_lit 17592490275345)), ((nat_lit 50331648), (nat_lit 1099816907280)), ((nat_lit 50331648),
  (nat_lit 69023707905)), ((nat_lit 50331648), (nat_lit 72057594325377809)), ((nat_lit 67108864),
  (nat_lit 305279761))]
/-- The packed raises of the exponents of numerators. -/
def Et48 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 4521191831244817)), ((nat_lit 16777216),
  (nat_lit
  9024791744876561)), ((nat_lit 16777216), (nat_lit 299067180584977)), ((nat_lit 16777216),
  (nat_lit 4802667094216721)), ((nat_lit 16777216), (nat_lit 580542443556881)), ((nat_lit
  16777216), (nat_lit 4538784302571537)), ((nat_lit 16777216), (nat_lit 316659651911697)),
  ((nat_lit 16777216), (nat_lit 4504699157876752)), ((nat_lit 16777216), (nat_lit
  9008299071508496)), ((nat_lit 16777216), (nat_lit 282574507216912)), ((nat_lit 16777216),
  (nat_lit 4786174420848656)), ((nat_lit 16777216), (nat_lit 564049770188816)), ((nat_lit
  16777216), (nat_lit 18691715571728)), ((nat_lit 16777216), (nat_lit 4522291629203472)),
  ((nat_lit 16777216), (nat_lit 300166978543632)), ((nat_lit 16777216), (nat_lit 36284186898448)),
  ((nat_lit 16777216), (nat_lit 4503668364677377)), ((nat_lit 16777216), (nat_lit
  9007268278309121)), ((nat_lit 16777216), (nat_lit 281543714017537)), ((nat_lit 16777216),
  (nat_lit 4785143627649281)), ((nat_lit 16777216), (nat_lit 563018976989441)), ((nat_lit
  16777216), (nat_lit 17660922372353)), ((nat_lit 16777216), (nat_lit 4521260836004097)),
  ((nat_lit 16777216), (nat_lit 299136185344257)), ((nat_lit 16777216), (nat_lit 35253393699073)),
  ((nat_lit 16777216), (nat_lit 1168249004288)), ((nat_lit 16777216), (nat_lit 4504768162636032)),
  ((nat_lit 16777216), (nat_lit 282643511976192)), ((nat_lit 16777216), (nat_lit 18760720331008)),
  ((nat_lit 16777216), (nat_lit 76561193666347281)), ((nat_lit 16777216), (nat_lit
  81064793579979025)), ((nat_lit 16777216), (nat_lit 72339069015687441)), ((nat_lit 16777216),
  (nat_lit 76842668929319185)), ((nat_lit 16777216), (nat_lit 72620544278659345)), ((nat_lit
  16777216), (nat_lit 72075186224042257)), ((nat_lit 16777216), (nat_lit 76578786137674001)),
  ((nat_lit 16777216), (nat_lit 72356661487014161)), ((nat_lit 16777216), (nat_lit
  72092778695368977)), ((nat_lit 16777216), (nat_lit 72058693550674192)), ((nat_lit 16777216),
  (nat_lit 76562293464305936)), ((nat_lit 16777216), (nat_lit 72340168813646096)), ((nat_lit
  16777216), (nat_lit 72076286022000912)), ((nat_lit 16777216), (nat_lit 72057662757474817)),
  ((nat_lit 16777216), (nat_lit 76561262671106561)), ((nat_lit 16777216), (nat_lit
  72339138020446721)), ((nat_lit 16777216), (nat_lit 72075255228801537)), ((nat_lit 16777216),
  (nat_lit 72058762555433472)), ((nat_lit 16777216), (nat_lit 148618787972776465)), ((nat_lit
  16777216), (nat_lit 144396663322116625)), ((nat_lit 16777216), (nat_lit 144132780530471441)),
  ((nat_lit 16777216), (nat_lit 144116287857103376)), ((nat_lit 16777216), (nat_lit
  144115257063904001)), ((nat_lit 33554432), (nat_lit 4503599646249233)), ((nat_lit 33554432),
  (nat_lit 9007199559880977)), ((nat_lit 33554432), (nat_lit 281474995589393)), ((nat_lit
  33554432), (nat_lit 4785074909221137)), ((nat_lit 33554432), (nat_lit 562950258561297)),
  ((nat_lit 33554432), (nat_lit 17592203944209)), ((nat_lit 33554432), (nat_lit
  4521192117575953)), ((nat_lit 33554432), (nat_lit 299067466916113)), ((nat_lit 33554432),
  (nat_lit 35184675270929)), ((nat_lit 33554432), (nat_lit 1099530576144)), ((nat_lit 33554432),
  (nat_lit 4504699444207888)), ((nat_lit 33554432), (nat_lit 282574793548048)), ((nat_lit
  33554432), (nat_lit 18692001902864)), ((nat_lit 33554432), (nat_lit 68737376769)), ((nat_lit
  33554432), (nat_lit 4503668651008513)), ((nat_lit 33554432), (nat_lit 281544000348673)),
  ((nat_lit 33554432), (nat_lit 17661208703489)), ((nat_lit 33554432), (nat_lit 1168535335424)),
  ((nat_lit 33554432), (nat_lit 72057594039046673)), ((nat_lit 33554432), (nat_lit
  76561193952678417)), ((nat_lit 33554432), (nat_lit 72339069302018577)), ((nat_lit 33554432),
  (nat_lit 72075186510373393)), ((nat_lit 33554432), (nat_lit 72058693837005328)), ((nat_lit
  33554432), (nat_lit 72057663043805953)), ((nat_lit 33554432), (nat_lit 144115188345475857)),
  ((nat_lit 50331648), (nat_lit 18948625)), ((nat_lit 50331648), (nat_lit 4503599932580369)),
  ((nat_lit 50331648), (nat_lit 281475281920529)), ((nat_lit 50331648), (nat_lit 17592490275345)),
  ((nat_lit 50331648), (nat_lit 1099816907280)), ((nat_lit 50331648), (nat_lit 69023707905)),
  ((nat_lit 50331648), (nat_lit 72057594325377809)), ((nat_lit 67108864), (nat_lit 305279761))]
/-- The rows as pairs of natural numbers. -/
def V48 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C48 : Cols := ⟨[(nat_lit 1361129467683752646109424483219823132672), (nat_lit
  1329227995783708128829860553030631424), (nat_lit 1298074213425962832061317511118848), (nat_lit
  1267649392484155456090038861823), (nat_lit 1236732295210308968328985600), (nat_lit
  1393796574908163945138237164047710343397376), (nat_lit 4832159196625255246332929), (nat_lit
  1181745669222511411200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 4503599913631744), (nat_lit 281475262971904),
  (nat_lit 17592471326720), (nat_lit 1099797958655), (nat_lit 69004759280), (nat_lit
  72057594306429184), (nat_lit 0), (nat_lit 286331136)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 840044783), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
