/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 61 to 61 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 61: 6 lines -/

/-- The exponents of the class 61. -/
noncomputable def A61 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 289), (nat_lit
  529), (nat_lit 4113), (nat_lit 4114),
  (nat_lit 4129), (nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit 4369), (nat_lit 4384),
  (nat_lit 4609), (nat_lit 4624), (nat_lit 8209), (nat_lit 8449), (nat_lit 8464), (nat_lit 65553),
  (nat_lit 65554), (nat_lit 65569), (nat_lit 65808), (nat_lit 65809), (nat_lit 65824), (nat_lit
  66064), (nat_lit 69633), (nat_lit 69634), (nat_lit 69649), (nat_lit 69888), (nat_lit 69889),
  (nat_lit 69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73984), (nat_lit 131089), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135424), (nat_lit 1048593), (nat_lit 1048594), (nat_lit
  1048609), (nat_lit 1048833), (nat_lit 1048834), (nat_lit 1048849), (nat_lit 1049089), (nat_lit
  1052688), (nat_lit 1052689), (nat_lit 1052704), (nat_lit 1052928), (nat_lit 1052929), (nat_lit
  1052944), (nat_lit 1053184), (nat_lit 1056784), (nat_lit 1057024), (nat_lit 1114113), (nat_lit
  1114114), (nat_lit 1114128), (nat_lit 1114129), (nat_lit 1114144), (nat_lit 1114368), (nat_lit
  1114369), (nat_lit 1114384), (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118209), (nat_lit
  1118224), (nat_lit 1118464), (nat_lit 1122304), (nat_lit 1179649), (nat_lit 1179664), (nat_lit
  1179904), (nat_lit 1183744), (nat_lit 2097169), (nat_lit 2097409), (nat_lit 2101264), (nat_lit
  2101504), (nat_lit 2162689), (nat_lit 2162704), (nat_lit 2162944), (nat_lit 2166784)].map (digsK
  6)
/-- The exponents of the class 61 with the total power of the variables off the face, packed. -/
def tE61 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 273) (nat_lit 0) .leaf)
  (nat_lit 274) (nat_lit 0) .leaf) (nat_lit 289) (nat_lit 0) (.node (.node .leaf (nat_lit 529)
  (nat_lit 0) .leaf) (nat_lit 4113) (nat_lit 0) .leaf)) (nat_lit 4114) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 4129) (nat_lit 0) .leaf) (nat_lit 4353) (nat_lit 0) .leaf) (nat_lit 4354)
  (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf))) (nat_lit 4369) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 4609) (nat_lit 0) .leaf)
  (nat_lit 4624) (nat_lit 0) (.node (.node .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 8449)
  (nat_lit 0) .leaf)) (nat_lit 8464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 65553)
  (nat_lit 0) .leaf) (nat_lit 65554) (nat_lit 0) .leaf) (nat_lit 65569) (nat_lit 0) (.node .leaf
  (nat_lit 65808) (nat_lit 0) .leaf)))) (nat_lit 65809) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit
  69633) (nat_lit 0) (.node (.node .leaf (nat_lit 69634) (nat_lit 0) .leaf) (nat_lit 69649)
  (nat_lit 0) .leaf)) (nat_lit 69888) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69889)
  (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf
  (nat_lit 73729) (nat_lit 0) .leaf))) (nat_lit 73984) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 131089) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit 135169)
  (nat_lit 0) (.node (.node .leaf (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1048593) (nat_lit
  0) .leaf)) (nat_lit 1048594) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048609) (nat_lit
  0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) (.node .leaf
  (nat_lit 1048849) (nat_lit 0) .leaf))))) (nat_lit 1049089) (nat_lit 0) (.node (.node (.node
  (.node (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0)
  .leaf) (nat_lit 1052704) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf)
  (nat_lit 1052929) (nat_lit 0) .leaf)) (nat_lit 1052944) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit 1057024)
  (nat_lit 0) (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf))) (nat_lit 1114114) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129)
  (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) (.node (.node .leaf (nat_lit 1114368) (nat_lit
  0) .leaf) (nat_lit 1114369) (nat_lit 0) .leaf)) (nat_lit 1114384) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit
  1118209) (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf)))) (nat_lit 1118464)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf)
  (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node (.node .leaf (nat_lit
  1179904) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0) .leaf)) (nat_lit 2097169) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0)
  .leaf) (nat_lit 2101504) (nat_lit 0) (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf)))
  (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2162944) (nat_lit 0)
  .leaf) (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 16777233) (nat_lit 0) (.node .leaf (nat_lit
  16777234) (nat_lit 0) .leaf)) (nat_lit 16777249) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  16777473) (nat_lit 0) .leaf) (nat_lit 16777474) (nat_lit 0) .leaf) (nat_lit 16777488) (nat_lit
  0) (.node .leaf (nat_lit 16777489) (nat_lit 0) .leaf)))))) (nat_lit 16777504) (nat_lit 0) (.node
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 16777729) (nat_lit 0) .leaf) (nat_lit
  16777744) (nat_lit 0) .leaf) (nat_lit 16781313) (nat_lit 0) (.node (.node .leaf (nat_lit
  16781314) (nat_lit 0) .leaf) (nat_lit 16781328) (nat_lit 0) .leaf)) (nat_lit 16781329) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit 16781568) (nat_lit
  0) .leaf) (nat_lit 16781569) (nat_lit 0) (.node .leaf (nat_lit 16781584) (nat_lit 0) .leaf)))
  (nat_lit 16781824) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 16785409) (nat_lit 0)
  .leaf) (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16785664) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16842753) (nat_lit 0) .leaf) (nat_lit 16842754) (nat_lit 0) .leaf)) (nat_lit 16842768)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842769) (nat_lit 0) .leaf) (nat_lit 16842784)
  (nat_lit 0) .leaf) (nat_lit 16843008) (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0)
  .leaf)))) (nat_lit 16843024) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  16843264) (nat_lit 0) .leaf) (nat_lit 16846848) (nat_lit 0) .leaf) (nat_lit 16846849) (nat_lit
  0) (.node (.node .leaf (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0)
  .leaf)) (nat_lit 16850944) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16908289) (nat_lit 0)
  .leaf) (nat_lit 16908304) (nat_lit 0) .leaf) (nat_lit 16908544) (nat_lit 0) (.node .leaf
  (nat_lit 16912384) (nat_lit 0) .leaf))) (nat_lit 17825793) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 17825794) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) .leaf)
  (nat_lit 17825809) (nat_lit 0) (.node .leaf (nat_lit 17825824) (nat_lit 0) .leaf)) (nat_lit
  17826048) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 17826049) (nat_lit 0) .leaf) (nat_lit
  17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) (.node .leaf (nat_lit 17829888)
  (nat_lit 0) .leaf))))) (nat_lit 17829889) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 17829904) (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) .leaf) (nat_lit
  17833984) (nat_lit 0) (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit
  17891329) (nat_lit 0) .leaf)) (nat_lit 17891344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  17891584) (nat_lit 0) .leaf) (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 17956864) (nat_lit
  0) (.node .leaf (nat_lit 18874369) (nat_lit 0) .leaf))) (nat_lit 18874384) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit 18878464) (nat_lit 0)
  .leaf) (nat_lit 18939904) (nat_lit 0) (.node (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf)
  (nat_lit 33554434) (nat_lit 0) .leaf)) (nat_lit 33554448) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 33554449) (nat_lit 0) .leaf) (nat_lit 33554464) (nat_lit 0) .leaf) (nat_lit 33554688)
  (nat_lit 0) (.node .leaf (nat_lit 33554689) (nat_lit 0) .leaf)))) (nat_lit 33554704) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 33554944) (nat_lit 0) .leaf) (nat_lit
  33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node (.node .leaf (nat_lit
  33558544) (nat_lit 0) .leaf) (nat_lit 33562624) (nat_lit 0) .leaf)) (nat_lit 33619968) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 33619969) (nat_lit 0) .leaf) (nat_lit 33619984) (nat_lit
  0) .leaf) (nat_lit 33620224) (nat_lit 0) (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf)))
  (nat_lit 33685504) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 34603008) (nat_lit 0)
  .leaf) (nat_lit 34603009) (nat_lit 0) .leaf) (nat_lit 34603024) (nat_lit 0) (.node .leaf
  (nat_lit 34603264) (nat_lit 0) .leaf)) (nat_lit 34607104) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 34668544) (nat_lit 0) .leaf) (nat_lit 35651584) (nat_lit 0) .leaf) (nat_lit 50331648)
  (nat_lit 0) (.node .leaf (nat_lit 50331649) (nat_lit 0) .leaf)))))))
/-- The same exponents as lists. -/
noncomputable def E61 : List (List ℕ) := (keysK tE61).map (digsK 7)
/-- The rows of the class 61, with the losses. -/
def U61 : List (List ℤ) := [[0, 0, 1, 1, 1, 1, -1, 1], [0, 1, 0, 1, 0, 1, -1, 1], [0, 1, 1, 0, 1,
  0, -1, 1], [0, 1, 1, 1,
  1, 1, -2, 1], [1, 0, 0, 1, 1, 0, -1, 1], [1, 0, 1, 0, 0, 1, -1, 1], [1, 0, 1, 1, 1, 1, -2, 1],
  [1, 1, 0, 0, 1, 1, -1, 1], [1, 1, 0, 1, 1, 1, -2, 1], [1, 1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 1, 0,
  0, -1, 1], [1, 1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, 1, -3, 1], [-1,
  -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0,
  0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 61. -/
def S61 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 0, 3, 1],
  [0, 0, 0, 0, 3, 0, 1], [0, 0, 0, 3, 0, 0,
  1], [0, 0, 3, 0, 0, 0, 1], [0, 3, 0, 0, 0, 0, 1], [3, 0, 0, 0, 0, 0, 1]]), ([0, 1, 1, 1, 1, 1,
  -2, 1], [[1, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 2, 0, 1], [1, 0, 0, 2, 0, 0, 1], [1, 0, 2, 0, 0, 0,
  1], [1, 2, 0, 0, 0, 0, 1], [2, 0, 0, 0, 0, 2, 1], [2, 0, 0, 0, 2, 0, 1], [2, 0, 0, 2, 0, 0, 1],
  [2, 0, 2, 0, 0, 0, 1], [2, 2, 0, 0, 0, 0, 1]]), ([1, 0, 1, 1, 1, 1, -2, 1], [[0, 1, 0, 0, 0, 2,
  1], [0, 1, 0, 0, 2, 0, 1], [0, 1, 0, 2, 0, 0, 1], [0, 1, 2, 0, 0, 0, 1], [0, 2, 0, 0, 0, 2, 1],
  [0, 2, 0, 0, 2, 0, 1], [0, 2, 0, 2, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1], [1, 1, 0, 0, 0, 1, 1], [1,
  1, 0, 0, 1, 0, 1], [1, 1, 0, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0, 1]]), ([0, 0, 1, 1, 1, 1, -1, 1],
  [[1, 2, 0, 0, 0, 1, 1], [1, 2, 0, 0, 1, 0, 1], [1, 2, 0, 1, 0, 0, 1], [1, 2, 1, 0, 0, 0, 1], [2,
  1, 0, 0, 0, 1, 1], [2, 1, 0, 0, 1, 0, 1], [2, 1, 0, 1, 0, 0, 1], [2, 1, 1, 0, 0, 0, 1]]), ([1,
  1, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 2, 0, 1, 1], [0, 0, 0, 2, 1, 0, 1], [0, 0, 0, 3, 0, 1, 1], [0,
  0, 0, 3, 1, 0, 1], [0, 0, 2, 0, 0, 1, 1], [0, 0, 2, 0, 1, 0, 1], [0, 0, 3, 0, 0, 1, 1], [0, 0,
  3, 0, 1, 0, 1], [0, 1, 0, 3, 0, 0, 1], [0, 1, 3, 0, 0, 0, 1], [1, 0, 0, 3, 0, 0, 1], [1, 0, 3,
  0, 0, 0, 1]]), ([1, 1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 2, 2, 1], [0, 0,
  0, 2, 2, 0, 1], [0, 0, 2, 0, 2, 0, 1], [0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1,
  0, 1, 0, 1], [1, 0, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 1, 0, 1]]), ([1, 1, 1,
  1, 0, 0, -1, 1], [[0, 0, 0, 1, 0, 2, 1], [0, 0, 0, 1, 0, 3, 1], [0, 0, 0, 1, 1, 1, 1], [0, 0, 0,
  1, 2, 1, 1], [0, 0, 1, 0, 0, 2, 1], [0, 0, 1, 0, 0, 3, 1], [0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0,
  2, 1, 1], [0, 1, 0, 0, 0, 3, 1], [0, 1, 0, 0, 2, 1, 1], [1, 0, 0, 0, 0, 3, 1], [1, 0, 0, 0, 2,
  1, 1]]), ([0, 1, 0, 1, 0, 1, -1, 1], [[0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 1, 2, 0, 1], [0, 0, 2, 1,
  1, 0, 1], [0, 1, 1, 0, 2, 0, 1], [1, 0, 0, 1, 2, 0, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 1, 0,
  0, 1], [1, 0, 2, 1, 0, 0, 1], [1, 1, 0, 0, 2, 0, 1], [2, 0, 0, 0, 1, 1, 1], [2, 0, 0, 1, 1, 0,
  1], [2, 0, 1, 0, 0, 1, 1], [2, 0, 1, 1, 0, 0, 1]]), ([1, 1, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 1, 0,
  1, 1], [0, 0, 2, 0, 0, 2, 1], [0, 0, 2, 0, 1, 1, 1], [0, 0, 2, 1, 0, 1, 1], [0, 1, 1, 0, 0, 1,
  1], [0, 1, 1, 1, 0, 0, 1], [0, 1, 2, 0, 1, 0, 1], [0, 1, 2, 1, 0, 0, 1], [1, 0, 2, 0, 0, 1, 1],
  [1, 1, 2, 0, 0, 0, 1]]), ([1, 0, 0, 1, 1, 0, -1, 1], [[0, 0, 1, 0, 1, 2, 1], [0, 1, 0, 0, 1, 2,
  1], [0, 1, 0, 1, 0, 1, 1], [0, 2, 0, 0, 1, 1, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1],
  [0, 2, 1, 1, 0, 0, 1]]), ([1, 1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 2, 0, 2,
  1], [0, 0, 1, 1, 0, 2, 1], [0, 1, 0, 1, 0, 2, 1], [1, 0, 0, 0, 1, 2, 1], [1, 0, 0, 1, 0, 1, 1],
  [1, 0, 1, 0, 0, 2, 1], [1, 1, 0, 0, 0, 2, 1]]), ([0, 1, 1, 0, 1, 0, -1, 1], [[0, 0, 1, 2, 0, 1,
  1], [1, 0, 1, 2, 0, 0, 1]]), ([1, 1, 1, 0, 1, 1, -2, 1], [[0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 2, 1,
  0, 1], [0, 1, 0, 2, 0, 1, 1], [0, 1, 1, 2, 0, 0, 1], [1, 0, 0, 2, 1, 0, 1], [1, 1, 0, 2, 0, 0,
  1]]), ([1, 0, 1, 0, 0, 1, -1, 1], [])]
theorem ok61 : FacetFamily.Ok 6 (A61.map fun a => (a, 1)) U61 ![50, 50, 50, 50, 50, 50] 79 4 S61 :=
  by decide +kernel
/-- The facet family of the class 61. -/
noncomputable def F61 : FacetFamily 6 := FacetFamily.ofCheck (A61.map fun a => (a, 1)) U61 _ _ 4
  S61 ok61
/-- The packed raises of the exponents. -/
def As61 : List ℕ := [(nat_lit 1289206050124748318310656), (nat_lit 2498131874543217095540992),
  (nat_lit
  1364763918654502226366992), (nat_lit 1293928421411453002584577), (nat_lit
  1284778831546993600430096), (nat_lit 2493704655965462377660432), (nat_lit
  1360336700076747508486432), (nat_lit 1213943334303944376647681), (nat_lit
  2422869158722413153878017), (nat_lit 80575378415229507473681), (nat_lit
  1289501202833698284704017), (nat_lit 156133246944983415530017), (nat_lit
  1218665705590649060921602), (nat_lit 85297749701934191747602), (nat_lit
  1285073984255943566823457), (nat_lit 1214238487012894343041042), (nat_lit
  80870531124179473867042), (nat_lit 1284502130367265247396096), (nat_lit
  2493427954785734024626432), (nat_lit 1360059998897019155452432), (nat_lit
  80298677235501154439681), (nat_lit 1289224501653969931670017), (nat_lit
  155856545765255062496017), (nat_lit 85021048522205838713602), (nat_lit
  1209239414546461305733121), (nat_lit 2418165238964930082963457), (nat_lit
  1284797283076215213789457), (nat_lit 5035961414697212776706), (nat_lit
  1213961785833165990007042), (nat_lit 80593829944451120833042), (nat_lit 9758332701401897050627),
  (nat_lit 1209534567255411272126482), (nat_lit 5331114123647179170067), (nat_lit
  1284520581896486860755457), (nat_lit 80317128764722767799042), (nat_lit
  1209257866075682919092482), (nat_lit 5054412943918826136067), (nat_lit
  1284484836280813355008016), (nat_lit 2493410660699282132238352), (nat_lit
  1360042704810567263064352), (nat_lit 1213649339037764131225601), (nat_lit
  2422575163456232908455937), (nat_lit 1289207207567518039281937), (nat_lit
  1218371710324468815499522), (nat_lit 75854164571294544171041), (nat_lit
  1284779988989763321401377), (nat_lit 151412033101048452227377), (nat_lit
  5018667328245320388626), (nat_lit 1213944491746714097618962), (nat_lit 80576535857999228444962),
  (nat_lit 9741038614950004662547), (nat_lit 76149317280244510564402), (nat_lit
  5313820037195286781987), (nat_lit 1208945419280281060311041), (nat_lit
  2417871243698749837541377), (nat_lit 75577463391566191137041), (nat_lit
  1284503287810034968367377), (nat_lit 151135331921320099193377), (nat_lit
  4741966148516967354626), (nat_lit 1213667790566985744584962), (nat_lit 80299834678270875410962),
  (nat_lit 9464337435221651628547), (nat_lit 314747570762249474066), (nat_lit
  1209240571989231026704402), (nat_lit 75872616100516157530402), (nat_lit 5037118857466933747987),
  (nat_lit 609900279712215867427), (nat_lit 1208963870809502673670402), (nat_lit
  75595914920787804496402), (nat_lit 4760417677738580713987), (nat_lit 333199099983862833427),
  (nat_lit 1284485993723583075979297), (nat_lit 1213650496480533852196882), (nat_lit
  75855322014064265142322), (nat_lit 5019824771015041359907), (nat_lit 1208946576723050781282322),
  (nat_lit 75578620834335912108322), (nat_lit 4743123591286688325907), (nat_lit
  315905013531970445347)]
/-- The packed raises of all exponents. -/
def Es61 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1289206050124748318310656)), ((nat_lit 0),
  (nat_lit
  2498131874543217095540992)), ((nat_lit 0), (nat_lit 1364763918654502226366992)), ((nat_lit 0),
  (nat_lit 1293928421411453002584577)), ((nat_lit 0), (nat_lit 1284778831546993600430096)),
  ((nat_lit 0), (nat_lit 2493704655965462377660432)), ((nat_lit 0), (nat_lit
  1360336700076747508486432)), ((nat_lit 0), (nat_lit 1213943334303944376647681)), ((nat_lit 0),
  (nat_lit 2422869158722413153878017)), ((nat_lit 0), (nat_lit 80575378415229507473681)),
  ((nat_lit 0), (nat_lit 1289501202833698284704017)), ((nat_lit 0), (nat_lit
  156133246944983415530017)), ((nat_lit 0), (nat_lit 1218665705590649060921602)), ((nat_lit 0),
  (nat_lit 85297749701934191747602)), ((nat_lit 0), (nat_lit 1285073984255943566823457)),
  ((nat_lit 0), (nat_lit 1214238487012894343041042)), ((nat_lit 0), (nat_lit
  80870531124179473867042)), ((nat_lit 0), (nat_lit 1284502130367265247396096)), ((nat_lit 0),
  (nat_lit 2493427954785734024626432)), ((nat_lit 0), (nat_lit 1360059998897019155452432)),
  ((nat_lit 0), (nat_lit 80298677235501154439681)), ((nat_lit 0), (nat_lit
  1289224501653969931670017)), ((nat_lit 0), (nat_lit 155856545765255062496017)), ((nat_lit 0),
  (nat_lit 85021048522205838713602)), ((nat_lit 0), (nat_lit 1209239414546461305733121)),
  ((nat_lit 0), (nat_lit 2418165238964930082963457)), ((nat_lit 0), (nat_lit
  1284797283076215213789457)), ((nat_lit 0), (nat_lit 5035961414697212776706)), ((nat_lit 0),
  (nat_lit 1213961785833165990007042)), ((nat_lit 0), (nat_lit 80593829944451120833042)),
  ((nat_lit 0), (nat_lit 9758332701401897050627)), ((nat_lit 0), (nat_lit
  1209534567255411272126482)), ((nat_lit 0), (nat_lit 5331114123647179170067)), ((nat_lit 0),
  (nat_lit 1284520581896486860755457)), ((nat_lit 0), (nat_lit 80317128764722767799042)),
  ((nat_lit 0), (nat_lit 1209257866075682919092482)), ((nat_lit 0), (nat_lit
  5054412943918826136067)), ((nat_lit 0), (nat_lit 1284484836280813355008016)), ((nat_lit 0),
  (nat_lit 2493410660699282132238352)), ((nat_lit 0), (nat_lit 1360042704810567263064352)),
  ((nat_lit 0), (nat_lit 1213649339037764131225601)), ((nat_lit 0), (nat_lit
  2422575163456232908455937)), ((nat_lit 0), (nat_lit 1289207207567518039281937)), ((nat_lit 0),
  (nat_lit 1218371710324468815499522)), ((nat_lit 0), (nat_lit 75854164571294544171041)),
  ((nat_lit 0), (nat_lit 1284779988989763321401377)), ((nat_lit 0), (nat_lit
  151412033101048452227377)), ((nat_lit 0), (nat_lit 5018667328245320388626)), ((nat_lit 0),
  (nat_lit 1213944491746714097618962)), ((nat_lit 0), (nat_lit 80576535857999228444962)),
  ((nat_lit 0), (nat_lit 9741038614950004662547)), ((nat_lit 0), (nat_lit
  76149317280244510564402)), ((nat_lit 0), (nat_lit 5313820037195286781987)), ((nat_lit 0),
  (nat_lit 1208945419280281060311041)), ((nat_lit 0), (nat_lit 2417871243698749837541377)),
  ((nat_lit 0), (nat_lit 75577463391566191137041)), ((nat_lit 0), (nat_lit
  1284503287810034968367377)), ((nat_lit 0), (nat_lit 151135331921320099193377)), ((nat_lit 0),
  (nat_lit 4741966148516967354626)), ((nat_lit 0), (nat_lit 1213667790566985744584962)), ((nat_lit
  0), (nat_lit 80299834678270875410962)), ((nat_lit 0), (nat_lit 9464337435221651628547)),
  ((nat_lit 0), (nat_lit 314747570762249474066)), ((nat_lit 0), (nat_lit
  1209240571989231026704402)), ((nat_lit 0), (nat_lit 75872616100516157530402)), ((nat_lit 0),
  (nat_lit 5037118857466933747987)), ((nat_lit 0), (nat_lit 609900279712215867427)), ((nat_lit 0),
  (nat_lit 1208963870809502673670402)), ((nat_lit 0), (nat_lit 75595914920787804496402)),
  ((nat_lit 0), (nat_lit 4760417677738580713987)), ((nat_lit 0), (nat_lit 333199099983862833427)),
  ((nat_lit 0), (nat_lit 1284485993723583075979297)), ((nat_lit 0), (nat_lit
  1213650496480533852196882)), ((nat_lit 0), (nat_lit 75855322014064265142322)), ((nat_lit 0),
  (nat_lit 5019824771015041359907)), ((nat_lit 0), (nat_lit 1208946576723050781282322)), ((nat_lit
  0), (nat_lit 75578620834335912108322)), ((nat_lit 0), (nat_lit 4743123591286688325907)),
  ((nat_lit 0), (nat_lit 315905013531970445347)), ((nat_lit 16777216), (nat_lit
  1284483683641883236565264)), ((nat_lit 16777216), (nat_lit 2493409508060352013795600)),
  ((nat_lit 16777216), (nat_lit 1360041552171637144621600)), ((nat_lit 16777216), (nat_lit
  1213648186398834012782849)), ((nat_lit 16777216), (nat_lit 2422574010817302790013185)),
  ((nat_lit 16777216), (nat_lit 80280230510119143608849)), ((nat_lit 16777216), (nat_lit
  1289206054928587920839185)), ((nat_lit 16777216), (nat_lit 155838099039873051665185)), ((nat_lit
  16777216), (nat_lit 1218370557685538697056770)), ((nat_lit 16777216), (nat_lit
  85002601796823827882770)), ((nat_lit 16777216), (nat_lit 1209220967821079294902289)), ((nat_lit
  16777216), (nat_lit 2418146792239548072132625)), ((nat_lit 16777216), (nat_lit
  75853011932364425728289)), ((nat_lit 16777216), (nat_lit 1284778836350833202958625)), ((nat_lit
  16777216), (nat_lit 151410880462118333784625)), ((nat_lit 16777216), (nat_lit
  5017514689315201945874)), ((nat_lit 16777216), (nat_lit 1213943339107783979176210)), ((nat_lit
  16777216), (nat_lit 80575383219069110002210)), ((nat_lit 16777216), (nat_lit
  9739885976019886219795)), ((nat_lit 16777216), (nat_lit 1209516120530029261295650)), ((nat_lit
  16777216), (nat_lit 76148164641314392121650)), ((nat_lit 16777216), (nat_lit
  5312667398265168339235)), ((nat_lit 16777216), (nat_lit 1208944266641350941868289)), ((nat_lit
  16777216), (nat_lit 2417870091059819719098625)), ((nat_lit 16777216), (nat_lit
  75576310752636072694289)), ((nat_lit 16777216), (nat_lit 1284502135171104849924625)), ((nat_lit
  16777216), (nat_lit 151134179282389980750625)), ((nat_lit 16777216), (nat_lit
  4740813509586848911874)), ((nat_lit 16777216), (nat_lit 1213666637928055626142210)), ((nat_lit
  16777216), (nat_lit 80298682039340756968210)), ((nat_lit 16777216), (nat_lit
  9463184796291533185795)), ((nat_lit 16777216), (nat_lit 313594931832131031314)), ((nat_lit
  16777216), (nat_lit 1209239419350300908261650)), ((nat_lit 16777216), (nat_lit
  75871463461586039087650)), ((nat_lit 16777216), (nat_lit 5035966218536815305235)), ((nat_lit
  16777216), (nat_lit 608747640782097424675)), ((nat_lit 16777216), (nat_lit
  1208962718170572555227650)), ((nat_lit 16777216), (nat_lit 75594762281857686053650)), ((nat_lit
  16777216), (nat_lit 4759265038808462271235)), ((nat_lit 16777216), (nat_lit
  332046461053744390675)), ((nat_lit 16777216), (nat_lit 1208926972554899049480209)), ((nat_lit
  16777216), (nat_lit 2417852796973367826710545)), ((nat_lit 16777216), (nat_lit
  75559016666184180306209)), ((nat_lit 16777216), (nat_lit 1284484841084652957536545)), ((nat_lit
  16777216), (nat_lit 151116885195938088362545)), ((nat_lit 16777216), (nat_lit
  4723519423134956523794)), ((nat_lit 16777216), (nat_lit 1213649343841603733754130)), ((nat_lit
  16777216), (nat_lit 80281387952888864580130)), ((nat_lit 16777216), (nat_lit
  9445890709839640797715)), ((nat_lit 16777216), (nat_lit 296300845380238643234)), ((nat_lit
  16777216), (nat_lit 1209222125263849015873570)), ((nat_lit 16777216), (nat_lit
  75854169375134146699570)), ((nat_lit 16777216), (nat_lit 5018672132084922917155)), ((nat_lit
  16777216), (nat_lit 591453554330205036595)), ((nat_lit 16777216), (nat_lit
  19599665651885609234)), ((nat_lit 16777216), (nat_lit 1208945424084120662839570)), ((nat_lit
  16777216), (nat_lit 75577468195405793665570)), ((nat_lit 16777216), (nat_lit
  4741970952356569883155)), ((nat_lit 16777216), (nat_lit 314752374601852002595)), ((nat_lit
  16777216), (nat_lit 38051194873498968595)), ((nat_lit 16777216), (nat_lit
  1208928129997668770451490)), ((nat_lit 16777216), (nat_lit 75560174108953901277490)), ((nat_lit
  16777216), (nat_lit 4724676865904677495075)), ((nat_lit 16777216), (nat_lit
  297458288149959614515)), ((nat_lit 16777216), (nat_lit 20757108421606580515)), ((nat_lit
  33554432), (nat_lit 1208925819915968931037457)), ((nat_lit 33554432), (nat_lit
  2417851644334437708267793)), ((nat_lit 33554432), (nat_lit 75557864027254061863457)), ((nat_lit
  33554432), (nat_lit 1284483688445722839093793)), ((nat_lit 33554432), (nat_lit
  151115732557007969919793)), ((nat_lit 33554432), (nat_lit 4722366784204838081042)), ((nat_lit
  33554432), (nat_lit 1213648191202673615311378)), ((nat_lit 33554432), (nat_lit
  80280235313958746137378)), ((nat_lit 33554432), (nat_lit 9444738070909522354963)), ((nat_lit
  33554432), (nat_lit 295148206450120200482)), ((nat_lit 33554432), (nat_lit
  1209220972624918897430818)), ((nat_lit 33554432), (nat_lit 75853016736204028256818)), ((nat_lit
  33554432), (nat_lit 590300915400086593843)), ((nat_lit 33554432), (nat_lit
  18447026721767166482)), ((nat_lit 33554432), (nat_lit 1208944271445190544396818)), ((nat_lit
  33554432), (nat_lit 75576315556475675222818)), ((nat_lit 33554432), (nat_lit
  4740818313426451440403)), ((nat_lit 33554432), (nat_lit 313599735671733559843)), ((nat_lit
  33554432), (nat_lit 36898555943380525843)), ((nat_lit 33554432), (nat_lit 1152940269874778402)),
  ((nat_lit 33554432), (nat_lit 1208926977358738652008738)), ((nat_lit 33554432), (nat_lit
  75559021470023782834738)), ((nat_lit 33554432), (nat_lit 4723524226974559052323)), ((nat_lit
  33554432), (nat_lit 296305649219841171763)), ((nat_lit 33554432), (nat_lit
  19604469491488137763)), ((nat_lit 33554432), (nat_lit 2310383039595749683)), ((nat_lit
  50331648), (nat_lit 301339756335650)), ((nat_lit 50331648), (nat_lit
  1208925824719808533565986))]
/-- The packed raises of the exponents of numerators. -/
def Et61 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 1284483683641883236565264)), ((nat_lit
  16777216), (nat_lit
  2493409508060352013795600)), ((nat_lit 16777216), (nat_lit 1360041552171637144621600)),
  ((nat_lit 16777216), (nat_lit 1213648186398834012782849)), ((nat_lit 16777216), (nat_lit
  2422574010817302790013185)), ((nat_lit 16777216), (nat_lit 80280230510119143608849)), ((nat_lit
  16777216), (nat_lit 1289206054928587920839185)), ((nat_lit 16777216), (nat_lit
  155838099039873051665185)), ((nat_lit 16777216), (nat_lit 1218370557685538697056770)), ((nat_lit
  16777216), (nat_lit 85002601796823827882770)), ((nat_lit 16777216), (nat_lit
  1209220967821079294902289)), ((nat_lit 16777216), (nat_lit 2418146792239548072132625)),
  ((nat_lit 16777216), (nat_lit 75853011932364425728289)), ((nat_lit 16777216), (nat_lit
  1284778836350833202958625)), ((nat_lit 16777216), (nat_lit 151410880462118333784625)), ((nat_lit
  16777216), (nat_lit 5017514689315201945874)), ((nat_lit 16777216), (nat_lit
  1213943339107783979176210)), ((nat_lit 16777216), (nat_lit 80575383219069110002210)), ((nat_lit
  16777216), (nat_lit 9739885976019886219795)), ((nat_lit 16777216), (nat_lit
  1209516120530029261295650)), ((nat_lit 16777216), (nat_lit 76148164641314392121650)), ((nat_lit
  16777216), (nat_lit 5312667398265168339235)), ((nat_lit 16777216), (nat_lit
  1208944266641350941868289)), ((nat_lit 16777216), (nat_lit 2417870091059819719098625)),
  ((nat_lit 16777216), (nat_lit 75576310752636072694289)), ((nat_lit 16777216), (nat_lit
  1284502135171104849924625)), ((nat_lit 16777216), (nat_lit 151134179282389980750625)), ((nat_lit
  16777216), (nat_lit 4740813509586848911874)), ((nat_lit 16777216), (nat_lit
  1213666637928055626142210)), ((nat_lit 16777216), (nat_lit 80298682039340756968210)), ((nat_lit
  16777216), (nat_lit 9463184796291533185795)), ((nat_lit 16777216), (nat_lit
  313594931832131031314)), ((nat_lit 16777216), (nat_lit 1209239419350300908261650)), ((nat_lit
  16777216), (nat_lit 75871463461586039087650)), ((nat_lit 16777216), (nat_lit
  5035966218536815305235)), ((nat_lit 16777216), (nat_lit 608747640782097424675)), ((nat_lit
  16777216), (nat_lit 1208962718170572555227650)), ((nat_lit 16777216), (nat_lit
  75594762281857686053650)), ((nat_lit 16777216), (nat_lit 4759265038808462271235)), ((nat_lit
  16777216), (nat_lit 332046461053744390675)), ((nat_lit 16777216), (nat_lit
  1208926972554899049480209)), ((nat_lit 16777216), (nat_lit 2417852796973367826710545)),
  ((nat_lit 16777216), (nat_lit 75559016666184180306209)), ((nat_lit 16777216), (nat_lit
  1284484841084652957536545)), ((nat_lit 16777216), (nat_lit 151116885195938088362545)), ((nat_lit
  16777216), (nat_lit 4723519423134956523794)), ((nat_lit 16777216), (nat_lit
  1213649343841603733754130)), ((nat_lit 16777216), (nat_lit 80281387952888864580130)), ((nat_lit
  16777216), (nat_lit 9445890709839640797715)), ((nat_lit 16777216), (nat_lit
  296300845380238643234)), ((nat_lit 16777216), (nat_lit 1209222125263849015873570)), ((nat_lit
  16777216), (nat_lit 75854169375134146699570)), ((nat_lit 16777216), (nat_lit
  5018672132084922917155)), ((nat_lit 16777216), (nat_lit 591453554330205036595)), ((nat_lit
  16777216), (nat_lit 19599665651885609234)), ((nat_lit 16777216), (nat_lit
  1208945424084120662839570)), ((nat_lit 16777216), (nat_lit 75577468195405793665570)), ((nat_lit
  16777216), (nat_lit 4741970952356569883155)), ((nat_lit 16777216), (nat_lit
  314752374601852002595)), ((nat_lit 16777216), (nat_lit 38051194873498968595)), ((nat_lit
  16777216), (nat_lit 1208928129997668770451490)), ((nat_lit 16777216), (nat_lit
  75560174108953901277490)), ((nat_lit 16777216), (nat_lit 4724676865904677495075)), ((nat_lit
  16777216), (nat_lit 297458288149959614515)), ((nat_lit 16777216), (nat_lit
  20757108421606580515)), ((nat_lit 33554432), (nat_lit 1208925819915968931037457)), ((nat_lit
  33554432), (nat_lit 2417851644334437708267793)), ((nat_lit 33554432), (nat_lit
  75557864027254061863457)), ((nat_lit 33554432), (nat_lit 1284483688445722839093793)), ((nat_lit
  33554432), (nat_lit 151115732557007969919793)), ((nat_lit 33554432), (nat_lit
  4722366784204838081042)), ((nat_lit 33554432), (nat_lit 1213648191202673615311378)), ((nat_lit
  33554432), (nat_lit 80280235313958746137378)), ((nat_lit 33554432), (nat_lit
  9444738070909522354963)), ((nat_lit 33554432), (nat_lit 295148206450120200482)), ((nat_lit
  33554432), (nat_lit 1209220972624918897430818)), ((nat_lit 33554432), (nat_lit
  75853016736204028256818)), ((nat_lit 33554432), (nat_lit 590300915400086593843)), ((nat_lit
  33554432), (nat_lit 18447026721767166482)), ((nat_lit 33554432), (nat_lit
  1208944271445190544396818)), ((nat_lit 33554432), (nat_lit 75576315556475675222818)), ((nat_lit
  33554432), (nat_lit 4740818313426451440403)), ((nat_lit 33554432), (nat_lit
  313599735671733559843)), ((nat_lit 33554432), (nat_lit 36898555943380525843)), ((nat_lit
  33554432), (nat_lit 1152940269874778402)), ((nat_lit 33554432), (nat_lit
  1208926977358738652008738)), ((nat_lit 33554432), (nat_lit 75559021470023782834738)), ((nat_lit
  33554432), (nat_lit 4723524226974559052323)), ((nat_lit 33554432), (nat_lit
  296305649219841171763)), ((nat_lit 33554432), (nat_lit 19604469491488137763)), ((nat_lit
  33554432), (nat_lit 2310383039595749683)), ((nat_lit 50331648), (nat_lit 301339756335650)),
  ((nat_lit 50331648), (nat_lit 1208925824719808533565986))]
/-- The rows as pairs of natural numbers. -/
def V61 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C61 : Cols := ⟨[(nat_lit 1606938044258990274149527977428021299330028991177303890329600),
  (nat_lit
  1569275433846668798524832442660613411850432207124113130496), (nat_lit
  1532495540864496424243433885845906903204897188215783425), (nat_lit
  1496577675234410473327430727568079931395294835508225), (nat_lit
  1461500244896786705720516406607142754147370008577), (nat_lit
  1425855257261817476319577694313679992016339969), (nat_lit
  5571100250176194395823868113011507389791231), (nat_lit
  1362459995022643153808389435034723943425)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1208925824418468777230336),
  (nat_lit 75557868529753908056336), (nat_lit 4722371286704684273921), (nat_lit
  295152708949966393361), (nat_lit 18451529221613359361), (nat_lit 1157442769720971281), (nat_lit
  0), (nat_lit 4803839602528529)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 14110179051249937), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
