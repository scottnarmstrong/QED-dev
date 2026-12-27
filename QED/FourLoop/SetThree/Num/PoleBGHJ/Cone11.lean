/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 32 to 33 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 32: 6 lines -/

/-- The exponents of the class 32. -/
noncomputable def A32 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69889), (nat_lit 69904), (nat_lit 73729),
  (nat_lit 73744), (nat_lit 1048833), (nat_lit 1048848), (nat_lit 1048864), (nat_lit 1049089),
  (nat_lit 1049104), (nat_lit 1052673), (nat_lit 1052688), (nat_lit 1052704), (nat_lit 1052929),
  (nat_lit 1052944), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114368), (nat_lit 1114384),
  (nat_lit 1114624), (nat_lit 1118208), (nat_lit 1118224), (nat_lit 1118464), (nat_lit 1122304),
  (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 32 with the total power of the variables off the face, packed. -/
def tE32 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf)) (nat_lit 66049)
  (nat_lit 0) (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf))) (nat_lit 69664) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) (.node .leaf
  (nat_lit 73729) (nat_lit 0) .leaf)) (nat_lit 73744) (nat_lit 0) (.node (.node .leaf (nat_lit
  1048833) (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) .leaf))) (nat_lit 1048864) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1049089) (nat_lit 0) .leaf) (nat_lit 1049104)
  (nat_lit 0) (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf)) (nat_lit 1052688) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0) .leaf))
  (nat_lit 1052944) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf)
  (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf)) (nat_lit
  1114384) (nat_lit 0) (.node (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208)
  (nat_lit 0) .leaf)))) (nat_lit 1118224) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) (.node .leaf (nat_lit
  2097409) (nat_lit 0) .leaf)) (nat_lit 2097424) (nat_lit 0) (.node (.node .leaf (nat_lit 2101249)
  (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit 2162944) (nat_lit 0)
  .leaf))) (nat_lit 2166784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777473) (nat_lit 0)
  .leaf) (nat_lit 16777488) (nat_lit 0) (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf))
  (nat_lit 16777729) (nat_lit 0) (.node (.node .leaf (nat_lit 16777744) (nat_lit 0) .leaf)
  (nat_lit 16781313) (nat_lit 0) .leaf))) (nat_lit 16781328) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 16781344) (nat_lit 0) .leaf) (nat_lit 16781569) (nat_lit 0) (.node .leaf
  (nat_lit 16781584) (nat_lit 0) .leaf)) (nat_lit 16785409) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) .leaf)) (nat_lit 16842768)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf) (nat_lit 16843008)
  (nat_lit 0) (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf)) (nat_lit 16843024) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16843264) (nat_lit 0) .leaf) (nat_lit 16846848) (nat_lit 0)
  .leaf))))) (nat_lit 16846849) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 16846864) (nat_lit 0) .leaf) (nat_lit 16847104) (nat_lit 0) (.node .leaf (nat_lit
  16850944) (nat_lit 0) .leaf)) (nat_lit 17825793) (nat_lit 0) (.node (.node .leaf (nat_lit
  17825808) (nat_lit 0) .leaf) (nat_lit 17825824) (nat_lit 0) (.node .leaf (nat_lit 17826048)
  (nat_lit 0) .leaf))) (nat_lit 17826049) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  17826064) (nat_lit 0) .leaf) (nat_lit 17826304) (nat_lit 0) (.node .leaf (nat_lit 17829888)
  (nat_lit 0) .leaf)) (nat_lit 17829889) (nat_lit 0) (.node (.node .leaf (nat_lit 17829904)
  (nat_lit 0) .leaf) (nat_lit 17830144) (nat_lit 0) .leaf))) (nat_lit 17833984) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891344) (nat_lit 0)
  (.node .leaf (nat_lit 17891584) (nat_lit 0) .leaf)) (nat_lit 17895424) (nat_lit 0) (.node (.node
  .leaf (nat_lit 18874369) (nat_lit 0) .leaf) (nat_lit 18874384) (nat_lit 0) .leaf)) (nat_lit
  18874624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18878464) (nat_lit 0) .leaf) (nat_lit
  18939904) (nat_lit 0) (.node .leaf (nat_lit 33554433) (nat_lit 0) .leaf)) (nat_lit 33554448)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554464) (nat_lit 0) .leaf) (nat_lit 33554688)
  (nat_lit 0) .leaf)))) (nat_lit 33554689) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 33554704) (nat_lit 0) .leaf) (nat_lit 33554944) (nat_lit 0) (.node .leaf (nat_lit
  33558528) (nat_lit 0) .leaf)) (nat_lit 33558529) (nat_lit 0) (.node (.node .leaf (nat_lit
  33558544) (nat_lit 0) .leaf) (nat_lit 33558784) (nat_lit 0) .leaf)) (nat_lit 33562624) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit
  0) (.node .leaf (nat_lit 33619984) (nat_lit 0) .leaf)) (nat_lit 33620224) (nat_lit 0) (.node
  (.node .leaf (nat_lit 33624064) (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) .leaf)))
  (nat_lit 34603009) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 34603024) (nat_lit 0)
  .leaf) (nat_lit 34603264) (nat_lit 0) (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf))
  (nat_lit 34668544) (nat_lit 0) (.node (.node .leaf (nat_lit 35651584) (nat_lit 0) .leaf)
  (nat_lit 50331648) (nat_lit 0) .leaf)) (nat_lit 50331649) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 50331664) (nat_lit 0) .leaf) (nat_lit 50331904) (nat_lit 0) (.node .leaf (nat_lit
  50335744) (nat_lit 0) .leaf)) (nat_lit 50397184) (nat_lit 0) (.node (.node .leaf (nat_lit
  51380224) (nat_lit 0) .leaf) (nat_lit 67108864) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E32 : List (List ℕ) := (keysK tE32).map (digsK 7)
/-- The rows of the class 32, with the losses. -/
def U32 : List (List ℤ) := [[-2, -1, 0, 0, -2, -1, 4], [-2, -1, 0, 0, 0, 0, 2], [0, 0, 0, 0, -1,
  0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 0, 0, -1, 1], [1, 1, 0, 0, 1, 0, -1, 1], [1, 1, 0, 0, 1, 1, -2, 1], [-1,
  -1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0,
  1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 32. -/
def S32 : List (List ℤ × List (List ℤ)) := [([-2, -1, 0, 0, -2, -1, 4], [[0, 0, 0, 0, 2, 0, 1],
  [0, 0, 0, 2, 2, 0, 1], [0, 0, 2, 0, 2, 0,
  1], [2, 0, 0, 0, 0, 0, 1], [2, 0, 0, 2, 0, 0, 1], [2, 0, 2, 0, 0, 0, 1]]), ([1, 1, 0, 0, 1, 1,
  -2, 1], [[0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 2, 0, 2, 1], [0, 0, 2, 0, 0, 2, 1], [0, 2, 0, 0, 0, 0,
  1], [0, 2, 0, 2, 0, 0, 1], [0, 2, 2, 0, 0, 0, 1]]), ([-2, -1, 0, 0, 0, 0, 2], [[0, 2, 0, 0, 0,
  2, 1], [0, 2, 0, 0, 1, 0, 1], [0, 2, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 0, 1], [1, 0, 0, 0, 0, 1,
  1], [1, 0, 0, 0, 0, 2, 1], [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 2, 0, 1, 1],
  [1, 0, 0, 2, 1, 0, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 2, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 1]]),
  ([0, 0, 0, 0, 1, 1, -1, 1], [[0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 2, 0, 1,
  1], [0, 1, 0, 2, 1, 0, 1], [0, 1, 2, 0, 0, 1, 1], [0, 1, 2, 0, 1, 0, 1], [0, 2, 0, 0, 0, 1, 1],
  [0, 2, 0, 1, 0, 1, 1], [0, 2, 1, 0, 0, 1, 1]]), ([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 1, 1, 2, 1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0,
  0, 2, 0, 1, 1, 1]]), ([1, 1, 0, 0, 1, 0, -1, 1], [[0, 1, 0, 0, 0, 3, 1]]), ([0, 0, 1, 1, 0, 0,
  -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2,
  1], [0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 0, 0, 2, 1], [0, 1, 1, 0, 1, 0, 1],
  [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 1, 0, 1], [1, 0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 0, 1]])]
theorem ok32 : FacetFamily.Ok 6 (A32.map fun a => (a, 1)) U32 ![12, 22, 26, 26, 21, 31] 37 4 S32 :=
  by decide +kernel
/-- The facet family of the class 32. -/
noncomputable def F32 : FacetFamily 6 := FacetFamily.ofCheck (A32.map fun a => (a, 1)) U32 _ _ 4
  S32 ok32
/-- The packed raises of the exponents. -/
def As32 : List ℕ := [(nat_lit 282578784354304), (nat_lit 18695993688081), (nat_lit
  36288197558272), (nat_lit
  283678296047616), (nat_lit 19795505381393), (nat_lit 281547992203264), (nat_lit 17665201537041),
  (nat_lit 35257405407232), (nat_lit 282647503896576), (nat_lit 18764713230353), (nat_lit
  281616711745536), (nat_lit 17733921079313), (nat_lit 4786174115709185), (nat_lit
  4522291325042962), (nat_lit 4539883528913153), (nat_lit 4787273627402497), (nat_lit
  4523390836736274), (nat_lit 4785143323558145), (nat_lit 4521260532891922), (nat_lit
  4538852736762113), (nat_lit 4786242835251457), (nat_lit 4522360044585234), (nat_lit
  4785212043100417), (nat_lit 4521329252434194), (nat_lit 4504703433969697), (nat_lit
  4522295637839888), (nat_lit 4505802945663009), (nat_lit 4503672641818657), (nat_lit
  4521264845688848), (nat_lit 4504772153511969), (nat_lit 4503741361360929), (nat_lit
  9289773759860992), (nat_lit 9025890969194769), (nat_lit 9288742967709952), (nat_lit
  9024860177043729), (nat_lit 9008303078121504), (nat_lit 9007272285970464)]
/-- The packed raises of all exponents. -/
def Es32 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 282578784354304)), ((nat_lit 0), (nat_lit
  18695993688081)), ((nat_lit
  0), (nat_lit 36288197558272)), ((nat_lit 0), (nat_lit 283678296047616)), ((nat_lit 0), (nat_lit
  19795505381393)), ((nat_lit 0), (nat_lit 281547992203264)), ((nat_lit 0), (nat_lit
  17665201537041)), ((nat_lit 0), (nat_lit 35257405407232)), ((nat_lit 0), (nat_lit
  282647503896576)), ((nat_lit 0), (nat_lit 18764713230353)), ((nat_lit 0), (nat_lit
  281616711745536)), ((nat_lit 0), (nat_lit 17733921079313)), ((nat_lit 0), (nat_lit
  4786174115709185)), ((nat_lit 0), (nat_lit 4522291325042962)), ((nat_lit 0), (nat_lit
  4539883528913153)), ((nat_lit 0), (nat_lit 4787273627402497)), ((nat_lit 0), (nat_lit
  4523390836736274)), ((nat_lit 0), (nat_lit 4785143323558145)), ((nat_lit 0), (nat_lit
  4521260532891922)), ((nat_lit 0), (nat_lit 4538852736762113)), ((nat_lit 0), (nat_lit
  4786242835251457)), ((nat_lit 0), (nat_lit 4522360044585234)), ((nat_lit 0), (nat_lit
  4785212043100417)), ((nat_lit 0), (nat_lit 4521329252434194)), ((nat_lit 0), (nat_lit
  4504703433969697)), ((nat_lit 0), (nat_lit 4522295637839888)), ((nat_lit 0), (nat_lit
  4505802945663009)), ((nat_lit 0), (nat_lit 4503672641818657)), ((nat_lit 0), (nat_lit
  4521264845688848)), ((nat_lit 0), (nat_lit 4504772153511969)), ((nat_lit 0), (nat_lit
  4503741361360929)), ((nat_lit 0), (nat_lit 9289773759860992)), ((nat_lit 0), (nat_lit
  9025890969194769)), ((nat_lit 0), (nat_lit 9288742967709952)), ((nat_lit 0), (nat_lit
  9024860177043729)), ((nat_lit 0), (nat_lit 9008303078121504)), ((nat_lit 0), (nat_lit
  9007272285970464)), ((nat_lit 16777216), (nat_lit 282574489452802)), ((nat_lit 16777216),
  (nat_lit 18691698786579)), ((nat_lit 16777216), (nat_lit 36283902656770)), ((nat_lit 16777216),
  (nat_lit 283674001146114)), ((nat_lit 16777216), (nat_lit 19791210479891)), ((nat_lit 16777216),
  (nat_lit 281543697301762)), ((nat_lit 16777216), (nat_lit 17660906635539)), ((nat_lit 16777216),
  (nat_lit 35253110505730)), ((nat_lit 16777216), (nat_lit 282643208995074)), ((nat_lit 16777216),
  (nat_lit 18760418328851)), ((nat_lit 16777216), (nat_lit 281612416844034)), ((nat_lit 16777216),
  (nat_lit 17729626177811)), ((nat_lit 16777216), (nat_lit 281479290556416)), ((nat_lit 16777216),
  (nat_lit 17596499890193)), ((nat_lit 16777216), (nat_lit 35188703760384)), ((nat_lit 16777216),
  (nat_lit 1103807713314)), ((nat_lit 16777216), (nat_lit 282578802249728)), ((nat_lit 16777216),
  (nat_lit 18696011583505)), ((nat_lit 16777216), (nat_lit 2203319406626)), ((nat_lit 16777216),
  (nat_lit 73015562274)), ((nat_lit 16777216), (nat_lit 281548010098688)), ((nat_lit 16777216),
  (nat_lit 17665219432465)), ((nat_lit 16777216), (nat_lit 1172527255586)), ((nat_lit 16777216),
  (nat_lit 141735104546)), ((nat_lit 16777216), (nat_lit 4785074621911297)), ((nat_lit 16777216),
  (nat_lit 4521191831245074)), ((nat_lit 16777216), (nat_lit 4538784035115265)), ((nat_lit
  16777216), (nat_lit 4504699139068195)), ((nat_lit 16777216), (nat_lit 4786174133604609)),
  ((nat_lit 16777216), (nat_lit 4522291342938386)), ((nat_lit 16777216), (nat_lit
  4505798650761507)), ((nat_lit 16777216), (nat_lit 4503668346917155)), ((nat_lit 16777216),
  (nat_lit 4785143341453569)), ((nat_lit 16777216), (nat_lit 4521260550787346)), ((nat_lit
  16777216), (nat_lit 4504767858610467)), ((nat_lit 16777216), (nat_lit 4503737066459427)),
  ((nat_lit 16777216), (nat_lit 4503603940171809)), ((nat_lit 16777216), (nat_lit
  4521196144042000)), ((nat_lit 16777216), (nat_lit 4504703451865121)), ((nat_lit 16777216),
  (nat_lit 4503672659714081)), ((nat_lit 16777216), (nat_lit 9288674266063104)), ((nat_lit
  16777216), (nat_lit 9024791475396881)), ((nat_lit 16777216), (nat_lit 9008298783220002)),
  ((nat_lit 16777216), (nat_lit 9007267991068962)), ((nat_lit 16777216), (nat_lit
  9007203584323616)), ((nat_lit 33554432), (nat_lit 281474995654914)), ((nat_lit 33554432),
  (nat_lit 17592204988691)), ((nat_lit 33554432), (nat_lit 35184408858882)), ((nat_lit 33554432),
  (nat_lit 1099512811812)), ((nat_lit 33554432), (nat_lit 282574507348226)), ((nat_lit 33554432),
  (nat_lit 18691716682003)), ((nat_lit 33554432), (nat_lit 2199024505124)), ((nat_lit 33554432),
  (nat_lit 68720660772)), ((nat_lit 33554432), (nat_lit 281543715197186)), ((nat_lit 33554432),
  (nat_lit 17660924530963)), ((nat_lit 33554432), (nat_lit 1168232354084)), ((nat_lit 33554432),
  (nat_lit 137440203044)), ((nat_lit 33554432), (nat_lit 4313915426)), ((nat_lit 33554432),
  (nat_lit 281479308451840)), ((nat_lit 33554432), (nat_lit 17596517785617)), ((nat_lit 33554432),
  (nat_lit 1103825608738)), ((nat_lit 33554432), (nat_lit 73033457698)), ((nat_lit 33554432),
  (nat_lit 4503599645270307)), ((nat_lit 33554432), (nat_lit 4785074639806721)), ((nat_lit
  33554432), (nat_lit 4521191849140498)), ((nat_lit 33554432), (nat_lit 4504699156963619)),
  ((nat_lit 33554432), (nat_lit 4503668364812579)), ((nat_lit 33554432), (nat_lit
  4503603958067233)), ((nat_lit 33554432), (nat_lit 9007199289422114)), ((nat_lit 50331648),
  (nat_lit 19013924)), ((nat_lit 50331648), (nat_lit 281475013550338)), ((nat_lit 50331648),
  (nat_lit 17592222884115)), ((nat_lit 50331648), (nat_lit 1099530707236)), ((nat_lit 50331648),
  (nat_lit 68738556196)), ((nat_lit 50331648), (nat_lit 4331810850)), ((nat_lit 50331648),
  (nat_lit 4503599663165731)), ((nat_lit 67108864), (nat_lit 36909348))]
/-- The packed raises of the exponents of numerators. -/
def Et32 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 282574489452802)), ((nat_lit 16777216),
  (nat_lit
  18691698786579)), ((nat_lit 16777216), (nat_lit 36283902656770)), ((nat_lit 16777216), (nat_lit
  283674001146114)), ((nat_lit 16777216), (nat_lit 19791210479891)), ((nat_lit 16777216), (nat_lit
  281543697301762)), ((nat_lit 16777216), (nat_lit 17660906635539)), ((nat_lit 16777216), (nat_lit
  35253110505730)), ((nat_lit 16777216), (nat_lit 282643208995074)), ((nat_lit 16777216), (nat_lit
  18760418328851)), ((nat_lit 16777216), (nat_lit 281612416844034)), ((nat_lit 16777216), (nat_lit
  17729626177811)), ((nat_lit 16777216), (nat_lit 281479290556416)), ((nat_lit 16777216), (nat_lit
  17596499890193)), ((nat_lit 16777216), (nat_lit 35188703760384)), ((nat_lit 16777216), (nat_lit
  1103807713314)), ((nat_lit 16777216), (nat_lit 282578802249728)), ((nat_lit 16777216), (nat_lit
  18696011583505)), ((nat_lit 16777216), (nat_lit 2203319406626)), ((nat_lit 16777216), (nat_lit
  73015562274)), ((nat_lit 16777216), (nat_lit 281548010098688)), ((nat_lit 16777216), (nat_lit
  17665219432465)), ((nat_lit 16777216), (nat_lit 1172527255586)), ((nat_lit 16777216), (nat_lit
  141735104546)), ((nat_lit 16777216), (nat_lit 4785074621911297)), ((nat_lit 16777216), (nat_lit
  4521191831245074)), ((nat_lit 16777216), (nat_lit 4538784035115265)), ((nat_lit 16777216),
  (nat_lit 4504699139068195)), ((nat_lit 16777216), (nat_lit 4786174133604609)), ((nat_lit
  16777216), (nat_lit 4522291342938386)), ((nat_lit 16777216), (nat_lit 4505798650761507)),
  ((nat_lit 16777216), (nat_lit 4503668346917155)), ((nat_lit 16777216), (nat_lit
  4785143341453569)), ((nat_lit 16777216), (nat_lit 4521260550787346)), ((nat_lit 16777216),
  (nat_lit 4504767858610467)), ((nat_lit 16777216), (nat_lit 4503737066459427)), ((nat_lit
  16777216), (nat_lit 4503603940171809)), ((nat_lit 16777216), (nat_lit 4521196144042000)),
  ((nat_lit 16777216), (nat_lit 4504703451865121)), ((nat_lit 16777216), (nat_lit
  4503672659714081)), ((nat_lit 16777216), (nat_lit 9288674266063104)), ((nat_lit 16777216),
  (nat_lit 9024791475396881)), ((nat_lit 16777216), (nat_lit 9008298783220002)), ((nat_lit
  16777216), (nat_lit 9007267991068962)), ((nat_lit 16777216), (nat_lit 9007203584323616)),
  ((nat_lit 33554432), (nat_lit 281474995654914)), ((nat_lit 33554432), (nat_lit 17592204988691)),
  ((nat_lit 33554432), (nat_lit 35184408858882)), ((nat_lit 33554432), (nat_lit 1099512811812)),
  ((nat_lit 33554432), (nat_lit 282574507348226)), ((nat_lit 33554432), (nat_lit 18691716682003)),
  ((nat_lit 33554432), (nat_lit 2199024505124)), ((nat_lit 33554432), (nat_lit 68720660772)),
  ((nat_lit 33554432), (nat_lit 281543715197186)), ((nat_lit 33554432), (nat_lit 17660924530963)),
  ((nat_lit 33554432), (nat_lit 1168232354084)), ((nat_lit 33554432), (nat_lit 137440203044)),
  ((nat_lit 33554432), (nat_lit 4313915426)), ((nat_lit 33554432), (nat_lit 281479308451840)),
  ((nat_lit 33554432), (nat_lit 17596517785617)), ((nat_lit 33554432), (nat_lit 1103825608738)),
  ((nat_lit 33554432), (nat_lit 73033457698)), ((nat_lit 33554432), (nat_lit 4503599645270307)),
  ((nat_lit 33554432), (nat_lit 4785074639806721)), ((nat_lit 33554432), (nat_lit
  4521191849140498)), ((nat_lit 33554432), (nat_lit 4504699156963619)), ((nat_lit 33554432),
  (nat_lit 4503668364812579)), ((nat_lit 33554432), (nat_lit 4503603958067233)), ((nat_lit
  33554432), (nat_lit 9007199289422114)), ((nat_lit 50331648), (nat_lit 19013924)), ((nat_lit
  50331648), (nat_lit 281475013550338)), ((nat_lit 50331648), (nat_lit 17592222884115)), ((nat_lit
  50331648), (nat_lit 1099530707236)), ((nat_lit 50331648), (nat_lit 68738556196)), ((nat_lit
  50331648), (nat_lit 4331810850)), ((nat_lit 50331648), (nat_lit 4503599663165731)), ((nat_lit
  67108864), (nat_lit 36909348))]
/-- The rows as pairs of natural numbers. -/
def V32 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 4)],
  [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], [(nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C32 : Cols := ⟨[(nat_lit 1329227995784914693466233747382728702), (nat_lit
  1298074214632527469559311184690175),
  (nat_lit 1267650599047637781878803529728), (nat_lit 1237938858693760656999448576), (nat_lit
  1207746382041317349785598), (nat_lit 1361129467683753852674059730515342131199), (nat_lit
  4720059512859940358148), (nat_lit 1154048505099059200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 281474994536414),
  (nat_lit 17592203870191), (nat_lit 1099511693312), (nat_lit 68719542272), (nat_lit 4312796926),
  (nat_lit 4503599644151807), (nat_lit 0), (nat_lit 17895424)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 34672348), (nat_lit 0)]⟩
/-! ### The class 33: 6 lines -/

/-- The exponents of the class 33. -/
noncomputable def A33 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 73729),
  (nat_lit 73744), (nat_lit 1048833), (nat_lit 1048834), (nat_lit 1048848), (nat_lit 1048849),
  (nat_lit 1048864), (nat_lit 1052673), (nat_lit 1052674), (nat_lit 1052688), (nat_lit 1052689),
  (nat_lit 1052704), (nat_lit 1056769), (nat_lit 1056784), (nat_lit 1114368), (nat_lit 1114369),
  (nat_lit 1114384), (nat_lit 1118208), (nat_lit 1118209), (nat_lit 1118224), (nat_lit 1122304),
  (nat_lit 2097409), (nat_lit 2097424), (nat_lit 2101249), (nat_lit 2101264), (nat_lit 2162944),
  (nat_lit 2166784)].map (digsK 6)
/-- The exponents of the class 33 with the total power of the variables off the face, packed. -/
def tE33 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf)) (nat_lit 65809)
  (nat_lit 0) (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  (.node .leaf (nat_lit 69634) (nat_lit 0) .leaf))) (nat_lit 69648) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf
  (nat_lit 73729) (nat_lit 0) .leaf)) (nat_lit 73744) (nat_lit 0) (.node (.node .leaf (nat_lit
  1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) .leaf))) (nat_lit 1048848) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1048864)
  (nat_lit 0) (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf)) (nat_lit 1052674) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) .leaf))
  (nat_lit 1052704) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf)
  (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf)) (nat_lit
  1114369) (nat_lit 0) (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1118208)
  (nat_lit 0) .leaf)))) (nat_lit 1118209) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) (.node .leaf (nat_lit
  2097409) (nat_lit 0) .leaf)) (nat_lit 2097424) (nat_lit 0) (.node (.node .leaf (nat_lit 2101249)
  (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit 2162944) (nat_lit 0)
  .leaf))) (nat_lit 2166784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16777473) (nat_lit 0)
  .leaf) (nat_lit 16777474) (nat_lit 0) (.node .leaf (nat_lit 16777488) (nat_lit 0) .leaf))
  (nat_lit 16777489) (nat_lit 0) (.node (.node .leaf (nat_lit 16777504) (nat_lit 0) .leaf)
  (nat_lit 16781313) (nat_lit 0) .leaf))) (nat_lit 16781314) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 16781328) (nat_lit 0) .leaf) (nat_lit 16781329) (nat_lit 0) (.node .leaf
  (nat_lit 16781344) (nat_lit 0) .leaf)) (nat_lit 16785409) (nat_lit 0) (.node (.node .leaf
  (nat_lit 16785424) (nat_lit 0) .leaf) (nat_lit 16842753) (nat_lit 0) .leaf)) (nat_lit 16842754)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 16842768) (nat_lit 0) .leaf) (nat_lit 16842769)
  (nat_lit 0) (.node .leaf (nat_lit 16842784) (nat_lit 0) .leaf)) (nat_lit 16843008) (nat_lit 0)
  (.node (.node .leaf (nat_lit 16843009) (nat_lit 0) .leaf) (nat_lit 16843024) (nat_lit 0)
  .leaf))))) (nat_lit 16846848) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 16846849) (nat_lit 0) .leaf) (nat_lit 16846864) (nat_lit 0) (.node .leaf (nat_lit
  16850944) (nat_lit 0) .leaf)) (nat_lit 17825793) (nat_lit 0) (.node (.node .leaf (nat_lit
  17825794) (nat_lit 0) .leaf) (nat_lit 17825808) (nat_lit 0) (.node .leaf (nat_lit 17825809)
  (nat_lit 0) .leaf))) (nat_lit 17825824) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  17826048) (nat_lit 0) .leaf) (nat_lit 17826049) (nat_lit 0) (.node .leaf (nat_lit 17826064)
  (nat_lit 0) .leaf)) (nat_lit 17829888) (nat_lit 0) (.node (.node .leaf (nat_lit 17829889)
  (nat_lit 0) .leaf) (nat_lit 17829904) (nat_lit 0) .leaf))) (nat_lit 17833984) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 17891328) (nat_lit 0) .leaf) (nat_lit 17891329) (nat_lit 0)
  (.node .leaf (nat_lit 17891344) (nat_lit 0) .leaf)) (nat_lit 17891584) (nat_lit 0) (.node (.node
  .leaf (nat_lit 17895424) (nat_lit 0) .leaf) (nat_lit 18874369) (nat_lit 0) .leaf)) (nat_lit
  18874384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 18874624) (nat_lit 0) .leaf) (nat_lit
  18878464) (nat_lit 0) (.node .leaf (nat_lit 18939904) (nat_lit 0) .leaf)) (nat_lit 33554433)
  (nat_lit 0) (.node (.node .leaf (nat_lit 33554434) (nat_lit 0) .leaf) (nat_lit 33554448)
  (nat_lit 0) .leaf)))) (nat_lit 33554449) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 33554464) (nat_lit 0) .leaf) (nat_lit 33554688) (nat_lit 0) (.node .leaf (nat_lit
  33554689) (nat_lit 0) .leaf)) (nat_lit 33554704) (nat_lit 0) (.node (.node .leaf (nat_lit
  33558528) (nat_lit 0) .leaf) (nat_lit 33558529) (nat_lit 0) (.node .leaf (nat_lit 33558544)
  (nat_lit 0) .leaf))) (nat_lit 33562624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  33619968) (nat_lit 0) .leaf) (nat_lit 33619969) (nat_lit 0) (.node .leaf (nat_lit 33619984)
  (nat_lit 0) .leaf)) (nat_lit 33620224) (nat_lit 0) (.node (.node .leaf (nat_lit 33624064)
  (nat_lit 0) .leaf) (nat_lit 34603008) (nat_lit 0) .leaf))) (nat_lit 34603009) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 34603024) (nat_lit 0) .leaf) (nat_lit 34603264) (nat_lit 0)
  (.node .leaf (nat_lit 34607104) (nat_lit 0) .leaf)) (nat_lit 34668544) (nat_lit 0) (.node (.node
  .leaf (nat_lit 35651584) (nat_lit 0) .leaf) (nat_lit 50331648) (nat_lit 0) .leaf)) (nat_lit
  50331649) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 50331664) (nat_lit 0) .leaf) (nat_lit
  50331904) (nat_lit 0) (.node .leaf (nat_lit 50335744) (nat_lit 0) .leaf)) (nat_lit 50397184)
  (nat_lit 0) (.node (.node .leaf (nat_lit 51380224) (nat_lit 0) .leaf) (nat_lit 67108864)
  (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E33 : List (List ℕ) := (keysK tE33).map (digsK 7)
/-- The rows of the class 33, with the losses. -/
def U33 : List (List ℤ) := [[0, 0, -2, -1, 0, 0, 2], [0, 0, 0, 0, -1, 0, 1], [0, 0, 0, 0, 1, 1,
  -1, 1], [0, 0, 1, 1, 0, 0,
  -1, 1], [1, 1, 0, 0, 1, 0, -1, 1], [1, 1, 0, 0, 1, 1, -2, 1], [-1, -1, -1, -1, -1, -1, 4], [0,
  0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0,
  0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 33. -/
def S33 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, -1, 0, 1], [[0, 0, 0, 0, 1, 0, 1], [0,
  0, 0, 0, 1, 3, 1], [0, 0, 0, 3, 1, 0, 1],
  [0, 0, 3, 0, 1, 0, 1], [0, 3, 0, 0, 1, 0, 1], [3, 0, 0, 0, 1, 0, 1]]), ([0, 0, 0, 0, 1, 1, -1,
  1], [[0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 0, 1, 1], [0, 0, 3, 0, 0, 1, 1], [0, 3, 0, 0, 0, 1, 1],
  [3, 0, 0, 0, 0, 1, 1]]), ([1, 1, 0, 0, 1, 0, -1, 1], [[0, 1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 3,
  1], [0, 1, 0, 2, 0, 1, 1], [0, 1, 2, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 3, 1],
  [1, 0, 0, 2, 0, 1, 1], [1, 0, 2, 0, 0, 1, 1]]), ([1, 1, 0, 0, 1, 1, -2, 1], [[0, 0, 0, 0, 1, 1,
  1], [0, 0, 0, 2, 1, 1, 1], [0, 0, 2, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 1], [0, 1, 0, 2, 1, 0, 1],
  [0, 1, 2, 0, 1, 0, 1], [1, 0, 0, 0, 1, 0, 1], [1, 0, 0, 2, 1, 0, 1], [1, 0, 2, 0, 1, 0, 1]]),
  ([0, 0, -2, -1, 0, 0, 2], [[0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 2, 1], [0, 1, 1, 0, 0, 1, 1],
  [0, 1, 1, 0, 0, 2, 1], [0, 1, 1, 0, 1, 0, 1], [0, 2, 1, 0, 0, 1, 1], [0, 2, 1, 0, 1, 0, 1], [1,
  0, 1, 0, 0, 1, 1], [1, 0, 1, 0, 0, 2, 1], [1, 0, 1, 0, 1, 0, 1], [2, 0, 1, 0, 0, 1, 1], [2, 0,
  1, 0, 1, 0, 1]]), ([0, 0, 1, 1, 0, 0, -1, 1], [[0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 1], [0,
  1, 0, 1, 0, 1, 1], [0, 1, 0, 1, 0, 2, 1], [0, 1, 0, 1, 1, 0, 1], [0, 2, 0, 1, 0, 1, 1], [0, 2,
  0, 1, 1, 0, 1], [1, 0, 0, 1, 0, 1, 1], [1, 0, 0, 1, 0, 2, 1], [1, 0, 0, 1, 1, 0, 1], [2, 0, 0,
  1, 0, 1, 1], [2, 0, 0, 1, 1, 0, 1]])]
theorem ok33 : FacetFamily.Ok 6 (A33.map fun a => (a, 1)) U33 ![22, 22, 16, 26, 21, 31] 37 4 S33 :=
  by decide +kernel
/-- The facet family of the class 33. -/
noncomputable def F33 : FacetFamily 6 := FacetFamily.ofCheck (A33.map fun a => (a, 1)) U33 _ _ 4
  S33 ok33
/-- The packed raises of the exponents. -/
def As33 : List ℕ := [(nat_lit 1104075096064), (nat_lit 2203587837952), (nat_lit 73282945024),
  (nat_lit
  1172795686912), (nat_lit 142003535872), (nat_lit 18691966173185), (nat_lit 19791478915073),
  (nat_lit 17661174022145), (nat_lit 18760686764033), (nat_lit 17729894612993), (nat_lit
  36284152221696), (nat_lit 35253360070656), (nat_lit 282578783305744), (nat_lit 283678296047632),
  (nat_lit 281547991154704), (nat_lit 282647503896592), (nat_lit 281616711745552), (nat_lit
  300166674382865), (nat_lit 301266187124753), (nat_lit 299135882231825), (nat_lit
  300235394973713), (nat_lit 299204602822673), (nat_lit 317758860431376), (nat_lit
  316728068280336), (nat_lit 281479540113664), (nat_lit 282579052855552), (nat_lit
  281548260704512), (nat_lit 299067431190785), (nat_lit 300166943932673), (nat_lit
  299136151781633), (nat_lit 316659617239296), (nat_lit 564053761065232), (nat_lit
  563022968914192), (nat_lit 581641652142353), (nat_lit 580610859991313), (nat_lit
  562954517873152), (nat_lit 580542408950273)]
/-- The packed raises of all exponents. -/
def Es33 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1104075096064)), ((nat_lit 0), (nat_lit
  2203587837952)), ((nat_lit 0),
  (nat_lit 73282945024)), ((nat_lit 0), (nat_lit 1172795686912)), ((nat_lit 0), (nat_lit
  142003535872)), ((nat_lit 0), (nat_lit 18691966173185)), ((nat_lit 0), (nat_lit
  19791478915073)), ((nat_lit 0), (nat_lit 17661174022145)), ((nat_lit 0), (nat_lit
  18760686764033)), ((nat_lit 0), (nat_lit 17729894612993)), ((nat_lit 0), (nat_lit
  36284152221696)), ((nat_lit 0), (nat_lit 35253360070656)), ((nat_lit 0), (nat_lit
  282578783305744)), ((nat_lit 0), (nat_lit 283678296047632)), ((nat_lit 0), (nat_lit
  281547991154704)), ((nat_lit 0), (nat_lit 282647503896592)), ((nat_lit 0), (nat_lit
  281616711745552)), ((nat_lit 0), (nat_lit 300166674382865)), ((nat_lit 0), (nat_lit
  301266187124753)), ((nat_lit 0), (nat_lit 299135882231825)), ((nat_lit 0), (nat_lit
  300235394973713)), ((nat_lit 0), (nat_lit 299204602822673)), ((nat_lit 0), (nat_lit
  317758860431376)), ((nat_lit 0), (nat_lit 316728068280336)), ((nat_lit 0), (nat_lit
  281479540113664)), ((nat_lit 0), (nat_lit 282579052855552)), ((nat_lit 0), (nat_lit
  281548260704512)), ((nat_lit 0), (nat_lit 299067431190785)), ((nat_lit 0), (nat_lit
  300166943932673)), ((nat_lit 0), (nat_lit 299136151781633)), ((nat_lit 0), (nat_lit
  316659617239296)), ((nat_lit 0), (nat_lit 564053761065232)), ((nat_lit 0), (nat_lit
  563022968914192)), ((nat_lit 0), (nat_lit 581641652142353)), ((nat_lit 0), (nat_lit
  580610859991313)), ((nat_lit 0), (nat_lit 562954517873152)), ((nat_lit 0), (nat_lit
  580542408950273)), ((nat_lit 16777216), (nat_lit 1103806664720)), ((nat_lit 16777216), (nat_lit
  2203319406608)), ((nat_lit 16777216), (nat_lit 73014513680)), ((nat_lit 16777216), (nat_lit
  1172527255568)), ((nat_lit 16777216), (nat_lit 141735104528)), ((nat_lit 16777216), (nat_lit
  18691697741841)), ((nat_lit 16777216), (nat_lit 19791210483729)), ((nat_lit 16777216), (nat_lit
  17660905590801)), ((nat_lit 16777216), (nat_lit 18760418332689)), ((nat_lit 16777216), (nat_lit
  17729626181649)), ((nat_lit 16777216), (nat_lit 36283883790352)), ((nat_lit 16777216), (nat_lit
  35253091639312)), ((nat_lit 16777216), (nat_lit 1099781243138)), ((nat_lit 16777216), (nat_lit
  2199293985026)), ((nat_lit 16777216), (nat_lit 68989092098)), ((nat_lit 16777216), (nat_lit
  1168501833986)), ((nat_lit 16777216), (nat_lit 137709682946)), ((nat_lit 16777216), (nat_lit
  4563472640)), ((nat_lit 16777216), (nat_lit 1104076214528)), ((nat_lit 16777216), (nat_lit
  73284063488)), ((nat_lit 16777216), (nat_lit 17592454549761)), ((nat_lit 16777216), (nat_lit
  18691967291649)), ((nat_lit 16777216), (nat_lit 17661175140609)), ((nat_lit 16777216), (nat_lit
  35184640598272)), ((nat_lit 16777216), (nat_lit 282574489452818)), ((nat_lit 16777216), (nat_lit
  283674002194706)), ((nat_lit 16777216), (nat_lit 281543697301778)), ((nat_lit 16777216),
  (nat_lit 282643210043666)), ((nat_lit 16777216), (nat_lit 281612417892626)), ((nat_lit
  16777216), (nat_lit 281479271682320)), ((nat_lit 16777216), (nat_lit 282578784424208)),
  ((nat_lit 16777216), (nat_lit 281547992273168)), ((nat_lit 16777216), (nat_lit
  299067162759441)), ((nat_lit 16777216), (nat_lit 300166675501329)), ((nat_lit 16777216),
  (nat_lit 299135883350289)), ((nat_lit 16777216), (nat_lit 316659348807952)), ((nat_lit
  16777216), (nat_lit 281475246260738)), ((nat_lit 16777216), (nat_lit 282574759002626)),
  ((nat_lit 16777216), (nat_lit 281543966851586)), ((nat_lit 16777216), (nat_lit
  281479541232128)), ((nat_lit 16777216), (nat_lit 299067432309249)), ((nat_lit 16777216),
  (nat_lit 564049467212306)), ((nat_lit 16777216), (nat_lit 563018675061266)), ((nat_lit
  16777216), (nat_lit 562954249441808)), ((nat_lit 16777216), (nat_lit 580542140518929)),
  ((nat_lit 16777216), (nat_lit 562950224020226)), ((nat_lit 33554432), (nat_lit 1099512811794)),
  ((nat_lit 33554432), (nat_lit 2199025553682)), ((nat_lit 33554432), (nat_lit 68720660754)),
  ((nat_lit 33554432), (nat_lit 1168233402642)), ((nat_lit 33554432), (nat_lit 137441251602)),
  ((nat_lit 33554432), (nat_lit 4295041296)), ((nat_lit 33554432), (nat_lit 1103807783184)),
  ((nat_lit 33554432), (nat_lit 73015632144)), ((nat_lit 33554432), (nat_lit 17592186118417)),
  ((nat_lit 33554432), (nat_lit 18691698860305)), ((nat_lit 33554432), (nat_lit 17660906709265)),
  ((nat_lit 33554432), (nat_lit 35184372166928)), ((nat_lit 33554432), (nat_lit 269619714)),
  ((nat_lit 33554432), (nat_lit 1099782361602)), ((nat_lit 33554432), (nat_lit 68990210562)),
  ((nat_lit 33554432), (nat_lit 4564591104)), ((nat_lit 33554432), (nat_lit 17592455668225)),
  ((nat_lit 33554432), (nat_lit 281474977829394)), ((nat_lit 33554432), (nat_lit
  282574490571282)), ((nat_lit 33554432), (nat_lit 281543698420242)), ((nat_lit 33554432),
  (nat_lit 281479272800784)), ((nat_lit 33554432), (nat_lit 299067163877905)), ((nat_lit
  33554432), (nat_lit 281475247379202)), ((nat_lit 33554432), (nat_lit 562949955588882)),
  ((nat_lit 50331648), (nat_lit 1188370)), ((nat_lit 50331648), (nat_lit 1099513930258)),
  ((nat_lit 50331648), (nat_lit 68721779218)), ((nat_lit 50331648), (nat_lit 4296159760)),
  ((nat_lit 50331648), (nat_lit 17592187236881)), ((nat_lit 50331648), (nat_lit 270738178)),
  ((nat_lit 50331648), (nat_lit 281474978947858)), ((nat_lit 67108864), (nat_lit 2306834))]
/-- The packed raises of the exponents of numerators. -/
def Et33 : List (ℕ × ℕ) := [((nat_lit 16777216), (nat_lit 1103806664720)), ((nat_lit 16777216),
  (nat_lit 2203319406608)),
  ((nat_lit 16777216), (nat_lit 73014513680)), ((nat_lit 16777216), (nat_lit 1172527255568)),
  ((nat_lit 16777216), (nat_lit 141735104528)), ((nat_lit 16777216), (nat_lit 18691697741841)),
  ((nat_lit 16777216), (nat_lit 19791210483729)), ((nat_lit 16777216), (nat_lit 17660905590801)),
  ((nat_lit 16777216), (nat_lit 18760418332689)), ((nat_lit 16777216), (nat_lit 17729626181649)),
  ((nat_lit 16777216), (nat_lit 36283883790352)), ((nat_lit 16777216), (nat_lit 35253091639312)),
  ((nat_lit 16777216), (nat_lit 1099781243138)), ((nat_lit 16777216), (nat_lit 2199293985026)),
  ((nat_lit 16777216), (nat_lit 68989092098)), ((nat_lit 16777216), (nat_lit 1168501833986)),
  ((nat_lit 16777216), (nat_lit 137709682946)), ((nat_lit 16777216), (nat_lit 4563472640)),
  ((nat_lit 16777216), (nat_lit 1104076214528)), ((nat_lit 16777216), (nat_lit 73284063488)),
  ((nat_lit 16777216), (nat_lit 17592454549761)), ((nat_lit 16777216), (nat_lit 18691967291649)),
  ((nat_lit 16777216), (nat_lit 17661175140609)), ((nat_lit 16777216), (nat_lit 35184640598272)),
  ((nat_lit 16777216), (nat_lit 282574489452818)), ((nat_lit 16777216), (nat_lit
  283674002194706)), ((nat_lit 16777216), (nat_lit 281543697301778)), ((nat_lit 16777216),
  (nat_lit 282643210043666)), ((nat_lit 16777216), (nat_lit 281612417892626)), ((nat_lit
  16777216), (nat_lit 281479271682320)), ((nat_lit 16777216), (nat_lit 282578784424208)),
  ((nat_lit 16777216), (nat_lit 281547992273168)), ((nat_lit 16777216), (nat_lit
  299067162759441)), ((nat_lit 16777216), (nat_lit 300166675501329)), ((nat_lit 16777216),
  (nat_lit 299135883350289)), ((nat_lit 16777216), (nat_lit 316659348807952)), ((nat_lit
  16777216), (nat_lit 281475246260738)), ((nat_lit 16777216), (nat_lit 282574759002626)),
  ((nat_lit 16777216), (nat_lit 281543966851586)), ((nat_lit 16777216), (nat_lit
  281479541232128)), ((nat_lit 16777216), (nat_lit 299067432309249)), ((nat_lit 16777216),
  (nat_lit 564049467212306)), ((nat_lit 16777216), (nat_lit 563018675061266)), ((nat_lit
  16777216), (nat_lit 562954249441808)), ((nat_lit 16777216), (nat_lit 580542140518929)),
  ((nat_lit 16777216), (nat_lit 562950224020226)), ((nat_lit 33554432), (nat_lit 1099512811794)),
  ((nat_lit 33554432), (nat_lit 2199025553682)), ((nat_lit 33554432), (nat_lit 68720660754)),
  ((nat_lit 33554432), (nat_lit 1168233402642)), ((nat_lit 33554432), (nat_lit 137441251602)),
  ((nat_lit 33554432), (nat_lit 4295041296)), ((nat_lit 33554432), (nat_lit 1103807783184)),
  ((nat_lit 33554432), (nat_lit 73015632144)), ((nat_lit 33554432), (nat_lit 17592186118417)),
  ((nat_lit 33554432), (nat_lit 18691698860305)), ((nat_lit 33554432), (nat_lit 17660906709265)),
  ((nat_lit 33554432), (nat_lit 35184372166928)), ((nat_lit 33554432), (nat_lit 269619714)),
  ((nat_lit 33554432), (nat_lit 1099782361602)), ((nat_lit 33554432), (nat_lit 68990210562)),
  ((nat_lit 33554432), (nat_lit 4564591104)), ((nat_lit 33554432), (nat_lit 17592455668225)),
  ((nat_lit 33554432), (nat_lit 281474977829394)), ((nat_lit 33554432), (nat_lit
  282574490571282)), ((nat_lit 33554432), (nat_lit 281543698420242)), ((nat_lit 33554432),
  (nat_lit 281479272800784)), ((nat_lit 33554432), (nat_lit 299067163877905)), ((nat_lit
  33554432), (nat_lit 281475247379202)), ((nat_lit 33554432), (nat_lit 562949955588882)),
  ((nat_lit 50331648), (nat_lit 1188370)), ((nat_lit 50331648), (nat_lit 1099513930258)),
  ((nat_lit 50331648), (nat_lit 68721779218)), ((nat_lit 50331648), (nat_lit 4296159760)),
  ((nat_lit 50331648), (nat_lit 17592187236881)), ((nat_lit 50331648), (nat_lit 270738178)),
  ((nat_lit 50331648), (nat_lit 281474978947858)), ((nat_lit 67108864), (nat_lit 2306834))]
/-- The rows as pairs of natural numbers. -/
def V33 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C33 : Cols := ⟨[(nat_lit 1267650600227077606991514828800), (nat_lit
  1237940038133585769710747648), (nat_lit
  1208924666693125641601022), (nat_lit 1298074214633705754211120549199871), (nat_lit
  1179439826212223974400), (nat_lit 1329227995784915871752011455581388800), (nat_lit
  4609433118027285506), (nat_lit 1127000493260800)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1099512741888),
  (nat_lit 68720590848), (nat_lit 4294971390), (nat_lit 17592186048511), (nat_lit 269549808),
  (nat_lit 281474977759488), (nat_lit 0), (nat_lit 1118464)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2167022), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
