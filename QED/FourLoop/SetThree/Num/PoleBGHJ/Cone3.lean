/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 10 to 13 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 10: 5 lines -/

/-- The exponents of the class 10. -/
noncomputable def A10 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 69633), (nat_lit 69648), (nat_lit
  69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984),
  (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map
  (digsK 5)
/-- The exponents of the class 10 with the total power of the variables off the face, packed. -/
def tE10 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 69633)
  (nat_lit 0) .leaf)) (nat_lit 69648) (nat_lit 0) (.node (.node .leaf (nat_lit 69664) (nat_lit 0)
  .leaf) (nat_lit 69888) (nat_lit 0) (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf))) (nat_lit
  73729) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984)
  (nat_lit 0) (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf)) (nat_lit 131344) (nat_lit 0)
  (.node (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) (.node
  .leaf (nat_lit 135424) (nat_lit 0) .leaf)))) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) .leaf)
  (nat_lit 1052673) (nat_lit 0) (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf)) (nat_lit
  1052704) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052944)
  (nat_lit 0) (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf))) (nat_lit 1056784) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0)
  (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf)) (nat_lit 1114144) (nat_lit 0) (.node (.node
  .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node .leaf (nat_lit
  1114384) (nat_lit 0) .leaf))))) (nat_lit 1118208) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit
  1118464) (nat_lit 0) (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf)) (nat_lit 1179649)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit
  0) (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf))) (nat_lit 2097153) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit 2097184) (nat_lit 0) (.node
  .leaf (nat_lit 2097408) (nat_lit 0) .leaf)) (nat_lit 2097409) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0) (.node .leaf (nat_lit
  2101249) (nat_lit 0) .leaf)))) (nat_lit 2101264) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2105344) (nat_lit 0) (.node .leaf (nat_lit
  2162688) (nat_lit 0) .leaf)) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0)
  .leaf))) (nat_lit 2228224) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145728) (nat_lit 0)
  .leaf) (nat_lit 3145729) (nat_lit 0) (.node .leaf (nat_lit 3145744) (nat_lit 0) .leaf)) (nat_lit
  3145984) (nat_lit 0) (.node (.node .leaf (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264)
  (nat_lit 0) (.node .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E10 : List (List ℕ) := (keysK tE10).map (digsK 6)
/-- The rows of the class 10, with the losses. -/
def U10 : List (List ℤ) := [[-2, -1, -2, -1, 0, 4], [-2, -1, 0, 0, 0, 2], [0, 0, -1, 0, 0, 1], [0,
  0, 0, 0, 1, -1, 1], [0,
  0, 1, 1, 0, -1, 1], [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, -1, 4], [0,
  0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 10. -/
def S10 : List (List ℤ × List (List ℤ)) := [([-2, -1, -2, -1, 0, 4], [[0, 0, 2, 0, 0, 1], [0, 0,
  2, 0, 2, 1], [2, 0, 0, 0, 0, 1], [2, 0, 0,
  0, 2, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 0, 0, 2, 0, 1], [0, 0, 0, 2, 2, 1], [0, 2, 0, 0, 0,
  1], [0, 2, 0, 0, 2, 1]]), ([-2, -1, 0, 0, 0, 2], [[0, 2, 0, 2, 0, 1], [0, 2, 1, 0, 0, 1], [0, 2,
  1, 0, 1, 1], [1, 0, 0, 1, 0, 1], [1, 0, 0, 1, 2, 1], [1, 0, 0, 2, 0, 1], [1, 0, 0, 2, 1, 1], [1,
  0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 1, 0, 1, 0, 1], [0, 1, 0, 1,
  2, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 2, 1], [0, 2, 0, 1, 0, 1], [0, 2, 0, 1, 1, 1]]), ([0, 0,
  -1, 0, 0, 1], [[0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 2, 1], [0, 0, 1, 2, 0, 1], [0, 0, 1, 2, 1, 1]]),
  ([1, 1, 1, 0, 0, -1, 1], [[0, 1, 0, 3, 0, 1]]), ([0, 0, 0, 0, 1, -1, 1], [[0, 0, 1, 1, 1, 1],
  [0, 1, 0, 1, 1, 1], [0, 1, 0, 2, 1, 1], [0, 1, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 1, 0, 1,
  1]])]
theorem ok10 : FacetFamily.Ok 5 (A10.map fun a => (a, 1)) U10 ![5, 10, 9, 14, 21] 16 4 S10 :=
  by decide +kernel
/-- The facet family of the class 10. -/
noncomputable def F10 : FacetFamily 5 := FacetFamily.ofCheck (A10.map fun a => (a, 1)) U10 _ _ 4
  S10 ok10
/-- The packed raises of the exponents. -/
def As10 : List ℕ := [(nat_lit 282578784354304), (nat_lit 281547992203281), (nat_lit
  281616729505792), (nat_lit
  300166674383105), (nat_lit 299135882232082), (nat_lit 299204619534593), (nat_lit
  299071457787937), (nat_lit 299140195090448), (nat_lit 317758877270272), (nat_lit
  316728085119249), (nat_lit 316663660675104), (nat_lit 564053761069056), (nat_lit
  563022968918033), (nat_lit 581641651097857), (nat_lit 580610858946834), (nat_lit
  580546434502689)]
/-- The packed raises of all exponents. -/
def Es10 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 282578784354304)), ((nat_lit 0), (nat_lit
  281547992203281)), ((nat_lit
  0), (nat_lit 281616729505792)), ((nat_lit 0), (nat_lit 300166674383105)), ((nat_lit 0), (nat_lit
  299135882232082)), ((nat_lit 0), (nat_lit 299204619534593)), ((nat_lit 0), (nat_lit
  299071457787937)), ((nat_lit 0), (nat_lit 299140195090448)), ((nat_lit 0), (nat_lit
  317758877270272)), ((nat_lit 0), (nat_lit 316728085119249)), ((nat_lit 0), (nat_lit
  316663660675104)), ((nat_lit 0), (nat_lit 564053761069056)), ((nat_lit 0), (nat_lit
  563022968918033)), ((nat_lit 0), (nat_lit 581641651097857)), ((nat_lit 0), (nat_lit
  580610858946834)), ((nat_lit 0), (nat_lit 580546434502689)), ((nat_lit 1048576), (nat_lit
  1103825534976)), ((nat_lit 1048576), (nat_lit 73033383953)), ((nat_lit 1048576), (nat_lit
  141770686464)), ((nat_lit 1048576), (nat_lit 18691715563777)), ((nat_lit 1048576), (nat_lit
  17660923412754)), ((nat_lit 1048576), (nat_lit 17729660715265)), ((nat_lit 1048576), (nat_lit
  17596498968609)), ((nat_lit 1048576), (nat_lit 17665236271120)), ((nat_lit 1048576), (nat_lit
  36283918450944)), ((nat_lit 1048576), (nat_lit 35253126299921)), ((nat_lit 1048576), (nat_lit
  35188701855776)), ((nat_lit 1048576), (nat_lit 282574489391362)), ((nat_lit 1048576), (nat_lit
  281543697240339)), ((nat_lit 1048576), (nat_lit 281612434542850)), ((nat_lit 1048576), (nat_lit
  281479272796194)), ((nat_lit 1048576), (nat_lit 282578802249728)), ((nat_lit 1048576), (nat_lit
  281548010098705)), ((nat_lit 1048576), (nat_lit 299067162824995)), ((nat_lit 1048576), (nat_lit
  300166692278529)), ((nat_lit 1048576), (nat_lit 299135900127506)), ((nat_lit 1048576), (nat_lit
  299071475683361)), ((nat_lit 1048576), (nat_lit 316659365712162)), ((nat_lit 1048576), (nat_lit
  564049466106114)), ((nat_lit 1048576), (nat_lit 563018673955091)), ((nat_lit 1048576), (nat_lit
  562954249510946)), ((nat_lit 1048576), (nat_lit 580542139539747)), ((nat_lit 2097152), (nat_lit
  1099530572034)), ((nat_lit 2097152), (nat_lit 68738421011)), ((nat_lit 2097152), (nat_lit
  137475723522)), ((nat_lit 2097152), (nat_lit 4313976866)), ((nat_lit 2097152), (nat_lit
  1103843430400)), ((nat_lit 2097152), (nat_lit 73051279377)), ((nat_lit 2097152), (nat_lit
  17592204005667)), ((nat_lit 2097152), (nat_lit 18691733459201)), ((nat_lit 2097152), (nat_lit
  17660941308178)), ((nat_lit 2097152), (nat_lit 17596516864033)), ((nat_lit 2097152), (nat_lit
  35184406892834)), ((nat_lit 2097152), (nat_lit 281474977833252)), ((nat_lit 2097152), (nat_lit
  282574507286786)), ((nat_lit 2097152), (nat_lit 281543715135763)), ((nat_lit 2097152), (nat_lit
  281479290691618)), ((nat_lit 2097152), (nat_lit 299067180720419)), ((nat_lit 2097152), (nat_lit
  562949954548004)), ((nat_lit 3145728), (nat_lit 19013924)), ((nat_lit 3145728), (nat_lit
  1099548467458)), ((nat_lit 3145728), (nat_lit 68756316435)), ((nat_lit 3145728), (nat_lit
  4331872290)), ((nat_lit 3145728), (nat_lit 17592221901091)), ((nat_lit 3145728), (nat_lit
  281474995728676)), ((nat_lit 4194304), (nat_lit 36909348))]
/-- The packed raises of the exponents of numerators. -/
def Et10 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 1103825534976)), ((nat_lit 1048576),
  (nat_lit 73033383953)),
  ((nat_lit 1048576), (nat_lit 141770686464)), ((nat_lit 1048576), (nat_lit 18691715563777)),
  ((nat_lit 1048576), (nat_lit 17660923412754)), ((nat_lit 1048576), (nat_lit 17729660715265)),
  ((nat_lit 1048576), (nat_lit 17596498968609)), ((nat_lit 1048576), (nat_lit 17665236271120)),
  ((nat_lit 1048576), (nat_lit 36283918450944)), ((nat_lit 1048576), (nat_lit 35253126299921)),
  ((nat_lit 1048576), (nat_lit 35188701855776)), ((nat_lit 1048576), (nat_lit 282574489391362)),
  ((nat_lit 1048576), (nat_lit 281543697240339)), ((nat_lit 1048576), (nat_lit 281612434542850)),
  ((nat_lit 1048576), (nat_lit 281479272796194)), ((nat_lit 1048576), (nat_lit 282578802249728)),
  ((nat_lit 1048576), (nat_lit 281548010098705)), ((nat_lit 1048576), (nat_lit 299067162824995)),
  ((nat_lit 1048576), (nat_lit 300166692278529)), ((nat_lit 1048576), (nat_lit 299135900127506)),
  ((nat_lit 1048576), (nat_lit 299071475683361)), ((nat_lit 1048576), (nat_lit 316659365712162)),
  ((nat_lit 1048576), (nat_lit 564049466106114)), ((nat_lit 1048576), (nat_lit 563018673955091)),
  ((nat_lit 1048576), (nat_lit 562954249510946)), ((nat_lit 1048576), (nat_lit 580542139539747)),
  ((nat_lit 2097152), (nat_lit 1099530572034)), ((nat_lit 2097152), (nat_lit 68738421011)),
  ((nat_lit 2097152), (nat_lit 137475723522)), ((nat_lit 2097152), (nat_lit 4313976866)),
  ((nat_lit 2097152), (nat_lit 1103843430400)), ((nat_lit 2097152), (nat_lit 73051279377)),
  ((nat_lit 2097152), (nat_lit 17592204005667)), ((nat_lit 2097152), (nat_lit 18691733459201)),
  ((nat_lit 2097152), (nat_lit 17660941308178)), ((nat_lit 2097152), (nat_lit 17596516864033)),
  ((nat_lit 2097152), (nat_lit 35184406892834)), ((nat_lit 2097152), (nat_lit 281474977833252)),
  ((nat_lit 2097152), (nat_lit 282574507286786)), ((nat_lit 2097152), (nat_lit 281543715135763)),
  ((nat_lit 2097152), (nat_lit 281479290691618)), ((nat_lit 2097152), (nat_lit 299067180720419)),
  ((nat_lit 2097152), (nat_lit 562949954548004)), ((nat_lit 3145728), (nat_lit 19013924)),
  ((nat_lit 3145728), (nat_lit 1099548467458)), ((nat_lit 3145728), (nat_lit 68756316435)),
  ((nat_lit 3145728), (nat_lit 4331872290)), ((nat_lit 3145728), (nat_lit 17592221901091)),
  ((nat_lit 3145728), (nat_lit 281474995728676)), ((nat_lit 4194304), (nat_lit 36909348))]
/-- The rows as pairs of natural numbers. -/
def V10 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 4)], [(nat_lit 2),
  (nat_lit 1), (nat_lit 2), (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], [(nat_lit 2), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit
  0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C10 : Cols := ⟨[(nat_lit 1267650599048791828183805589502), (nat_lit
  1237938859847806962001509375), (nat_lit
  1207746382042415787671550), (nat_lit 1298074214632527468434510789476351), (nat_lit
  1329227995784914692312186343942782976), (nat_lit 4720059512859940358148), (nat_lit
  1154048505099059200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 1099529453534), (nat_lit 68737302511), (nat_lit
  4312858366), (nat_lit 17592202887167), (nat_lit 281474976714752), (nat_lit 0), (nat_lit
  17895424)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  34672348), (nat_lit 0)]⟩
/-! ### The class 11: 5 lines -/

/-- The exponents of the class 11. -/
noncomputable def A11 : List (List ℕ) := [(nat_lit 65553), (nat_lit 65569), (nat_lit 65793),
  (nat_lit 65809), (nat_lit 66049), (nat_lit
  69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69904), (nat_lit 70144), (nat_lit 73744),
  (nat_lit 73984), (nat_lit 131089), (nat_lit 131329), (nat_lit 135184), (nat_lit 135424)].map
  (digsK 5)
/-- The exponents of the class 11 with the total power of the variables off the face, packed. -/
def tE11 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65553) (nat_lit 0) .leaf)
  (nat_lit 65569) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) (.node .leaf (nat_lit 65809)
  (nat_lit 0) .leaf)) (nat_lit 66049) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0)
  .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf))) (nat_lit
  69904) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit
  73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node .leaf (nat_lit 131089) (nat_lit 0)
  .leaf)) (nat_lit 131329) (nat_lit 0) (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf)
  (nat_lit 135424) (nat_lit 0) (.node .leaf (nat_lit 1048593) (nat_lit 0) .leaf)))) (nat_lit
  1048609) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1048833) (nat_lit 0)
  .leaf) (nat_lit 1048849) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node .leaf (nat_lit
  1052688) (nat_lit 0) .leaf)) (nat_lit 1052704) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928)
  (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) (.node .leaf (nat_lit 1053184) (nat_lit 0)
  .leaf))) (nat_lit 1056784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1057024) (nat_lit 0)
  .leaf) (nat_lit 1114113) (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf)) (nat_lit
  1114129) (nat_lit 0) (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368)
  (nat_lit 0) (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf))))) (nat_lit 1114384) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit
  1118208) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node .leaf (nat_lit 1118464)
  (nat_lit 0) .leaf)) (nat_lit 1122304) (nat_lit 0) (.node (.node .leaf (nat_lit 1179649) (nat_lit
  0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)))
  (nat_lit 1183744) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2097153) (nat_lit 0)
  .leaf) (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0) (.node .leaf (nat_lit
  2097184) (nat_lit 0) .leaf)) (nat_lit 2097408) (nat_lit 0) (.node (.node .leaf (nat_lit 2097409)
  (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0) (.node .leaf (nat_lit 2097664) (nat_lit 0)
  .leaf)))) (nat_lit 2101248) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2101264) (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2105344) (nat_lit 0)
  (.node .leaf (nat_lit 2162688) (nat_lit 0) .leaf)) (nat_lit 2162689) (nat_lit 0) (.node (.node
  .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit
  2166784) (nat_lit 0) .leaf))) (nat_lit 2228224) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  3145728) (nat_lit 0) .leaf) (nat_lit 3145729) (nat_lit 0) (.node .leaf (nat_lit 3145744)
  (nat_lit 0) .leaf)) (nat_lit 3145984) (nat_lit 0) (.node (.node .leaf (nat_lit 3149824) (nat_lit
  0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E11 : List (List ℕ) := (keysK tE11).map (digsK 6)
/-- The rows of the class 11, with the losses. -/
def U11 : List (List ℤ) := [[-2, 0, 0, -1, 0, 2], [0, 0, 0, 0, 1, -1, 1], [0, 1, 1, 0, 0, -1, 1],
  [1, 0, 0, 1, 0, -1, 1],
  [-1, -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0,
  1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 11. -/
def S11 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0,
  0, 3, 1, 1], [0, 0, 3, 0, 1, 1], [0, 3, 0,
  0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([-2, 0, 0, -1, 0, 2], [[0, 0, 0, 2, 1, 1], [0, 0, 0, 2, 2, 1],
  [0, 0, 1, 2, 1, 1], [0, 1, 0, 2, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 3, 1], [1, 0, 2, 0, 1,
  1], [1, 2, 0, 0, 1, 1]]), ([1, 0, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 3, 1], [0,
  0, 2, 1, 1, 1], [0, 2, 0, 1, 1, 1]]), ([0, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1,
  2, 1], [0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1], [1, 1, 0,
  0, 1, 1], [1, 1, 0, 0, 2, 1]])]
theorem ok11 : FacetFamily.Ok 5 (A11.map fun a => (a, 1)) U11 ![7, 11, 11, 11, 20] 16 4 S11 :=
  by decide +kernel
/-- The facet family of the class 11. -/
noncomputable def F11 : FacetFamily 5 := FacetFamily.ofCheck (A11.map fun a => (a, 1)) U11 _ _ 4
  S11 ok11
/-- The packed raises of the exponents. -/
def As11 : List ℕ := [(nat_lit 69004689408), (nat_lit 69021466880), (nat_lit 68988960768),
  (nat_lit 69005738240),
  (nat_lit 68990009600), (nat_lit 73031221249), (nat_lit 73047998721), (nat_lit 73015492609),
  (nat_lit 73032270081), (nat_lit 73016541441), (nat_lit 77326192640), (nat_lit 77310464000),
  (nat_lit 137724166160), (nat_lit 137708437520), (nat_lit 141750698001), (nat_lit 141734969361)]
/-- The packed raises of all exponents. -/
def Es11 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 69004689408)), ((nat_lit 0), (nat_lit
  69021466880)), ((nat_lit 0),
  (nat_lit 68988960768)), ((nat_lit 0), (nat_lit 69005738240)), ((nat_lit 0), (nat_lit
  68990009600)), ((nat_lit 0), (nat_lit 73031221249)), ((nat_lit 0), (nat_lit 73047998721)),
  ((nat_lit 0), (nat_lit 73015492609)), ((nat_lit 0), (nat_lit 73032270081)), ((nat_lit 0),
  (nat_lit 73016541441)), ((nat_lit 0), (nat_lit 77326192640)), ((nat_lit 0), (nat_lit
  77310464000)), ((nat_lit 0), (nat_lit 137724166160)), ((nat_lit 0), (nat_lit 137708437520)),
  ((nat_lit 0), (nat_lit 141750698001)), ((nat_lit 0), (nat_lit 141734969361)), ((nat_lit
  1048576), (nat_lit 285217024)), ((nat_lit 1048576), (nat_lit 301994496)), ((nat_lit 1048576),
  (nat_lit 269488384)), ((nat_lit 1048576), (nat_lit 286265856)), ((nat_lit 1048576), (nat_lit
  270537216)), ((nat_lit 1048576), (nat_lit 4311748865)), ((nat_lit 1048576), (nat_lit
  4328526337)), ((nat_lit 1048576), (nat_lit 4296020225)), ((nat_lit 1048576), (nat_lit
  4312797697)), ((nat_lit 1048576), (nat_lit 4297069057)), ((nat_lit 1048576), (nat_lit
  8606720256)), ((nat_lit 1048576), (nat_lit 8590991616)), ((nat_lit 1048576), (nat_lit
  68987916304)), ((nat_lit 1048576), (nat_lit 68736254226)), ((nat_lit 1048576), (nat_lit
  69004693776)), ((nat_lit 1048576), (nat_lit 68753031698)), ((nat_lit 1048576), (nat_lit
  68720525586)), ((nat_lit 1048576), (nat_lit 68988965136)), ((nat_lit 1048576), (nat_lit
  68737303058)), ((nat_lit 1048576), (nat_lit 68721574418)), ((nat_lit 1048576), (nat_lit
  73014448145)), ((nat_lit 1048576), (nat_lit 73031225617)), ((nat_lit 1048576), (nat_lit
  73015496977)), ((nat_lit 1048576), (nat_lit 77309419536)), ((nat_lit 1048576), (nat_lit
  137707393056)), ((nat_lit 1048576), (nat_lit 137455730978)), ((nat_lit 1048576), (nat_lit
  137440002338)), ((nat_lit 1048576), (nat_lit 141733924897)), ((nat_lit 2097152), (nat_lit
  268443920)), ((nat_lit 2097152), (nat_lit 16781842)), ((nat_lit 2097152), (nat_lit 285221392)),
  ((nat_lit 2097152), (nat_lit 33559314)), ((nat_lit 2097152), (nat_lit 1053202)), ((nat_lit
  2097152), (nat_lit 269492752)), ((nat_lit 2097152), (nat_lit 17830674)), ((nat_lit 2097152),
  (nat_lit 2102034)), ((nat_lit 2097152), (nat_lit 4294975761)), ((nat_lit 2097152), (nat_lit
  4311753233)), ((nat_lit 2097152), (nat_lit 4296024593)), ((nat_lit 2097152), (nat_lit
  8589947152)), ((nat_lit 2097152), (nat_lit 68719481122)), ((nat_lit 2097152), (nat_lit
  68987920672)), ((nat_lit 2097152), (nat_lit 68736258594)), ((nat_lit 2097152), (nat_lit
  68720529954)), ((nat_lit 2097152), (nat_lit 73014452513)), ((nat_lit 2097152), (nat_lit
  137438957874)), ((nat_lit 3145728), (nat_lit 8738)), ((nat_lit 3145728), (nat_lit 268448288)),
  ((nat_lit 3145728), (nat_lit 16786210)), ((nat_lit 3145728), (nat_lit 1057570)), ((nat_lit
  3145728), (nat_lit 4294980129)), ((nat_lit 3145728), (nat_lit 68719485490)), ((nat_lit 4194304),
  (nat_lit 13106))]
/-- The packed raises of the exponents of numerators. -/
def Et11 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 285217024)), ((nat_lit 1048576), (nat_lit
  301994496)), ((nat_lit
  1048576), (nat_lit 269488384)), ((nat_lit 1048576), (nat_lit 286265856)), ((nat_lit 1048576),
  (nat_lit 270537216)), ((nat_lit 1048576), (nat_lit 4311748865)), ((nat_lit 1048576), (nat_lit
  4328526337)), ((nat_lit 1048576), (nat_lit 4296020225)), ((nat_lit 1048576), (nat_lit
  4312797697)), ((nat_lit 1048576), (nat_lit 4297069057)), ((nat_lit 1048576), (nat_lit
  8606720256)), ((nat_lit 1048576), (nat_lit 8590991616)), ((nat_lit 1048576), (nat_lit
  68987916304)), ((nat_lit 1048576), (nat_lit 68736254226)), ((nat_lit 1048576), (nat_lit
  69004693776)), ((nat_lit 1048576), (nat_lit 68753031698)), ((nat_lit 1048576), (nat_lit
  68720525586)), ((nat_lit 1048576), (nat_lit 68988965136)), ((nat_lit 1048576), (nat_lit
  68737303058)), ((nat_lit 1048576), (nat_lit 68721574418)), ((nat_lit 1048576), (nat_lit
  73014448145)), ((nat_lit 1048576), (nat_lit 73031225617)), ((nat_lit 1048576), (nat_lit
  73015496977)), ((nat_lit 1048576), (nat_lit 77309419536)), ((nat_lit 1048576), (nat_lit
  137707393056)), ((nat_lit 1048576), (nat_lit 137455730978)), ((nat_lit 1048576), (nat_lit
  137440002338)), ((nat_lit 1048576), (nat_lit 141733924897)), ((nat_lit 2097152), (nat_lit
  268443920)), ((nat_lit 2097152), (nat_lit 16781842)), ((nat_lit 2097152), (nat_lit 285221392)),
  ((nat_lit 2097152), (nat_lit 33559314)), ((nat_lit 2097152), (nat_lit 1053202)), ((nat_lit
  2097152), (nat_lit 269492752)), ((nat_lit 2097152), (nat_lit 17830674)), ((nat_lit 2097152),
  (nat_lit 2102034)), ((nat_lit 2097152), (nat_lit 4294975761)), ((nat_lit 2097152), (nat_lit
  4311753233)), ((nat_lit 2097152), (nat_lit 4296024593)), ((nat_lit 2097152), (nat_lit
  8589947152)), ((nat_lit 2097152), (nat_lit 68719481122)), ((nat_lit 2097152), (nat_lit
  68987920672)), ((nat_lit 2097152), (nat_lit 68736258594)), ((nat_lit 2097152), (nat_lit
  68720529954)), ((nat_lit 2097152), (nat_lit 73014452513)), ((nat_lit 2097152), (nat_lit
  137438957874)), ((nat_lit 3145728), (nat_lit 8738)), ((nat_lit 3145728), (nat_lit 268448288)),
  ((nat_lit 3145728), (nat_lit 16786210)), ((nat_lit 3145728), (nat_lit 1057570)), ((nat_lit
  3145728), (nat_lit 4294980129)), ((nat_lit 3145728), (nat_lit 68719485490)), ((nat_lit 4194304),
  (nat_lit 13106))]
/-- The rows as pairs of natural numbers. -/
def V11 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], [(nat_lit 2),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C11 : Cols := ⟨[(nat_lit 1180591619618973417470), (nat_lit 1152920405096267776), (nat_lit
  1124800396263424),
  (nat_lit 1208925819613530736820223), (nat_lit 1237940039285379175387497472), (nat_lit
  4396971719682), (nat_lit 1074791424)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 268439550), (nat_lit 16777472), (nat_lit
  1048832), (nat_lit 4294971391), (nat_lit 68719476752), (nat_lit 0), (nat_lit 4368)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 4366), (nat_lit 0)]⟩
/-! ### The class 12: 5 lines -/

/-- The exponents of the class 12. -/
noncomputable def A12 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit
  65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 69633),
  (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135184)].map (digsK 5)
/-- The exponents of the class 12 with the total power of the variables off the face, packed. -/
def tE12 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf)) (nat_lit 4384) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 65793)
  (nat_lit 0) .leaf) (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf
  (nat_lit 65809) (nat_lit 0) .leaf))) (nat_lit 65824) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69633) (nat_lit 0) .leaf) (nat_lit 69634) (nat_lit 0) .leaf) (nat_lit 69648)
  (nat_lit 0) (.node .leaf (nat_lit 69649) (nat_lit 0) .leaf)) (nat_lit 69664) (nat_lit 0) (.node
  (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node .leaf
  (nat_lit 135169) (nat_lit 0) .leaf)))) (nat_lit 135184) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit
  1048848) (nat_lit 0) (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf)) (nat_lit 1048864)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit
  0) (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf))) (nat_lit 1052689) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0)
  .leaf) (nat_lit 1052929) (nat_lit 0) (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf)) (nat_lit
  1114113) (nat_lit 0) (.node (.node .leaf (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128)
  (nat_lit 0) (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf))))) (nat_lit 1114144) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit
  1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) (.node .leaf (nat_lit 1118208)
  (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0) (.node (.node .leaf (nat_lit 1118224) (nat_lit
  0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf)))
  (nat_lit 1179904) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1183744) (nat_lit 0)
  .leaf) (nat_lit 2097153) (nat_lit 0) .leaf) (nat_lit 2097154) (nat_lit 0) (.node .leaf (nat_lit
  2097168) (nat_lit 0) .leaf)) (nat_lit 2097169) (nat_lit 0) (.node (.node .leaf (nat_lit 2097184)
  (nat_lit 0) .leaf) (nat_lit 2097408) (nat_lit 0) (.node .leaf (nat_lit 2097409) (nat_lit 0)
  .leaf)))) (nat_lit 2097424) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2101248) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0)
  (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf)) (nat_lit 2162688) (nat_lit 0) (.node (.node
  .leaf (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2162944) (nat_lit 0) .leaf))) (nat_lit 2166784) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit 3145729)
  (nat_lit 0) (.node .leaf (nat_lit 3145744) (nat_lit 0) .leaf)) (nat_lit 3145984) (nat_lit 0)
  (.node (.node .leaf (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node
  .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E12 : List (List ℕ) := (keysK tE12).map (digsK 6)
/-- The rows of the class 12, with the losses. -/
def U12 : List (List ℤ) := [[0, 0, -2, -2, -1, 4], [0, 0, -1, 0, 0, 1], [0, 0, 0, -1, 0, 1], [0,
  0, 1, 1, 0, -1, 1], [0, 0,
  1, 1, 1, -2, 1], [1, 1, 0, 0, 0, -1, 1], [-1, -1, -1, -1, -1, 4], [0, 1, 0, 0, 0, 0], [1, 0, 0,
  0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 12. -/
def S12 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1,
  0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0,
  0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 3, 1],
  [0, 3, 0, 1, 0, 1], [3, 0, 0, 1, 0, 1]]), ([0, 0, 0, -1, 0, 1], [[0, 0, 1, 1, 0, 1], [0, 0, 1,
  1, 2, 1], [0, 2, 1, 1, 0, 1], [2, 0, 1, 1, 0, 1]]), ([0, 0, -2, -2, -1, 4], [[0, 0, 0, 1, 2, 1],
  [0, 0, 1, 0, 2, 1], [0, 1, 0, 1, 2, 1], [0, 1, 1, 0, 2, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 0, 2,
  1]]), ([1, 1, 0, 0, 0, -1, 1], [[0, 1, 0, 1, 0, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1, 1, 0, 1], [1,
  0, 0, 1, 0, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 1, 0, 1,
  1, 1], [0, 1, 1, 0, 1, 1], [0, 2, 0, 1, 1, 1], [0, 2, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 1,
  0, 1, 1], [2, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 1]])]
theorem ok12 : FacetFamily.Ok 5 (A12.map fun a => (a, 1)) U12 ![14, 14, 12, 12, 18] 19 4 S12 :=
  by decide +kernel
/-- The facet family of the class 12. -/
noncomputable def F12 : FacetFamily 5 := FacetFamily.ofCheck (A12.map fun a => (a, 1)) U12 _ _ 4
  S12 ok12
/-- The packed raises of the exponents. -/
def As12 : List ℕ := [(nat_lit 1172526075904), (nat_lit 1176822091776), (nat_lit 1168499544064),
  (nat_lit
  1172795559936), (nat_lit 1168769028096), (nat_lit 17665200488705), (nat_lit 17669496504577),
  (nat_lit 17661173956865), (nat_lit 17665469972737), (nat_lit 17661443440897), (nat_lit
  18695992639505), (nat_lit 18700288655377), (nat_lit 18691966107665), (nat_lit 18696262123537),
  (nat_lit 18692235591697), (nat_lit 35257386598656), (nat_lit 35253360066816), (nat_lit
  36288178749456), (nat_lit 36284152217616)]
/-- The packed raises of all exponents. -/
def Es12 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1172526075904)), ((nat_lit 0), (nat_lit
  1176822091776)), ((nat_lit 0),
  (nat_lit 1168499544064)), ((nat_lit 0), (nat_lit 1172795559936)), ((nat_lit 0), (nat_lit
  1168769028096)), ((nat_lit 0), (nat_lit 17665200488705)), ((nat_lit 0), (nat_lit
  17669496504577)), ((nat_lit 0), (nat_lit 17661173956865)), ((nat_lit 0), (nat_lit
  17665469972737)), ((nat_lit 0), (nat_lit 17661443440897)), ((nat_lit 0), (nat_lit
  18695992639505)), ((nat_lit 0), (nat_lit 18700288655377)), ((nat_lit 0), (nat_lit
  18691966107665)), ((nat_lit 0), (nat_lit 18696262123537)), ((nat_lit 0), (nat_lit
  18692235591697)), ((nat_lit 0), (nat_lit 35257386598656)), ((nat_lit 0), (nat_lit
  35253360066816)), ((nat_lit 0), (nat_lit 36288178749456)), ((nat_lit 0), (nat_lit
  36284152217616)), ((nat_lit 1048576), (nat_lit 73015496962)), ((nat_lit 1048576), (nat_lit
  77311512834)), ((nat_lit 1048576), (nat_lit 68988965122)), ((nat_lit 1048576), (nat_lit
  73284980994)), ((nat_lit 1048576), (nat_lit 69258449154)), ((nat_lit 1048576), (nat_lit
  1103807647762)), ((nat_lit 1048576), (nat_lit 1108103663634)), ((nat_lit 1048576), (nat_lit
  1099781115922)), ((nat_lit 1048576), (nat_lit 1104077131794)), ((nat_lit 1048576), (nat_lit
  1100050599954)), ((nat_lit 1048576), (nat_lit 1168231178240)), ((nat_lit 1048576), (nat_lit
  1172527194112)), ((nat_lit 1048576), (nat_lit 1168500662272)), ((nat_lit 1048576), (nat_lit
  17596482060563)), ((nat_lit 1048576), (nat_lit 17600778076435)), ((nat_lit 1048576), (nat_lit
  17592455528723)), ((nat_lit 1048576), (nat_lit 17596751544595)), ((nat_lit 1048576), (nat_lit
  17592725012755)), ((nat_lit 1048576), (nat_lit 17660905591041)), ((nat_lit 1048576), (nat_lit
  17665201606913)), ((nat_lit 1048576), (nat_lit 17661175075073)), ((nat_lit 1048576), (nat_lit
  18691697741841)), ((nat_lit 1048576), (nat_lit 18695993757713)), ((nat_lit 1048576), (nat_lit
  18691967225873)), ((nat_lit 1048576), (nat_lit 35188668170514)), ((nat_lit 1048576), (nat_lit
  35184641638674)), ((nat_lit 1048576), (nat_lit 35253091700992)), ((nat_lit 1048576), (nat_lit
  36283883851792)), ((nat_lit 2097152), (nat_lit 4297068820)), ((nat_lit 2097152), (nat_lit
  8593084692)), ((nat_lit 2097152), (nat_lit 270536980)), ((nat_lit 2097152), (nat_lit
  4566552852)), ((nat_lit 2097152), (nat_lit 540021012)), ((nat_lit 2097152), (nat_lit
  68720599298)), ((nat_lit 2097152), (nat_lit 73016615170)), ((nat_lit 2097152), (nat_lit
  68990083330)), ((nat_lit 2097152), (nat_lit 1099512750098)), ((nat_lit 2097152), (nat_lit
  1103808765970)), ((nat_lit 2097152), (nat_lit 1099782234130)), ((nat_lit 2097152), (nat_lit
  1168232296448)), ((nat_lit 2097152), (nat_lit 17592187162899)), ((nat_lit 2097152), (nat_lit
  17596483178771)), ((nat_lit 2097152), (nat_lit 17592456646931)), ((nat_lit 2097152), (nat_lit
  17660906709249)), ((nat_lit 2097152), (nat_lit 18691698860049)), ((nat_lit 2097152), (nat_lit
  35184373272850)), ((nat_lit 3145728), (nat_lit 2171156)), ((nat_lit 3145728), (nat_lit
  4298187028)), ((nat_lit 3145728), (nat_lit 271655188)), ((nat_lit 3145728), (nat_lit
  68721717506)), ((nat_lit 3145728), (nat_lit 1099513868306)), ((nat_lit 3145728), (nat_lit
  17592188281107)), ((nat_lit 4194304), (nat_lit 3289364))]
/-- The packed raises of the exponents of numerators. -/
def Et12 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 73015496962)), ((nat_lit 1048576),
  (nat_lit 77311512834)),
  ((nat_lit 1048576), (nat_lit 68988965122)), ((nat_lit 1048576), (nat_lit 73284980994)),
  ((nat_lit 1048576), (nat_lit 69258449154)), ((nat_lit 1048576), (nat_lit 1103807647762)),
  ((nat_lit 1048576), (nat_lit 1108103663634)), ((nat_lit 1048576), (nat_lit 1099781115922)),
  ((nat_lit 1048576), (nat_lit 1104077131794)), ((nat_lit 1048576), (nat_lit 1100050599954)),
  ((nat_lit 1048576), (nat_lit 1168231178240)), ((nat_lit 1048576), (nat_lit 1172527194112)),
  ((nat_lit 1048576), (nat_lit 1168500662272)), ((nat_lit 1048576), (nat_lit 17596482060563)),
  ((nat_lit 1048576), (nat_lit 17600778076435)), ((nat_lit 1048576), (nat_lit 17592455528723)),
  ((nat_lit 1048576), (nat_lit 17596751544595)), ((nat_lit 1048576), (nat_lit 17592725012755)),
  ((nat_lit 1048576), (nat_lit 17660905591041)), ((nat_lit 1048576), (nat_lit 17665201606913)),
  ((nat_lit 1048576), (nat_lit 17661175075073)), ((nat_lit 1048576), (nat_lit 18691697741841)),
  ((nat_lit 1048576), (nat_lit 18695993757713)), ((nat_lit 1048576), (nat_lit 18691967225873)),
  ((nat_lit 1048576), (nat_lit 35188668170514)), ((nat_lit 1048576), (nat_lit 35184641638674)),
  ((nat_lit 1048576), (nat_lit 35253091700992)), ((nat_lit 1048576), (nat_lit 36283883851792)),
  ((nat_lit 2097152), (nat_lit 4297068820)), ((nat_lit 2097152), (nat_lit 8593084692)), ((nat_lit
  2097152), (nat_lit 270536980)), ((nat_lit 2097152), (nat_lit 4566552852)), ((nat_lit 2097152),
  (nat_lit 540021012)), ((nat_lit 2097152), (nat_lit 68720599298)), ((nat_lit 2097152), (nat_lit
  73016615170)), ((nat_lit 2097152), (nat_lit 68990083330)), ((nat_lit 2097152), (nat_lit
  1099512750098)), ((nat_lit 2097152), (nat_lit 1103808765970)), ((nat_lit 2097152), (nat_lit
  1099782234130)), ((nat_lit 2097152), (nat_lit 1168232296448)), ((nat_lit 2097152), (nat_lit
  17592187162899)), ((nat_lit 2097152), (nat_lit 17596483178771)), ((nat_lit 2097152), (nat_lit
  17592456646931)), ((nat_lit 2097152), (nat_lit 17660906709249)), ((nat_lit 2097152), (nat_lit
  18691698860049)), ((nat_lit 2097152), (nat_lit 35184373272850)), ((nat_lit 3145728), (nat_lit
  2171156)), ((nat_lit 3145728), (nat_lit 4298187028)), ((nat_lit 3145728), (nat_lit 271655188)),
  ((nat_lit 3145728), (nat_lit 68721717506)), ((nat_lit 3145728), (nat_lit 1099513868306)),
  ((nat_lit 3145728), (nat_lit 17592188281107)), ((nat_lit 4194304), (nat_lit 3289364))]
/-- The rows as pairs of natural numbers. -/
def V12 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 4)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 2), (nat_lit 2), (nat_lit 1), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C12 : Cols := ⟨[(nat_lit 1208924667819024474701824), (nat_lit 1179439825112711299072), (nat_lit
  1237940038132459870877645822), (nat_lit 1267650600227076481092680679422), (nat_lit
  1298074214633705754212218987085823), (nat_lit 4610557918424597508), (nat_lit 1127000492212224)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 4296015872), (nat_lit 269484032), (nat_lit 68719546350), (nat_lit 1099511697150),
  (nat_lit 17592186109951), (nat_lit 0), (nat_lit 1118208)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1183468), (nat_lit 0)]⟩
/-! ### The class 13: 5 lines -/

/-- The exponents of the class 13. -/
noncomputable def A13 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  8449), (nat_lit 8464), (nat_lit
  65793), (nat_lit 65808), (nat_lit 65824), (nat_lit 69633), (nat_lit 69648), (nat_lit 69664),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135184)].map (digsK 5)
/-- The exponents of the class 13 with the total power of the variables off the face, packed. -/
def tE13 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) (.node .leaf (nat_lit 8449)
  (nat_lit 0) .leaf)) (nat_lit 8464) (nat_lit 0) (.node (.node .leaf (nat_lit 65793) (nat_lit 0)
  .leaf) (nat_lit 65808) (nat_lit 0) (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf))) (nat_lit
  69633) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit
  69664) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) (.node .leaf (nat_lit 69904) (nat_lit 0)
  .leaf)) (nat_lit 73729) (nat_lit 0) (.node (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf)
  (nat_lit 131329) (nat_lit 0) (.node .leaf (nat_lit 131344) (nat_lit 0) .leaf)))) (nat_lit
  135169) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf)
  (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) (.node .leaf (nat_lit
  1048864) (nat_lit 0) .leaf)) (nat_lit 1052673) (nat_lit 0) (.node (.node .leaf (nat_lit 1052688)
  (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) (.node .leaf (nat_lit 1052928) (nat_lit 0)
  .leaf))) (nat_lit 1052929) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052944)
  (nat_lit 0) .leaf) (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node
  .leaf (nat_lit 1057024) (nat_lit 0) .leaf)) (nat_lit 1114113) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) (.node .leaf (nat_lit
  1114368) (nat_lit 0) .leaf))))) (nat_lit 1114369) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit
  1118209) (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf)) (nat_lit 1118464)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit
  0) (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf))) (nat_lit 1179904) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2097153) (nat_lit 0)
  .leaf) (nat_lit 2097168) (nat_lit 0) (.node .leaf (nat_lit 2097184) (nat_lit 0) .leaf)) (nat_lit
  2097408) (nat_lit 0) (.node (.node .leaf (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2097424)
  (nat_lit 0) (.node .leaf (nat_lit 2101248) (nat_lit 0) .leaf)))) (nat_lit 2101249) (nat_lit 0)
  (.node (.node (.node (.node (.node .leaf (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504)
  (nat_lit 0) .leaf) (nat_lit 2105344) (nat_lit 0) (.node .leaf (nat_lit 2162688) (nat_lit 0)
  .leaf)) (nat_lit 2162689) (nat_lit 0) (.node (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf)
  (nat_lit 2162944) (nat_lit 0) (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf))) (nat_lit
  2228224) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit
  3145729) (nat_lit 0) (.node .leaf (nat_lit 3145744) (nat_lit 0) .leaf)) (nat_lit 3145984)
  (nat_lit 0) (.node (.node .leaf (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit
  0) (.node .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E13 : List (List ℕ) := (keysK tE13).map (digsK 6)
/-- The rows of the class 13, with the losses. -/
def U13 : List (List ℤ) := [[-2, -1, 0, 0, 0, 2], [0, 0, -1, 0, 0, 1], [0, 0, 1, 0, 1, -1, 1], [0,
  0, 1, 1, 0, -1, 1], [0,
  0, 1, 1, 1, -2, 1], [1, 1, 0, 0, 0, -1, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [1, 0,
  0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 13. -/
def S13 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1,
  0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0,
  0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, 1, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 1, 1],
  [0, 3, 0, 0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0,
  0, 1, 3, 1], [0, 2, 0, 1, 1, 1], [2, 0, 0, 1, 1, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 1,
  1], [0, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 1], [0, 2, 1, 1, 0, 1], [2, 0, 1, 0, 1, 1], [2, 0, 1, 1,
  0, 1]]), ([-2, -1, 0, 0, 0, 2], [[1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 0, 0, 2, 1, 1], [1,
  0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 2, 0, 1]]), ([1, 1, 0, 0, 0,
  -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [0, 1, 0, 2, 1, 1], [0, 1, 1, 0, 1, 1], [0, 1,
  1, 0, 2, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 2, 0, 1]])]
theorem ok13 : FacetFamily.Ok 5 (A13.map fun a => (a, 1)) U13 ![8, 14, 12, 18, 18] 19 4 S13 :=
  by decide +kernel
/-- The facet family of the class 13. -/
noncomputable def F13 : FacetFamily 5 := FacetFamily.ofCheck (A13.map fun a => (a, 1)) U13 _ _ 4
  S13 ok13
/-- The packed raises of the exponents. -/
def As13 : List ℕ := [(nat_lit 1104075034624), (nat_lit 1168499544065), (nat_lit 1237220069376),
  (nat_lit
  2203586732032), (nat_lit 2268011241473), (nat_lit 17596749447424), (nat_lit 17661173956865),
  (nat_lit 17729894482176), (nat_lit 18695992639504), (nat_lit 18760417148945), (nat_lit
  18829137674256), (nat_lit 18696261144832), (nat_lit 18760685654273), (nat_lit 19795504336912),
  (nat_lit 19859928846353), (nat_lit 35188935557632), (nat_lit 35253360067073), (nat_lit
  36288178749712), (nat_lit 36352603259153)]
/-- The packed raises of all exponents. -/
def Es13 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1104075034624)), ((nat_lit 0), (nat_lit
  1168499544065)), ((nat_lit 0),
  (nat_lit 1237220069376)), ((nat_lit 0), (nat_lit 2203586732032)), ((nat_lit 0), (nat_lit
  2268011241473)), ((nat_lit 0), (nat_lit 17596749447424)), ((nat_lit 0), (nat_lit
  17661173956865)), ((nat_lit 0), (nat_lit 17729894482176)), ((nat_lit 0), (nat_lit
  18695992639504)), ((nat_lit 0), (nat_lit 18760417148945)), ((nat_lit 0), (nat_lit
  18829137674256)), ((nat_lit 0), (nat_lit 18696261144832)), ((nat_lit 0), (nat_lit
  18760685654273)), ((nat_lit 0), (nat_lit 19795504336912)), ((nat_lit 0), (nat_lit
  19859928846353)), ((nat_lit 0), (nat_lit 35188935557632)), ((nat_lit 0), (nat_lit
  35253360067073)), ((nat_lit 0), (nat_lit 36288178749712)), ((nat_lit 0), (nat_lit
  36352603259153)), ((nat_lit 1048576), (nat_lit 4564455680)), ((nat_lit 1048576), (nat_lit
  68988965121)), ((nat_lit 1048576), (nat_lit 137709490432)), ((nat_lit 1048576), (nat_lit
  1103807647760)), ((nat_lit 1048576), (nat_lit 1168232157201)), ((nat_lit 1048576), (nat_lit
  1236952682512)), ((nat_lit 1048576), (nat_lit 1099780137218)), ((nat_lit 1048576), (nat_lit
  1104076153088)), ((nat_lit 1048576), (nat_lit 1168500662529)), ((nat_lit 1048576), (nat_lit
  2203319345168)), ((nat_lit 1048576), (nat_lit 2267743854609)), ((nat_lit 1048576), (nat_lit
  2199291834626)), ((nat_lit 1048576), (nat_lit 17596482060560)), ((nat_lit 1048576), (nat_lit
  17660906570001)), ((nat_lit 1048576), (nat_lit 17729627095312)), ((nat_lit 1048576), (nat_lit
  17592454550018)), ((nat_lit 1048576), (nat_lit 17596750565888)), ((nat_lit 1048576), (nat_lit
  17661175075329)), ((nat_lit 1048576), (nat_lit 18691697742098)), ((nat_lit 1048576), (nat_lit
  18695993757968)), ((nat_lit 1048576), (nat_lit 18760418267409)), ((nat_lit 1048576), (nat_lit
  18691966247426)), ((nat_lit 1048576), (nat_lit 19791209439506)), ((nat_lit 1048576), (nat_lit
  35188668170768)), ((nat_lit 1048576), (nat_lit 35253092680209)), ((nat_lit 1048576), (nat_lit
  35184640660226)), ((nat_lit 1048576), (nat_lit 36283883852306)), ((nat_lit 2097152), (nat_lit
  4297068816)), ((nat_lit 2097152), (nat_lit 68721578257)), ((nat_lit 2097152), (nat_lit
  137442103568)), ((nat_lit 2097152), (nat_lit 269558274)), ((nat_lit 2097152), (nat_lit
  4565574144)), ((nat_lit 2097152), (nat_lit 68990083585)), ((nat_lit 2097152), (nat_lit
  1099512750354)), ((nat_lit 2097152), (nat_lit 1103808766224)), ((nat_lit 2097152), (nat_lit
  1168233275665)), ((nat_lit 2097152), (nat_lit 1099781255682)), ((nat_lit 2097152), (nat_lit
  2199024447762)), ((nat_lit 2097152), (nat_lit 17592187163154)), ((nat_lit 2097152), (nat_lit
  17596483179024)), ((nat_lit 2097152), (nat_lit 17660907688465)), ((nat_lit 2097152), (nat_lit
  17592455668482)), ((nat_lit 2097152), (nat_lit 18691698860562)), ((nat_lit 2097152), (nat_lit
  35184373273362)), ((nat_lit 3145728), (nat_lit 2171410)), ((nat_lit 3145728), (nat_lit
  4298187280)), ((nat_lit 3145728), (nat_lit 68722696721)), ((nat_lit 3145728), (nat_lit
  270676738)), ((nat_lit 3145728), (nat_lit 1099513868818)), ((nat_lit 3145728), (nat_lit
  17592188281618)), ((nat_lit 4194304), (nat_lit 3289874))]
/-- The packed raises of the exponents of numerators. -/
def Et13 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 4564455680)), ((nat_lit 1048576),
  (nat_lit 68988965121)),
  ((nat_lit 1048576), (nat_lit 137709490432)), ((nat_lit 1048576), (nat_lit 1103807647760)),
  ((nat_lit 1048576), (nat_lit 1168232157201)), ((nat_lit 1048576), (nat_lit 1236952682512)),
  ((nat_lit 1048576), (nat_lit 1099780137218)), ((nat_lit 1048576), (nat_lit 1104076153088)),
  ((nat_lit 1048576), (nat_lit 1168500662529)), ((nat_lit 1048576), (nat_lit 2203319345168)),
  ((nat_lit 1048576), (nat_lit 2267743854609)), ((nat_lit 1048576), (nat_lit 2199291834626)),
  ((nat_lit 1048576), (nat_lit 17596482060560)), ((nat_lit 1048576), (nat_lit 17660906570001)),
  ((nat_lit 1048576), (nat_lit 17729627095312)), ((nat_lit 1048576), (nat_lit 17592454550018)),
  ((nat_lit 1048576), (nat_lit 17596750565888)), ((nat_lit 1048576), (nat_lit 17661175075329)),
  ((nat_lit 1048576), (nat_lit 18691697742098)), ((nat_lit 1048576), (nat_lit 18695993757968)),
  ((nat_lit 1048576), (nat_lit 18760418267409)), ((nat_lit 1048576), (nat_lit 18691966247426)),
  ((nat_lit 1048576), (nat_lit 19791209439506)), ((nat_lit 1048576), (nat_lit 35188668170768)),
  ((nat_lit 1048576), (nat_lit 35253092680209)), ((nat_lit 1048576), (nat_lit 35184640660226)),
  ((nat_lit 1048576), (nat_lit 36283883852306)), ((nat_lit 2097152), (nat_lit 4297068816)),
  ((nat_lit 2097152), (nat_lit 68721578257)), ((nat_lit 2097152), (nat_lit 137442103568)),
  ((nat_lit 2097152), (nat_lit 269558274)), ((nat_lit 2097152), (nat_lit 4565574144)), ((nat_lit
  2097152), (nat_lit 68990083585)), ((nat_lit 2097152), (nat_lit 1099512750354)), ((nat_lit
  2097152), (nat_lit 1103808766224)), ((nat_lit 2097152), (nat_lit 1168233275665)), ((nat_lit
  2097152), (nat_lit 1099781255682)), ((nat_lit 2097152), (nat_lit 2199024447762)), ((nat_lit
  2097152), (nat_lit 17592187163154)), ((nat_lit 2097152), (nat_lit 17596483179024)), ((nat_lit
  2097152), (nat_lit 17660907688465)), ((nat_lit 2097152), (nat_lit 17592455668482)), ((nat_lit
  2097152), (nat_lit 18691698860562)), ((nat_lit 2097152), (nat_lit 35184373273362)), ((nat_lit
  3145728), (nat_lit 2171410)), ((nat_lit 3145728), (nat_lit 4298187280)), ((nat_lit 3145728),
  (nat_lit 68722696721)), ((nat_lit 3145728), (nat_lit 270676738)), ((nat_lit 3145728), (nat_lit
  1099513868818)), ((nat_lit 3145728), (nat_lit 17592188281618)), ((nat_lit 4194304), (nat_lit
  3289874))]
/-- The rows as pairs of natural numbers. -/
def V13 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], [(nat_lit 2),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C13 : Cols := ⟨[(nat_lit 1208924667819024474701822), (nat_lit 1237940038133584670199119871),
  (nat_lit
  1179438700313390873600), (nat_lit 1267650600227076481092681728000), (nat_lit
  1298074214633705754212218988134400), (nat_lit 4610557918422500354), (nat_lit 1127000493260800)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 4296015870), (nat_lit 68720525311), (nat_lit 268505328), (nat_lit 1099511697408),
  (nat_lit 17592186110208), (nat_lit 0), (nat_lit 1118464)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1183982), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
