/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 23 to 25 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 23: 5 lines -/

/-- The exponents of the class 23. -/
noncomputable def A23 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 4113), (nat_lit
  4114), (nat_lit 4368), (nat_lit 4369),
  (nat_lit 8209), (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit
  65809), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 23 with the total power of the variables off the face, packed. -/
def tE23 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  273) (nat_lit 0) .leaf) (nat_lit
  274) (nat_lit 0) .leaf) (nat_lit 4113) (nat_lit 0) (.node (.node .leaf (nat_lit 4114) (nat_lit
  0) .leaf) (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793)
  (nat_lit 0) (.node .leaf (nat_lit 65794) (nat_lit 0) .leaf))) (nat_lit 65808) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69634) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit
  69649) (nat_lit 0) .leaf)) (nat_lit 69888) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node
  .leaf (nat_lit 73744) (nat_lit 0) .leaf)))) (nat_lit 73984) (nat_lit 0) (.node (.node (.node
  (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf)
  (nat_lit 135169) (nat_lit 0) (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit
  135424) (nat_lit 0) .leaf)) (nat_lit 1048593) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1048594) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0)
  (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf))) (nat_lit 1048849) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit 0) .leaf)
  (nat_lit 1052688) (nat_lit 0) (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf)) (nat_lit
  1052928) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit
  1052944) (nat_lit 0) .leaf) (nat_lit 1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784)
  (nat_lit 0) .leaf))))) (nat_lit 1057024) (nat_lit 0) (.node (.node (.node (.node (.node (.node
  .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit
  1114128) (nat_lit 0) (.node (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf) (nat_lit 1114368)
  (nat_lit 0) .leaf)) (nat_lit 1114369) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114384)
  (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf) (nat_lit 1118209) (nat_lit 0) (.node
  .leaf (nat_lit 1118224) (nat_lit 0) .leaf))) (nat_lit 1118464) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit
  1179664) (nat_lit 0) (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit 1183744)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097153) (nat_lit 0) .leaf) (nat_lit 2097154)
  (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) (.node .leaf (nat_lit 2097169) (nat_lit 0)
  .leaf)))) (nat_lit 2097408) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2097409) (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0)
  (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) .leaf))
  (nat_lit 2101504) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2105344) (nat_lit 0) .leaf)
  (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) (.node .leaf (nat_lit
  2162704) (nat_lit 0) .leaf))) (nat_lit 2162944) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728)
  (nat_lit 0) (.node .leaf (nat_lit 3145729) (nat_lit 0) .leaf)) (nat_lit 3145744) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 3145984) (nat_lit 0) .leaf) (nat_lit 3149824) (nat_lit 0)
  .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E23 : List (List ℕ) := (keysK tE23).map (digsK 6)
/-- The rows of the class 23, with the losses. -/
def U23 : List (List ℤ) := [[0, -1, 0, 0, 0, 1], [0, 0, -1, 0, 0, 1], [0, 0, 1, 1, 0, -1, 1], [0,
  1, 0, 0, 1, -1, 1], [1,
  1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1,
  -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0,
  0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 23. -/
def S23 : List (List ℤ × List (List ℤ)) := [([0, -1, 0, 0, 0, 1], [[0, 1, 0, 0, 0, 1], [0, 1, 0,
  0, 3, 1], [0, 1, 0, 3, 0, 1], [0, 1, 3, 0,
  0, 1], [3, 1, 0, 0, 0, 1]]), ([0, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 1, 1],
  [0, 0, 3, 0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 0, 1, 1], [0, 0,
  1, 0, 3, 1], [0, 0, 1, 2, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 3, 1], [1, 0, 0, 2, 1, 1]]),
  ([1, 1, 1, 0, 1, -2, 1], [[0, 1, 0, 0, 1, 1], [0, 1, 0, 2, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1,
  2, 0, 1], [1, 1, 0, 0, 0, 1], [1, 1, 0, 2, 0, 1]]), ([0, 0, -1, 0, 0, 1], [[0, 1, 1, 0, 2, 1],
  [2, 0, 1, 0, 1, 1], [2, 1, 1, 0, 0, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1,
  0, 1, 2, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 1, 0, 1, 0, 1], [2, 0, 0, 1, 1, 1], [2,
  1, 0, 1, 0, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 2, 1], [1, 0, 1, 0,
  1, 1], [1, 0, 1, 0, 2, 1]]), ([1, 1, 1, 1, 1, -3, 1], [[0, 1, 1, 0, 1, 1], [0, 1, 1, 1, 0, 1],
  [1, 1, 1, 0, 0, 1]])]
theorem ok23 : FacetFamily.Ok 5 (A23.map fun a => (a, 1)) U23 ![20, 16, 16, 24, 24] 27 4 S23 :=
  by decide +kernel
/-- The facet family of the class 23. -/
noncomputable def F23 : FacetFamily 5 := FacetFamily.ofCheck (A23.map fun a => (a, 1)) U23 _ _ 4
  S23 ok23
/-- The packed raises of the exponents. -/
def As23 : List ℕ := [(nat_lit 18760435105792), (nat_lit 36352907476992), (nat_lit
  300166691225616), (nat_lit
  317759163596816), (nat_lit 282643224658176), (nat_lit 300235697029376), (nat_lit
  581641953149200), (nat_lit 564118486581760), (nat_lit 4521260534005761), (nat_lit
  4538853006376961), (nat_lit 4504767859593216), (nat_lit 4522360331964416), (nat_lit
  4802666790125585), (nat_lit 4820259262496785), (nat_lit 4786174115713040), (nat_lit
  4803766588084240), (nat_lit 4785143323558145), (nat_lit 4802735795929345), (nat_lit
  4786243121516800), (nat_lit 5084142052049169), (nat_lit 5067649377636624), (nat_lit
  5066618585481729), (nat_lit 9024860430864385), (nat_lit 9008367756451840), (nat_lit
  9306266686984209), (nat_lit 9289774012571664), (nat_lit 9288743220416769)]
/-- The packed raises of all exponents. -/
def Es23 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18760435105792)), ((nat_lit 0), (nat_lit
  36352907476992)), ((nat_lit 0),
  (nat_lit 300166691225616)), ((nat_lit 0), (nat_lit 317759163596816)), ((nat_lit 0), (nat_lit
  282643224658176)), ((nat_lit 0), (nat_lit 300235697029376)), ((nat_lit 0), (nat_lit
  581641953149200)), ((nat_lit 0), (nat_lit 564118486581760)), ((nat_lit 0), (nat_lit
  4521260534005761)), ((nat_lit 0), (nat_lit 4538853006376961)), ((nat_lit 0), (nat_lit
  4504767859593216)), ((nat_lit 0), (nat_lit 4522360331964416)), ((nat_lit 0), (nat_lit
  4802666790125585)), ((nat_lit 0), (nat_lit 4820259262496785)), ((nat_lit 0), (nat_lit
  4786174115713040)), ((nat_lit 0), (nat_lit 4803766588084240)), ((nat_lit 0), (nat_lit
  4785143323558145)), ((nat_lit 0), (nat_lit 4802735795929345)), ((nat_lit 0), (nat_lit
  4786243121516800)), ((nat_lit 0), (nat_lit 5084142052049169)), ((nat_lit 0), (nat_lit
  5067649377636624)), ((nat_lit 0), (nat_lit 5066618585481729)), ((nat_lit 0), (nat_lit
  9024860430864385)), ((nat_lit 0), (nat_lit 9008367756451840)), ((nat_lit 0), (nat_lit
  9306266686984209)), ((nat_lit 0), (nat_lit 9289774012571664)), ((nat_lit 0), (nat_lit
  9288743220416769)), ((nat_lit 1048576), (nat_lit 18691715633168)), ((nat_lit 1048576), (nat_lit
  36284188004368)), ((nat_lit 1048576), (nat_lit 17660923478273)), ((nat_lit 1048576), (nat_lit
  35253395849473)), ((nat_lit 1048576), (nat_lit 1168249065728)), ((nat_lit 1048576), (nat_lit
  18760721436928)), ((nat_lit 1048576), (nat_lit 299067179598097)), ((nat_lit 1048576), (nat_lit
  316659651969297)), ((nat_lit 1048576), (nat_lit 282574505185552)), ((nat_lit 1048576), (nat_lit
  300166977556752)), ((nat_lit 1048576), (nat_lit 281543713030657)), ((nat_lit 1048576), (nat_lit
  299136185401857)), ((nat_lit 1048576), (nat_lit 282643510989312)), ((nat_lit 1048576), (nat_lit
  580542441521681)), ((nat_lit 1048576), (nat_lit 564049767109136)), ((nat_lit 1048576), (nat_lit
  563018974954241)), ((nat_lit 1048576), (nat_lit 4521191814533137)), ((nat_lit 1048576), (nat_lit
  4538784286904337)), ((nat_lit 1048576), (nat_lit 4504699140120592)), ((nat_lit 1048576),
  (nat_lit 4522291612491792)), ((nat_lit 1048576), (nat_lit 4503668347965697)), ((nat_lit
  1048576), (nat_lit 4521260820336897)), ((nat_lit 1048576), (nat_lit 4504768145924352)),
  ((nat_lit 1048576), (nat_lit 4785074604085521)), ((nat_lit 1048576), (nat_lit
  4802667076456721)), ((nat_lit 1048576), (nat_lit 4786174402044176)), ((nat_lit 1048576),
  (nat_lit 4785143609889281)), ((nat_lit 1048576), (nat_lit 5066549866009105)), ((nat_lit
  1048576), (nat_lit 9024791711391761)), ((nat_lit 1048576), (nat_lit 9008299036979216)),
  ((nat_lit 1048576), (nat_lit 9007268244824321)), ((nat_lit 1048576), (nat_lit
  9288674500944145)), ((nat_lit 2097152), (nat_lit 17592204005649)), ((nat_lit 2097152), (nat_lit
  35184676376849)), ((nat_lit 2097152), (nat_lit 1099529593104)), ((nat_lit 2097152), (nat_lit
  18692001964304)), ((nat_lit 2097152), (nat_lit 68737438209)), ((nat_lit 2097152), (nat_lit
  17661209809409)), ((nat_lit 2097152), (nat_lit 1168535396864)), ((nat_lit 2097152), (nat_lit
  281474993558033)), ((nat_lit 2097152), (nat_lit 299067465929233)), ((nat_lit 2097152), (nat_lit
  282574791516688)), ((nat_lit 2097152), (nat_lit 281543999361793)), ((nat_lit 2097152), (nat_lit
  562950255481617)), ((nat_lit 2097152), (nat_lit 4503599628493073)), ((nat_lit 2097152), (nat_lit
  4521192100864273)), ((nat_lit 2097152), (nat_lit 4504699426451728)), ((nat_lit 2097152),
  (nat_lit 4503668634296833)), ((nat_lit 2097152), (nat_lit 4785074890416657)), ((nat_lit
  2097152), (nat_lit 9007199525351697)), ((nat_lit 3145728), (nat_lit 17965585)), ((nat_lit
  3145728), (nat_lit 17592490336785)), ((nat_lit 3145728), (nat_lit 1099815924240)), ((nat_lit
  3145728), (nat_lit 69023769345)), ((nat_lit 3145728), (nat_lit 281475279889169)), ((nat_lit
  3145728), (nat_lit 4503599914824209)), ((nat_lit 4194304), (nat_lit 304296721))]
/-- The packed raises of the exponents of numerators. -/
def Et23 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 18691715633168)), ((nat_lit 1048576),
  (nat_lit 36284188004368)),
  ((nat_lit 1048576), (nat_lit 17660923478273)), ((nat_lit 1048576), (nat_lit 35253395849473)),
  ((nat_lit 1048576), (nat_lit 1168249065728)), ((nat_lit 1048576), (nat_lit 18760721436928)),
  ((nat_lit 1048576), (nat_lit 299067179598097)), ((nat_lit 1048576), (nat_lit 316659651969297)),
  ((nat_lit 1048576), (nat_lit 282574505185552)), ((nat_lit 1048576), (nat_lit 300166977556752)),
  ((nat_lit 1048576), (nat_lit 281543713030657)), ((nat_lit 1048576), (nat_lit 299136185401857)),
  ((nat_lit 1048576), (nat_lit 282643510989312)), ((nat_lit 1048576), (nat_lit 580542441521681)),
  ((nat_lit 1048576), (nat_lit 564049767109136)), ((nat_lit 1048576), (nat_lit 563018974954241)),
  ((nat_lit 1048576), (nat_lit 4521191814533137)), ((nat_lit 1048576), (nat_lit
  4538784286904337)), ((nat_lit 1048576), (nat_lit 4504699140120592)), ((nat_lit 1048576),
  (nat_lit 4522291612491792)), ((nat_lit 1048576), (nat_lit 4503668347965697)), ((nat_lit
  1048576), (nat_lit 4521260820336897)), ((nat_lit 1048576), (nat_lit 4504768145924352)),
  ((nat_lit 1048576), (nat_lit 4785074604085521)), ((nat_lit 1048576), (nat_lit
  4802667076456721)), ((nat_lit 1048576), (nat_lit 4786174402044176)), ((nat_lit 1048576),
  (nat_lit 4785143609889281)), ((nat_lit 1048576), (nat_lit 5066549866009105)), ((nat_lit
  1048576), (nat_lit 9024791711391761)), ((nat_lit 1048576), (nat_lit 9008299036979216)),
  ((nat_lit 1048576), (nat_lit 9007268244824321)), ((nat_lit 1048576), (nat_lit
  9288674500944145)), ((nat_lit 2097152), (nat_lit 17592204005649)), ((nat_lit 2097152), (nat_lit
  35184676376849)), ((nat_lit 2097152), (nat_lit 1099529593104)), ((nat_lit 2097152), (nat_lit
  18692001964304)), ((nat_lit 2097152), (nat_lit 68737438209)), ((nat_lit 2097152), (nat_lit
  17661209809409)), ((nat_lit 2097152), (nat_lit 1168535396864)), ((nat_lit 2097152), (nat_lit
  281474993558033)), ((nat_lit 2097152), (nat_lit 299067465929233)), ((nat_lit 2097152), (nat_lit
  282574791516688)), ((nat_lit 2097152), (nat_lit 281543999361793)), ((nat_lit 2097152), (nat_lit
  562950255481617)), ((nat_lit 2097152), (nat_lit 4503599628493073)), ((nat_lit 2097152), (nat_lit
  4521192100864273)), ((nat_lit 2097152), (nat_lit 4504699426451728)), ((nat_lit 2097152),
  (nat_lit 4503668634296833)), ((nat_lit 2097152), (nat_lit 4785074890416657)), ((nat_lit
  2097152), (nat_lit 9007199525351697)), ((nat_lit 3145728), (nat_lit 17965585)), ((nat_lit
  3145728), (nat_lit 17592490336785)), ((nat_lit 3145728), (nat_lit 1099815924240)), ((nat_lit
  3145728), (nat_lit 69023769345)), ((nat_lit 3145728), (nat_lit 281475279889169)), ((nat_lit
  3145728), (nat_lit 4503599914824209)), ((nat_lit 4194304), (nat_lit 304296721))]
/-- The rows as pairs of natural numbers. -/
def V23 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C23 : Cols := ⟨[(nat_lit 1298074213425962833187216344219648), (nat_lit
  1267649392484155456090038861823),
  (nat_lit 1236732295211434867162086400), (nat_lit 1329227995783708128828734653124837376),
  (nat_lit 1361129467683752646108271561716290027520), (nat_lit 4832159195500454851118081),
  (nat_lit 1181745669222511411200)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 17592472371200), (nat_lit 1099797958655), (nat_lit
  69005803760), (nat_lit 281475261923584), (nat_lit 4503599896858624), (nat_lit 0), (nat_lit
  286331136)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  841027823), (nat_lit 0)]⟩
/-! ### The class 24: 5 lines -/

/-- The exponents of the class 24. -/
noncomputable def A24 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  4609), (nat_lit 4624), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65808), (nat_lit 65824), (nat_lit 66049), (nat_lit
  66064), (nat_lit 69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889),
  (nat_lit 69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 24 with the total power of the variables off the face, packed. -/
def tE24 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) (.node (.node .leaf (nat_lit 4609)
  (nat_lit 0) .leaf) (nat_lit 4624) (nat_lit 0) .leaf)) (nat_lit 8449) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit
  65808) (nat_lit 0) (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf))) (nat_lit 66049) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf)) (nat_lit
  69888) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) (.node .leaf (nat_lit 73729) (nat_lit 0)
  .leaf)))) (nat_lit 73744) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 73984)
  (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) (.node
  (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) .leaf)) (nat_lit
  135424) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit
  1048848) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node .leaf (nat_lit 1049089)
  (nat_lit 0) .leaf))) (nat_lit 1049104) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit
  1052673) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0)
  (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf)) (nat_lit 1052929) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit
  1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf))))) (nat_lit 1057024)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf)
  (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) (.node (.node .leaf (nat_lit
  1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) .leaf)) (nat_lit 1114384) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0)
  .leaf) (nat_lit 1118209) (nat_lit 0) (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf)))
  (nat_lit 1118464) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1122304) (nat_lit 0)
  .leaf) (nat_lit 1179649) (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) (.node .leaf (nat_lit
  1179904) (nat_lit 0) .leaf)) (nat_lit 1183744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  2097153) (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit 2097184) (nat_lit 0)
  (.node .leaf (nat_lit 2097408) (nat_lit 0) .leaf)))) (nat_lit 2097409) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf) (nat_lit 2097664) (nat_lit 0)
  .leaf) (nat_lit 2101248) (nat_lit 0) (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf)
  (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 2105344) (nat_lit 0) .leaf) (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit 2162689)
  (nat_lit 0) (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf))) (nat_lit 2162944) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 2228224)
  (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) (.node .leaf (nat_lit 3145729) (nat_lit 0)
  .leaf)) (nat_lit 3145744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145984) (nat_lit 0)
  .leaf) (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit
  4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E24 : List (List ℕ) := (keysK tE24).map (digsK 6)
/-- The rows of the class 24, with the losses. -/
def U24 : List (List ℤ) := [[-2, -1, 0, 0, 0, 2], [0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 0, 1, -1, 1],
  [0, 0, 1, 1, 0, -1, 1],
  [0, 0, 1, 1, 1, -2, 1], [1, 1, 0, 0, 1, -1, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1],
  [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1],
  [-1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0,
  0, 0, 0], [1, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 24. -/
def S24 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 3, 1], [0, 0,
  0, 3, 0, 1], [0, 0, 3, 0, 0, 1], [0, 3, 0,
  0, 0, 1], [3, 0, 0, 0, 0, 1]]), ([1, 1, 0, 1, 1, -2, 1], [[0, 0, 1, 0, 2, 1], [0, 0, 1, 2, 0,
  1], [0, 0, 2, 0, 2, 1], [0, 0, 2, 2, 0, 1], [0, 2, 1, 0, 0, 1], [0, 2, 2, 0, 0, 1], [2, 0, 1, 0,
  0, 1], [2, 0, 2, 0, 0, 1]]), ([1, 1, 1, 0, 1, -2, 1], [[0, 0, 0, 1, 2, 1], [0, 0, 0, 2, 2, 1],
  [0, 0, 1, 1, 1, 1], [0, 1, 1, 1, 0, 1], [0, 2, 0, 1, 0, 1], [0, 2, 0, 2, 0, 1], [1, 0, 1, 1, 0,
  1], [2, 0, 0, 1, 0, 1], [2, 0, 0, 2, 0, 1]]), ([1, 1, 0, 0, 1, -1, 1], [[0, 0, 1, 2, 1, 1], [0,
  0, 2, 1, 1, 1], [0, 1, 1, 2, 0, 1], [0, 1, 2, 1, 0, 1], [1, 0, 1, 2, 0, 1], [1, 0, 2, 1, 0,
  1]]), ([1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 3, 1], [0, 1, 0, 0, 2, 1], [0, 1, 0, 0, 3, 1], [0,
  1, 1, 0, 1, 1], [0, 1, 2, 0, 1, 1], [1, 0, 0, 0, 2, 1], [1, 0, 0, 0, 3, 1], [1, 0, 1, 0, 1, 1],
  [1, 0, 2, 0, 1, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 1, 2, 1], [0, 1, 0, 1, 1, 1], [0, 1,
  0, 2, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 2, 1, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 1, 0, 1, 2,
  1], [0, 1, 1, 0, 2, 1], [0, 2, 0, 0, 1, 1], [0, 2, 0, 0, 2, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 0,
  2, 1], [2, 0, 0, 0, 1, 1], [2, 0, 0, 0, 2, 1]]), ([-2, -1, 0, 0, 0, 2], []), ([0, 0, 0, 1, 1,
  -1, 1], [[0, 2, 1, 0, 1, 1], [0, 2, 1, 1, 0, 1]]), ([0, 0, 1, 0, 1, -1, 1], [[0, 2, 0, 1, 1,
  1]]), ([0, 0, 1, 1, 1, -2, 1], []), ([0, 0, 1, 1, 0, -1, 1], [])]
theorem ok24 : FacetFamily.Ok 5 (A24.map fun a => (a, 1)) U24 ![10, 16, 25, 25, 25] 27 4 S24 :=
  by decide +kernel
/-- The facet family of the class 24. -/
noncomputable def F24 : FacetFamily 5 := FacetFamily.ofCheck (A24.map fun a => (a, 1)) U24 _ _ 4
  S24 ok24
/-- The packed raises of the exponents. -/
def As24 : List ℕ := [(nat_lit 296372885381820977152), (nat_lit 19671724276177702913), (nat_lit
  38118487114885632000), (nat_lit 297525825651140010240), (nat_lit 20824664545496736001), (nat_lit
  296444961667841859600), (nat_lit 19743800562198585361), (nat_lit 296305330356602536192),
  (nat_lit 19604169250959261953), (nat_lit 38050932089667191040), (nat_lit 297458270625921569280),
  (nat_lit 20757109520278295041), (nat_lit 295224466373304385552), (nat_lit 18523305267661111313),
  (nat_lit 36970068106369040400), (nat_lit 1229482698272215314), (nat_lit 296377406642623418640),
  (nat_lit 19676245536980144401), (nat_lit 2382422967591248402), (nat_lit 295296542659325268000),
  (nat_lit 18595381553681993761), (nat_lit 1301558984293097762), (nat_lit 296309851617404977680),
  (nat_lit 19608690511761703441), (nat_lit 295228987634106827040), (nat_lit 18527826528463552801),
  (nat_lit 1234003959074656802)]
/-- The packed raises of all exponents. -/
def Es24 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 296372885381820977152)), ((nat_lit 0), (nat_lit
  19671724276177702913)),
  ((nat_lit 0), (nat_lit 38118487114885632000)), ((nat_lit 0), (nat_lit 297525825651140010240)),
  ((nat_lit 0), (nat_lit 20824664545496736001)), ((nat_lit 0), (nat_lit 296444961667841859600)),
  ((nat_lit 0), (nat_lit 19743800562198585361)), ((nat_lit 0), (nat_lit 296305330356602536192)),
  ((nat_lit 0), (nat_lit 19604169250959261953)), ((nat_lit 0), (nat_lit 38050932089667191040)),
  ((nat_lit 0), (nat_lit 297458270625921569280)), ((nat_lit 0), (nat_lit 20757109520278295041)),
  ((nat_lit 0), (nat_lit 295224466373304385552)), ((nat_lit 0), (nat_lit 18523305267661111313)),
  ((nat_lit 0), (nat_lit 36970068106369040400)), ((nat_lit 0), (nat_lit 1229482698272215314)),
  ((nat_lit 0), (nat_lit 296377406642623418640)), ((nat_lit 0), (nat_lit 19676245536980144401)),
  ((nat_lit 0), (nat_lit 2382422967591248402)), ((nat_lit 0), (nat_lit 295296542659325268000)),
  ((nat_lit 0), (nat_lit 18595381553681993761)), ((nat_lit 0), (nat_lit 1301558984293097762)),
  ((nat_lit 0), (nat_lit 296309851617404977680)), ((nat_lit 0), (nat_lit 19608690511761703441)),
  ((nat_lit 0), (nat_lit 295228987634106827040)), ((nat_lit 0), (nat_lit 18527826528463552801)),
  ((nat_lit 0), (nat_lit 1234003959074656802)), ((nat_lit 1048576), (nat_lit
  296300827860798542080)), ((nat_lit 1048576), (nat_lit 19599666755155267841)), ((nat_lit
  1048576), (nat_lit 38046429593863196928)), ((nat_lit 1048576), (nat_lit 297453768130117575168)),
  ((nat_lit 1048576), (nat_lit 20752607024474300929)), ((nat_lit 1048576), (nat_lit
  295219963877500391440)), ((nat_lit 1048576), (nat_lit 18518802771857117201)), ((nat_lit
  1048576), (nat_lit 36965565610565046288)), ((nat_lit 1048576), (nat_lit 1224980202468221202)),
  ((nat_lit 1048576), (nat_lit 296372904146819424528)), ((nat_lit 1048576), (nat_lit
  19671743041176150289)), ((nat_lit 1048576), (nat_lit 2377920471787254290)), ((nat_lit 1048576),
  (nat_lit 295292040163521273888)), ((nat_lit 1048576), (nat_lit 18590879057877999649)), ((nat_lit
  1048576), (nat_lit 1297056488489103650)), ((nat_lit 1048576), (nat_lit 295152408852281950480)),
  ((nat_lit 1048576), (nat_lit 18451247746638676241)), ((nat_lit 1048576), (nat_lit
  36898010585346605328)), ((nat_lit 1048576), (nat_lit 1157425177249780242)), ((nat_lit 1048576),
  (nat_lit 296305349121600983568)), ((nat_lit 1048576), (nat_lit 19604188015957709329)), ((nat_lit
  1048576), (nat_lit 2310365446568813330)), ((nat_lit 1048576), (nat_lit 76561193951629602)),
  ((nat_lit 1048576), (nat_lit 295224485138302832928)), ((nat_lit 1048576), (nat_lit
  18523324032659558689)), ((nat_lit 1048576), (nat_lit 1229501463270662690)), ((nat_lit 1048576),
  (nat_lit 148637479972512050)), ((nat_lit 1048576), (nat_lit 295156930113084391968)), ((nat_lit
  1048576), (nat_lit 18455769007441117729)), ((nat_lit 1048576), (nat_lit 1161946438052221730)),
  ((nat_lit 1048576), (nat_lit 81082454754071090)), ((nat_lit 2097152), (nat_lit
  295147906356477956368)), ((nat_lit 2097152), (nat_lit 18446745250834682129)), ((nat_lit
  2097152), (nat_lit 36893508089542611216)), ((nat_lit 2097152), (nat_lit 1152922681445786130)),
  ((nat_lit 2097152), (nat_lit 296300846625796989456)), ((nat_lit 2097152), (nat_lit
  19599685520153715217)), ((nat_lit 2097152), (nat_lit 2305862950764819218)), ((nat_lit 2097152),
  (nat_lit 72058698147635490)), ((nat_lit 2097152), (nat_lit 295219982642498838816)), ((nat_lit
  2097152), (nat_lit 18518821536855564577)), ((nat_lit 2097152), (nat_lit 1224998967466668578)),
  ((nat_lit 2097152), (nat_lit 144134984168517938)), ((nat_lit 2097152), (nat_lit
  4503672929194530)), ((nat_lit 2097152), (nat_lit 295152427617280397856)), ((nat_lit 2097152),
  (nat_lit 18451266511637123617)), ((nat_lit 2097152), (nat_lit 1157443942248227618)), ((nat_lit
  2097152), (nat_lit 76579958950076978)), ((nat_lit 2097152), (nat_lit 9024933731636018)),
  ((nat_lit 3145728), (nat_lit 1177125200418)), ((nat_lit 3145728), (nat_lit
  295147925121476403744)), ((nat_lit 3145728), (nat_lit 18446764015833129505)), ((nat_lit
  3145728), (nat_lit 1152941446444233506)), ((nat_lit 3145728), (nat_lit 72077463146082866)),
  ((nat_lit 3145728), (nat_lit 4522437927641906)), ((nat_lit 4194304), (nat_lit 19942123647794))]
/-- The packed raises of the exponents of numerators. -/
def Et24 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 296300827860798542080)), ((nat_lit
  1048576), (nat_lit
  19599666755155267841)), ((nat_lit 1048576), (nat_lit 38046429593863196928)), ((nat_lit 1048576),
  (nat_lit 297453768130117575168)), ((nat_lit 1048576), (nat_lit 20752607024474300929)), ((nat_lit
  1048576), (nat_lit 295219963877500391440)), ((nat_lit 1048576), (nat_lit 18518802771857117201)),
  ((nat_lit 1048576), (nat_lit 36965565610565046288)), ((nat_lit 1048576), (nat_lit
  1224980202468221202)), ((nat_lit 1048576), (nat_lit 296372904146819424528)), ((nat_lit 1048576),
  (nat_lit 19671743041176150289)), ((nat_lit 1048576), (nat_lit 2377920471787254290)), ((nat_lit
  1048576), (nat_lit 295292040163521273888)), ((nat_lit 1048576), (nat_lit 18590879057877999649)),
  ((nat_lit 1048576), (nat_lit 1297056488489103650)), ((nat_lit 1048576), (nat_lit
  295152408852281950480)), ((nat_lit 1048576), (nat_lit 18451247746638676241)), ((nat_lit
  1048576), (nat_lit 36898010585346605328)), ((nat_lit 1048576), (nat_lit 1157425177249780242)),
  ((nat_lit 1048576), (nat_lit 296305349121600983568)), ((nat_lit 1048576), (nat_lit
  19604188015957709329)), ((nat_lit 1048576), (nat_lit 2310365446568813330)), ((nat_lit 1048576),
  (nat_lit 76561193951629602)), ((nat_lit 1048576), (nat_lit 295224485138302832928)), ((nat_lit
  1048576), (nat_lit 18523324032659558689)), ((nat_lit 1048576), (nat_lit 1229501463270662690)),
  ((nat_lit 1048576), (nat_lit 148637479972512050)), ((nat_lit 1048576), (nat_lit
  295156930113084391968)), ((nat_lit 1048576), (nat_lit 18455769007441117729)), ((nat_lit
  1048576), (nat_lit 1161946438052221730)), ((nat_lit 1048576), (nat_lit 81082454754071090)),
  ((nat_lit 2097152), (nat_lit 295147906356477956368)), ((nat_lit 2097152), (nat_lit
  18446745250834682129)), ((nat_lit 2097152), (nat_lit 36893508089542611216)), ((nat_lit 2097152),
  (nat_lit 1152922681445786130)), ((nat_lit 2097152), (nat_lit 296300846625796989456)), ((nat_lit
  2097152), (nat_lit 19599685520153715217)), ((nat_lit 2097152), (nat_lit 2305862950764819218)),
  ((nat_lit 2097152), (nat_lit 72058698147635490)), ((nat_lit 2097152), (nat_lit
  295219982642498838816)), ((nat_lit 2097152), (nat_lit 18518821536855564577)), ((nat_lit
  2097152), (nat_lit 1224998967466668578)), ((nat_lit 2097152), (nat_lit 144134984168517938)),
  ((nat_lit 2097152), (nat_lit 4503672929194530)), ((nat_lit 2097152), (nat_lit
  295152427617280397856)), ((nat_lit 2097152), (nat_lit 18451266511637123617)), ((nat_lit
  2097152), (nat_lit 1157443942248227618)), ((nat_lit 2097152), (nat_lit 76579958950076978)),
  ((nat_lit 2097152), (nat_lit 9024933731636018)), ((nat_lit 3145728), (nat_lit 1177125200418)),
  ((nat_lit 3145728), (nat_lit 295147925121476403744)), ((nat_lit 3145728), (nat_lit
  18446764015833129505)), ((nat_lit 3145728), (nat_lit 1152941446444233506)), ((nat_lit 3145728),
  (nat_lit 72077463146082866)), ((nat_lit 3145728), (nat_lit 4522437927641906)), ((nat_lit
  4194304), (nat_lit 19942123647794))]
/-- The rows as pairs of natural numbers. -/
def V24 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], [(nat_lit 2),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C24 : Cols := ⟨[(nat_lit 1496577676626843260311920588169682895517761427996670), (nat_lit
  1461501637329574989551004300925366409742436532223), (nat_lit
  1427247691378031228377752996787218201548161024), (nat_lit
  1393795246979510026665226369310905702810624), (nat_lit
  1359801537763421512907379883282604753920), (nat_lit 5313015222717470547707361157060754434),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 295147923944351203326), (nat_lit
  18446762838707929087), (nat_lit 1152940269319033088), (nat_lit 72076286020882448), (nat_lit
  4521260802441488), (nat_lit 0), (nat_lit 18764998447376)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 55117870141710), (nat_lit 0)]⟩
/-! ### The class 25: 5 lines -/

/-- The exponents of the class 25. -/
noncomputable def A25 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 8449),
  (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit 65808), (nat_lit 65809), (nat_lit
  65824), (nat_lit 69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664),
  (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit
  73984), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit
  135424)].map (digsK 5)
/-- The exponents of the class 25 with the total power of the variables off the face, packed. -/
def tE25 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 8449) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit
  65794) (nat_lit 0) (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65809) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0)
  .leaf) (nat_lit 69634) (nat_lit 0) (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf)
  (nat_lit 69649) (nat_lit 0) .leaf)) (nat_lit 69664) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit
  0) (.node .leaf (nat_lit 73729) (nat_lit 0) .leaf)))) (nat_lit 73744) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0)
  .leaf) (nat_lit 131344) (nat_lit 0) (.node (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf)
  (nat_lit 135184) (nat_lit 0) .leaf)) (nat_lit 135424) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit 1048848)
  (nat_lit 0) (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf))) (nat_lit 1048864) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674)
  (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) (.node (.node .leaf (nat_lit 1052689) (nat_lit
  0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf)) (nat_lit 1052928) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit
  1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf))))) (nat_lit 1057024)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf)
  (nat_lit 1114114) (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) (.node (.node .leaf (nat_lit
  1114129) (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) .leaf)) (nat_lit 1114368) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0)
  .leaf) (nat_lit 1118208) (nat_lit 0) (.node .leaf (nat_lit 1118209) (nat_lit 0) .leaf)))
  (nat_lit 1118224) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118464) (nat_lit 0)
  .leaf) (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) .leaf)) (nat_lit 1183744)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2097153) (nat_lit 0) .leaf) (nat_lit 2097154)
  (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) (.node .leaf (nat_lit 2097169) (nat_lit 0)
  .leaf)))) (nat_lit 2097184) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit
  2097408) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit 2097424) (nat_lit 0)
  (.node (.node .leaf (nat_lit 2101248) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) .leaf))
  (nat_lit 2101264) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101504) (nat_lit 0) .leaf)
  (nat_lit 2105344) (nat_lit 0) .leaf) (nat_lit 2162688) (nat_lit 0) (.node .leaf (nat_lit
  2162689) (nat_lit 0) .leaf))) (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 2228224)
  (nat_lit 0) (.node (.node .leaf (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit 3145729) (nat_lit
  0) .leaf)) (nat_lit 3145744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145984) (nat_lit
  0) .leaf) (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf
  (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E25 : List (List ℕ) := (keysK tE25).map (digsK 6)
/-- The rows of the class 25, with the losses. -/
def U25 : List (List ℤ) := [[0, 0, -1, 0, 0, 1], [0, 0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1, 1],
  [0, 0, 1, 1, 1, -2, 1],
  [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1],
  [-1, -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0,
  1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 25. -/
def S25 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1,
  0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0,
  0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, 1, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 1, 1],
  [0, 3, 0, 0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0,
  0, 1, 3, 1], [0, 2, 0, 1, 1, 1], [2, 0, 0, 1, 1, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 0, 1, 0, 1,
  1], [0, 0, 1, 1, 0, 1], [0, 2, 1, 0, 1, 1], [0, 2, 1, 1, 0, 1], [2, 0, 1, 0, 1, 1], [2, 0, 1, 1,
  0, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [0, 1, 0, 2, 1, 1],
  [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 0, 0, 2, 1, 1]]), ([1, 1, 1, 0, 1, -2, 1], [[0, 0,
  1, 2, 1, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 2, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 2, 0, 1]]),
  ([1, 1, 1, 1, 1, -3, 1], [[0, 0, 1, 0, 2, 1], [0, 0, 1, 1, 1, 1], [0, 1, 1, 0, 1, 1], [1, 0, 1,
  0, 1, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 1, 2, 1], [0, 1, 1, 0, 2, 1], [1, 0, 1, 0, 2,
  1]])]
theorem ok25 : FacetFamily.Ok 5 (A25.map fun a => (a, 1)) U25 ![17, 17, 19, 26, 26] 28 4 S25 :=
  by decide +kernel
/-- The facet family of the class 25. -/
noncomputable def F25 : FacetFamily 5 := FacetFamily.ofCheck (A25.map fun a => (a, 1)) U25 _ _ 4
  S25 ok25
/-- The packed raises of the exponents. -/
def As25 : List ℕ := [(nat_lit 299135899074816), (nat_lit 316728371446016), (nat_lit
  282643224658176), (nat_lit
  300235697029376), (nat_lit 283743022612736), (nat_lit 580611161002496), (nat_lit
  564118486585856), (nat_lit 4521260534005776), (nat_lit 4538853006376976), (nat_lit
  4504767859589136), (nat_lit 4522360331960336), (nat_lit 4505867657543696), (nat_lit
  4802666790125569), (nat_lit 4820259262496769), (nat_lit 4786174115708929), (nat_lit
  4803766588080129), (nat_lit 4787273913663489), (nat_lit 4785143323562256), (nat_lit
  4802735795933456), (nat_lit 4786243121516816), (nat_lit 5084142052053249), (nat_lit
  5067649377636609), (nat_lit 5066618585489936), (nat_lit 9024860430864416), (nat_lit
  9008367756447776), (nat_lit 9306266686984209), (nat_lit 9289774012567569), (nat_lit
  9288743220420896)]
/-- The packed raises of all exponents. -/
def Es25 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 299135899074816)), ((nat_lit 0), (nat_lit
  316728371446016)), ((nat_lit
  0), (nat_lit 282643224658176)), ((nat_lit 0), (nat_lit 300235697029376)), ((nat_lit 0), (nat_lit
  283743022612736)), ((nat_lit 0), (nat_lit 580611161002496)), ((nat_lit 0), (nat_lit
  564118486585856)), ((nat_lit 0), (nat_lit 4521260534005776)), ((nat_lit 0), (nat_lit
  4538853006376976)), ((nat_lit 0), (nat_lit 4504767859589136)), ((nat_lit 0), (nat_lit
  4522360331960336)), ((nat_lit 0), (nat_lit 4505867657543696)), ((nat_lit 0), (nat_lit
  4802666790125569)), ((nat_lit 0), (nat_lit 4820259262496769)), ((nat_lit 0), (nat_lit
  4786174115708929)), ((nat_lit 0), (nat_lit 4803766588080129)), ((nat_lit 0), (nat_lit
  4787273913663489)), ((nat_lit 0), (nat_lit 4785143323562256)), ((nat_lit 0), (nat_lit
  4802735795933456)), ((nat_lit 0), (nat_lit 4786243121516816)), ((nat_lit 0), (nat_lit
  5084142052053249)), ((nat_lit 0), (nat_lit 5067649377636609)), ((nat_lit 0), (nat_lit
  5066618585489936)), ((nat_lit 0), (nat_lit 9024860430864416)), ((nat_lit 0), (nat_lit
  9008367756447776)), ((nat_lit 0), (nat_lit 9306266686984209)), ((nat_lit 0), (nat_lit
  9289774012567569)), ((nat_lit 0), (nat_lit 9288743220420896)), ((nat_lit 1048576), (nat_lit
  17660923478288)), ((nat_lit 1048576), (nat_lit 35253395849488)), ((nat_lit 1048576), (nat_lit
  1168249061648)), ((nat_lit 1048576), (nat_lit 18760721432848)), ((nat_lit 1048576), (nat_lit
  2268047016208)), ((nat_lit 1048576), (nat_lit 299067179598081)), ((nat_lit 1048576), (nat_lit
  316659651969281)), ((nat_lit 1048576), (nat_lit 282574505181441)), ((nat_lit 1048576), (nat_lit
  300166977552641)), ((nat_lit 1048576), (nat_lit 283674303136001)), ((nat_lit 1048576), (nat_lit
  281543713034768)), ((nat_lit 1048576), (nat_lit 299136185405968)), ((nat_lit 1048576), (nat_lit
  282643510989328)), ((nat_lit 1048576), (nat_lit 580542441525761)), ((nat_lit 1048576), (nat_lit
  564049767109121)), ((nat_lit 1048576), (nat_lit 563018974962448)), ((nat_lit 1048576), (nat_lit
  4521191814529041)), ((nat_lit 1048576), (nat_lit 4538784286900241)), ((nat_lit 1048576),
  (nat_lit 4504699140112401)), ((nat_lit 1048576), (nat_lit 4522291612483601)), ((nat_lit
  1048576), (nat_lit 4505798938066961)), ((nat_lit 1048576), (nat_lit 4503668347965728)),
  ((nat_lit 1048576), (nat_lit 4521260820336928)), ((nat_lit 1048576), (nat_lit
  4504768145920288)), ((nat_lit 1048576), (nat_lit 4785074604085521)), ((nat_lit 1048576),
  (nat_lit 4802667076456721)), ((nat_lit 1048576), (nat_lit 4786174402040081)), ((nat_lit
  1048576), (nat_lit 4785143609893408)), ((nat_lit 1048576), (nat_lit 5066549866013201)),
  ((nat_lit 1048576), (nat_lit 9024791711387681)), ((nat_lit 1048576), (nat_lit
  9008299036971041)), ((nat_lit 1048576), (nat_lit 9007268244824368)), ((nat_lit 1048576),
  (nat_lit 9288674500944161)), ((nat_lit 2097152), (nat_lit 17592204001553)), ((nat_lit 2097152),
  (nat_lit 35184676372753)), ((nat_lit 2097152), (nat_lit 1099529584913)), ((nat_lit 2097152),
  (nat_lit 18692001956113)), ((nat_lit 2097152), (nat_lit 2199327539473)), ((nat_lit 2097152),
  (nat_lit 68737438240)), ((nat_lit 2097152), (nat_lit 17661209809440)), ((nat_lit 2097152),
  (nat_lit 1168535392800)), ((nat_lit 2097152), (nat_lit 281474993558033)), ((nat_lit 2097152),
  (nat_lit 299067465929233)), ((nat_lit 2097152), (nat_lit 282574791512593)), ((nat_lit 2097152),
  (nat_lit 281543999365920)), ((nat_lit 2097152), (nat_lit 562950255485713)), ((nat_lit 2097152),
  (nat_lit 4503599628488993)), ((nat_lit 2097152), (nat_lit 4521192100860193)), ((nat_lit
  2097152), (nat_lit 4504699426443553)), ((nat_lit 2097152), (nat_lit 4503668634296880)),
  ((nat_lit 2097152), (nat_lit 4785074890416673)), ((nat_lit 2097152), (nat_lit
  9007199525347633)), ((nat_lit 3145728), (nat_lit 17961505)), ((nat_lit 3145728), (nat_lit
  17592490332705)), ((nat_lit 3145728), (nat_lit 1099815916065)), ((nat_lit 3145728), (nat_lit
  69023769392)), ((nat_lit 3145728), (nat_lit 281475279889185)), ((nat_lit 3145728), (nat_lit
  4503599914820145)), ((nat_lit 4194304), (nat_lit 304292657))]
/-- The packed raises of the exponents of numerators. -/
def Et25 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 17660923478288)), ((nat_lit 1048576),
  (nat_lit 35253395849488)),
  ((nat_lit 1048576), (nat_lit 1168249061648)), ((nat_lit 1048576), (nat_lit 18760721432848)),
  ((nat_lit 1048576), (nat_lit 2268047016208)), ((nat_lit 1048576), (nat_lit 299067179598081)),
  ((nat_lit 1048576), (nat_lit 316659651969281)), ((nat_lit 1048576), (nat_lit 282574505181441)),
  ((nat_lit 1048576), (nat_lit 300166977552641)), ((nat_lit 1048576), (nat_lit 283674303136001)),
  ((nat_lit 1048576), (nat_lit 281543713034768)), ((nat_lit 1048576), (nat_lit 299136185405968)),
  ((nat_lit 1048576), (nat_lit 282643510989328)), ((nat_lit 1048576), (nat_lit 580542441525761)),
  ((nat_lit 1048576), (nat_lit 564049767109121)), ((nat_lit 1048576), (nat_lit 563018974962448)),
  ((nat_lit 1048576), (nat_lit 4521191814529041)), ((nat_lit 1048576), (nat_lit
  4538784286900241)), ((nat_lit 1048576), (nat_lit 4504699140112401)), ((nat_lit 1048576),
  (nat_lit 4522291612483601)), ((nat_lit 1048576), (nat_lit 4505798938066961)), ((nat_lit
  1048576), (nat_lit 4503668347965728)), ((nat_lit 1048576), (nat_lit 4521260820336928)),
  ((nat_lit 1048576), (nat_lit 4504768145920288)), ((nat_lit 1048576), (nat_lit
  4785074604085521)), ((nat_lit 1048576), (nat_lit 4802667076456721)), ((nat_lit 1048576),
  (nat_lit 4786174402040081)), ((nat_lit 1048576), (nat_lit 4785143609893408)), ((nat_lit
  1048576), (nat_lit 5066549866013201)), ((nat_lit 1048576), (nat_lit 9024791711387681)),
  ((nat_lit 1048576), (nat_lit 9008299036971041)), ((nat_lit 1048576), (nat_lit
  9007268244824368)), ((nat_lit 1048576), (nat_lit 9288674500944161)), ((nat_lit 2097152),
  (nat_lit 17592204001553)), ((nat_lit 2097152), (nat_lit 35184676372753)), ((nat_lit 2097152),
  (nat_lit 1099529584913)), ((nat_lit 2097152), (nat_lit 18692001956113)), ((nat_lit 2097152),
  (nat_lit 2199327539473)), ((nat_lit 2097152), (nat_lit 68737438240)), ((nat_lit 2097152),
  (nat_lit 17661209809440)), ((nat_lit 2097152), (nat_lit 1168535392800)), ((nat_lit 2097152),
  (nat_lit 281474993558033)), ((nat_lit 2097152), (nat_lit 299067465929233)), ((nat_lit 2097152),
  (nat_lit 282574791512593)), ((nat_lit 2097152), (nat_lit 281543999365920)), ((nat_lit 2097152),
  (nat_lit 562950255485713)), ((nat_lit 2097152), (nat_lit 4503599628488993)), ((nat_lit 2097152),
  (nat_lit 4521192100860193)), ((nat_lit 2097152), (nat_lit 4504699426443553)), ((nat_lit
  2097152), (nat_lit 4503668634296880)), ((nat_lit 2097152), (nat_lit 4785074890416673)),
  ((nat_lit 2097152), (nat_lit 9007199525347633)), ((nat_lit 3145728), (nat_lit 17961505)),
  ((nat_lit 3145728), (nat_lit 17592490332705)), ((nat_lit 3145728), (nat_lit 1099815916065)),
  ((nat_lit 3145728), (nat_lit 69023769392)), ((nat_lit 3145728), (nat_lit 281475279889185)),
  ((nat_lit 3145728), (nat_lit 4503599914820145)), ((nat_lit 4194304), (nat_lit 304292657))]
/-- The rows as pairs of natural numbers. -/
def V25 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0))]
/-- The columns of the rows. -/
def C25 : Cols := ⟨[(nat_lit 1298074213425962833187216344219648), (nat_lit
  1267649392484155456088965120000),
  (nat_lit 1236732295211434868235830271), (nat_lit 1329227995783708128828734654198579200),
  (nat_lit 1361129467683752646108271561716290028544), (nat_lit 4832159195500453777374209),
  (nat_lit 1181745669222511412224)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0)], [(nat_lit 17592472371200), (nat_lit 1099797954560), (nat_lit
  69005807887), (nat_lit 281475261927680), (nat_lit 4503599896858640), (nat_lit 0), (nat_lit
  286331152)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  841031951), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
