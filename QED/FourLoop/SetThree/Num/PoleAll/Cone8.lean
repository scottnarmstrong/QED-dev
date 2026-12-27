/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 26 to 28 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleAll

/-! ### The class 26: 5 lines -/

/-- The exponents of the class 26. -/
noncomputable def A26 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 4609),
  (nat_lit 4624), (nat_lit 8449), (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit
  65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633),
  (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69889), (nat_lit
  69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169),
  (nat_lit 135184)].map (digsK 5)
/-- The exponents of the class 26 with the total power of the variables off the face, packed. -/
def tE26 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 4609) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 4624) (nat_lit 0) .leaf) (nat_lit 8449) (nat_lit 0) .leaf) (nat_lit 8464)
  (nat_lit 0) (.node (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf) (nat_lit 65794) (nat_lit 0)
  .leaf))) (nat_lit 65808) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65809) (nat_lit
  0) .leaf) (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0) (.node (.node .leaf
  (nat_lit 66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) .leaf)) (nat_lit 69634) (nat_lit
  0) (.node (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0)
  .leaf) (nat_lit 69664) (nat_lit 0) (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf)
  (nat_lit 69904) (nat_lit 0) .leaf)))) (nat_lit 73729) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit
  131344) (nat_lit 0) (.node (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184)
  (nat_lit 0) .leaf)) (nat_lit 1048833) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1048834)
  (nat_lit 0) .leaf) (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048849) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) .leaf)))
  (nat_lit 1049104) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052673) (nat_lit 0)
  .leaf) (nat_lit 1052674) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1052689) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf)) (nat_lit 1052928)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944)
  (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) (.node .leaf (nat_lit 1056769) (nat_lit 0)
  .leaf))))) (nat_lit 1056784) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf) (nat_lit 1114129) (nat_lit
  0) .leaf)) (nat_lit 1114144) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114368) (nat_lit
  0) .leaf) (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1114624) (nat_lit 0) .leaf) (nat_lit 1118208) (nat_lit 0) .leaf))) (nat_lit 1118209)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit
  1118464) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) (.node (.node .leaf (nat_lit 1179649)
  (nat_lit 0) .leaf) (nat_lit 1179664) (nat_lit 0) .leaf)) (nat_lit 1179904) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2097153) (nat_lit 0) .leaf)
  (nat_lit 2097154) (nat_lit 0) (.node (.node .leaf (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit
  2097169) (nat_lit 0) .leaf)))) (nat_lit 2097184) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 2097408) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) .leaf) (nat_lit
  2097424) (nat_lit 0) (.node (.node .leaf (nat_lit 2097664) (nat_lit 0) .leaf) (nat_lit 2101248)
  (nat_lit 0) .leaf)) (nat_lit 2101249) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2101264)
  (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2105344) (nat_lit 0) (.node
  (.node .leaf (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit 0) .leaf)))
  (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2162944) (nat_lit 0)
  .leaf) (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 2228224) (nat_lit 0) (.node (.node .leaf
  (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit 3145729) (nat_lit 0) .leaf)) (nat_lit 3145744)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145984) (nat_lit 0) .leaf) (nat_lit 3149824)
  (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304) (nat_lit 0)
  .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E26 : List (List ℕ) := (keysK tE26).map (digsK 6)
/-- The rows of the class 26, with the losses. -/
def U26 : List (List ℤ) := [[0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1,
  1], [0, 0, 1, 1, 1, -2, 1],
  [1, 1, 0, 0, 0, -1, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0,
  1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 26. -/
def S26 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0,
  0, 1, 0, 1], [0, 0, 3, 0, 1, 1], [0, 0, 3,
  1, 0, 1], [0, 3, 0, 0, 1, 1], [0, 3, 0, 1, 0, 1], [3, 0, 0, 0, 1, 1], [3, 0, 0, 1, 0, 1]]), ([0,
  0, 1, 0, 1, -1, 1], [[0, 0, 0, 3, 1, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 3, 0, 1], [0, 2, 1, 1, 0,
  1], [2, 0, 1, 1, 0, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 0, 0, 0, 2, 1], [0, 0, 0, 1, 1, 1], [0,
  0, 1, 0, 1, 1], [0, 2, 0, 0, 2, 1], [0, 2, 0, 1, 1, 1], [0, 2, 1, 0, 1, 1], [2, 0, 0, 0, 2, 1],
  [2, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 3, 1], [0, 0,
  1, 0, 3, 1]]), ([1, 1, 0, 0, 0, -1, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [0, 1, 0, 2, 1,
  1], [0, 1, 1, 0, 1, 1], [0, 1, 1, 0, 2, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 2, 0, 1], [0, 1, 2, 0,
  1, 1], [0, 1, 2, 1, 0, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 0, 0, 2, 1, 1], [1, 0, 1,
  0, 1, 1], [1, 0, 1, 0, 2, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 2, 0, 1], [1, 0, 2, 0, 1, 1], [1, 0,
  2, 1, 0, 1]])]
theorem ok26 : FacetFamily.Ok 5 (A26.map fun a => (a, 1)) U26 ![19, 19, 24, 24, 24] 29 4 S26 :=
  by decide +kernel
/-- The facet family of the class 26. -/
noncomputable def F26 : FacetFamily 5 := FacetFamily.ofCheck (A26.map fun a => (a, 1)) U26 _ _ 4
  S26 ok26
/-- The packed raises of the exponents. -/
def As26 : List ℕ := [(nat_lit 1104075030784), (nat_lit 2203586724096), (nat_lit 73282879744),
  (nat_lit
  1172794573056), (nat_lit 142002422016), (nat_lit 1108370002448), (nat_lit 77577851408), (nat_lit
  1104343470593), (nat_lit 73551319553), (nat_lit 1103823372304), (nat_lit 2203335065616),
  (nat_lit 73031221264), (nat_lit 1172542914576), (nat_lit 141750763536), (nat_lit 1108118343968),
  (nat_lit 77326192928), (nat_lit 1099796840449), (nat_lit 2199308533761), (nat_lit 69004689409),
  (nat_lit 1168516382721), (nat_lit 137724231681), (nat_lit 1104091812113), (nat_lit 73299661073),
  (nat_lit 1100065280258), (nat_lit 69273129218), (nat_lit 1103840153633), (nat_lit 73048002593),
  (nat_lit 1099813621778), (nat_lit 69021470738)]
/-- The packed raises of all exponents. -/
def Es26 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1104075030784)), ((nat_lit 0), (nat_lit
  2203586724096)), ((nat_lit 0),
  (nat_lit 73282879744)), ((nat_lit 0), (nat_lit 1172794573056)), ((nat_lit 0), (nat_lit
  142002422016)), ((nat_lit 0), (nat_lit 1108370002448)), ((nat_lit 0), (nat_lit 77577851408)),
  ((nat_lit 0), (nat_lit 1104343470593)), ((nat_lit 0), (nat_lit 73551319553)), ((nat_lit 0),
  (nat_lit 1103823372304)), ((nat_lit 0), (nat_lit 2203335065616)), ((nat_lit 0), (nat_lit
  73031221264)), ((nat_lit 0), (nat_lit 1172542914576)), ((nat_lit 0), (nat_lit 141750763536)),
  ((nat_lit 0), (nat_lit 1108118343968)), ((nat_lit 0), (nat_lit 77326192928)), ((nat_lit 0),
  (nat_lit 1099796840449)), ((nat_lit 0), (nat_lit 2199308533761)), ((nat_lit 0), (nat_lit
  69004689409)), ((nat_lit 0), (nat_lit 1168516382721)), ((nat_lit 0), (nat_lit 137724231681)),
  ((nat_lit 0), (nat_lit 1104091812113)), ((nat_lit 0), (nat_lit 73299661073)), ((nat_lit 0),
  (nat_lit 1100065280258)), ((nat_lit 0), (nat_lit 69273129218)), ((nat_lit 0), (nat_lit
  1103840153633)), ((nat_lit 0), (nat_lit 73048002593)), ((nat_lit 0), (nat_lit 1099813621778)),
  ((nat_lit 0), (nat_lit 69021470738)), ((nat_lit 1048576), (nat_lit 1103806660880)), ((nat_lit
  1048576), (nat_lit 2203318354192)), ((nat_lit 1048576), (nat_lit 73014509840)), ((nat_lit
  1048576), (nat_lit 1172526203152)), ((nat_lit 1048576), (nat_lit 141734052112)), ((nat_lit
  1048576), (nat_lit 1108101632544)), ((nat_lit 1048576), (nat_lit 77309481504)), ((nat_lit
  1048576), (nat_lit 1099780129025)), ((nat_lit 1048576), (nat_lit 2199291822337)), ((nat_lit
  1048576), (nat_lit 68987977985)), ((nat_lit 1048576), (nat_lit 1168499671297)), ((nat_lit
  1048576), (nat_lit 137707520257)), ((nat_lit 1048576), (nat_lit 4563407377)), ((nat_lit
  1048576), (nat_lit 1104075100689)), ((nat_lit 1048576), (nat_lit 73282949649)), ((nat_lit
  1048576), (nat_lit 8858379041)), ((nat_lit 1048576), (nat_lit 1100048568834)), ((nat_lit
  1048576), (nat_lit 69256417794)), ((nat_lit 1048576), (nat_lit 4831847186)), ((nat_lit 1048576),
  (nat_lit 1099528470545)), ((nat_lit 1048576), (nat_lit 2199040163857)), ((nat_lit 1048576),
  (nat_lit 68736319505)), ((nat_lit 1048576), (nat_lit 1168248012817)), ((nat_lit 1048576),
  (nat_lit 137455861777)), ((nat_lit 1048576), (nat_lit 4311748897)), ((nat_lit 1048576), (nat_lit
  1103823442209)), ((nat_lit 1048576), (nat_lit 73031291169)), ((nat_lit 1048576), (nat_lit
  8606720561)), ((nat_lit 1048576), (nat_lit 285217042)), ((nat_lit 1048576), (nat_lit
  1099796910354)), ((nat_lit 1048576), (nat_lit 69004759314)), ((nat_lit 1048576), (nat_lit
  4580188706)), ((nat_lit 1048576), (nat_lit 553656851)), ((nat_lit 1048576), (nat_lit
  1099545251874)), ((nat_lit 1048576), (nat_lit 68753100834)), ((nat_lit 1048576), (nat_lit
  4328530226)), ((nat_lit 1048576), (nat_lit 301998371)), ((nat_lit 2097152), (nat_lit
  1099511759121)), ((nat_lit 2097152), (nat_lit 2199023452433)), ((nat_lit 2097152), (nat_lit
  68719608081)), ((nat_lit 2097152), (nat_lit 1168231301393)), ((nat_lit 2097152), (nat_lit
  137439150353)), ((nat_lit 2097152), (nat_lit 4295037473)), ((nat_lit 2097152), (nat_lit
  1103806730785)), ((nat_lit 2097152), (nat_lit 73014579745)), ((nat_lit 2097152), (nat_lit
  8590009137)), ((nat_lit 2097152), (nat_lit 268505618)), ((nat_lit 2097152), (nat_lit
  1099780198930)), ((nat_lit 2097152), (nat_lit 68988047890)), ((nat_lit 2097152), (nat_lit
  4563477282)), ((nat_lit 2097152), (nat_lit 536945427)), ((nat_lit 2097152), (nat_lit 16847138)),
  ((nat_lit 2097152), (nat_lit 1099528540450)), ((nat_lit 2097152), (nat_lit 68736389410)),
  ((nat_lit 2097152), (nat_lit 4311818802)), ((nat_lit 2097152), (nat_lit 285286947)), ((nat_lit
  2097152), (nat_lit 33628467)), ((nat_lit 3145728), (nat_lit 135714)), ((nat_lit 3145728),
  (nat_lit 1099511829026)), ((nat_lit 3145728), (nat_lit 68719677986)), ((nat_lit 3145728),
  (nat_lit 4295107378)), ((nat_lit 3145728), (nat_lit 268575523)), ((nat_lit 3145728), (nat_lit
  16917043)), ((nat_lit 4194304), (nat_lit 205619))]
/-- The packed raises of the exponents of numerators. -/
def Et26 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 1103806660880)), ((nat_lit 1048576),
  (nat_lit 2203318354192)),
  ((nat_lit 1048576), (nat_lit 73014509840)), ((nat_lit 1048576), (nat_lit 1172526203152)),
  ((nat_lit 1048576), (nat_lit 141734052112)), ((nat_lit 1048576), (nat_lit 1108101632544)),
  ((nat_lit 1048576), (nat_lit 77309481504)), ((nat_lit 1048576), (nat_lit 1099780129025)),
  ((nat_lit 1048576), (nat_lit 2199291822337)), ((nat_lit 1048576), (nat_lit 68987977985)),
  ((nat_lit 1048576), (nat_lit 1168499671297)), ((nat_lit 1048576), (nat_lit 137707520257)),
  ((nat_lit 1048576), (nat_lit 4563407377)), ((nat_lit 1048576), (nat_lit 1104075100689)),
  ((nat_lit 1048576), (nat_lit 73282949649)), ((nat_lit 1048576), (nat_lit 8858379041)), ((nat_lit
  1048576), (nat_lit 1100048568834)), ((nat_lit 1048576), (nat_lit 69256417794)), ((nat_lit
  1048576), (nat_lit 4831847186)), ((nat_lit 1048576), (nat_lit 1099528470545)), ((nat_lit
  1048576), (nat_lit 2199040163857)), ((nat_lit 1048576), (nat_lit 68736319505)), ((nat_lit
  1048576), (nat_lit 1168248012817)), ((nat_lit 1048576), (nat_lit 137455861777)), ((nat_lit
  1048576), (nat_lit 4311748897)), ((nat_lit 1048576), (nat_lit 1103823442209)), ((nat_lit
  1048576), (nat_lit 73031291169)), ((nat_lit 1048576), (nat_lit 8606720561)), ((nat_lit 1048576),
  (nat_lit 285217042)), ((nat_lit 1048576), (nat_lit 1099796910354)), ((nat_lit 1048576), (nat_lit
  69004759314)), ((nat_lit 1048576), (nat_lit 4580188706)), ((nat_lit 1048576), (nat_lit
  553656851)), ((nat_lit 1048576), (nat_lit 1099545251874)), ((nat_lit 1048576), (nat_lit
  68753100834)), ((nat_lit 1048576), (nat_lit 4328530226)), ((nat_lit 1048576), (nat_lit
  301998371)), ((nat_lit 2097152), (nat_lit 1099511759121)), ((nat_lit 2097152), (nat_lit
  2199023452433)), ((nat_lit 2097152), (nat_lit 68719608081)), ((nat_lit 2097152), (nat_lit
  1168231301393)), ((nat_lit 2097152), (nat_lit 137439150353)), ((nat_lit 2097152), (nat_lit
  4295037473)), ((nat_lit 2097152), (nat_lit 1103806730785)), ((nat_lit 2097152), (nat_lit
  73014579745)), ((nat_lit 2097152), (nat_lit 8590009137)), ((nat_lit 2097152), (nat_lit
  268505618)), ((nat_lit 2097152), (nat_lit 1099780198930)), ((nat_lit 2097152), (nat_lit
  68988047890)), ((nat_lit 2097152), (nat_lit 4563477282)), ((nat_lit 2097152), (nat_lit
  536945427)), ((nat_lit 2097152), (nat_lit 16847138)), ((nat_lit 2097152), (nat_lit
  1099528540450)), ((nat_lit 2097152), (nat_lit 68736389410)), ((nat_lit 2097152), (nat_lit
  4311818802)), ((nat_lit 2097152), (nat_lit 285286947)), ((nat_lit 2097152), (nat_lit 33628467)),
  ((nat_lit 3145728), (nat_lit 135714)), ((nat_lit 3145728), (nat_lit 1099511829026)), ((nat_lit
  3145728), (nat_lit 68719677986)), ((nat_lit 3145728), (nat_lit 4295107378)), ((nat_lit 3145728),
  (nat_lit 268575523)), ((nat_lit 3145728), (nat_lit 16917043)), ((nat_lit 4194304), (nat_lit
  205619))]
/-- The rows as pairs of natural numbers. -/
def V26 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C26 : Cols := ⟨[(nat_lit 1267650600228228276696307990528), (nat_lit
  1237940039284255474503909376), (nat_lit
  1208925818488730342654976), (nat_lit 1180590494818579251201), (nat_lit 1151795605773747201),
  (nat_lit 4502497967209471), (nat_lit 1100586419201)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1099511693312), (nat_lit
  68719542272), (nat_lit 4294971664), (nat_lit 268439809), (nat_lit 16781329), (nat_lit 0),
  (nat_lit 69905)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  74001), (nat_lit 0)]⟩
/-! ### The class 27: 5 lines -/

/-- The exponents of the class 27. -/
noncomputable def A27 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 529), (nat_lit
  4113), (nat_lit 4114), (nat_lit 4368),
  (nat_lit 4369), (nat_lit 4624), (nat_lit 8209), (nat_lit 8464), (nat_lit 65793), (nat_lit
  65794), (nat_lit 65808), (nat_lit 65809), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633),
  (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69888), (nat_lit 69889), (nat_lit
  69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329),
  (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 27 with the total power of the variables off the face, packed. -/
def tE27 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  273) (nat_lit 0) .leaf) (nat_lit
  274) (nat_lit 0) .leaf) (nat_lit 529) (nat_lit 0) (.node (.node .leaf (nat_lit 4113) (nat_lit 0)
  .leaf) (nat_lit 4114) (nat_lit 0) .leaf)) (nat_lit 4368) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 4369) (nat_lit 0) .leaf) (nat_lit 4624) (nat_lit 0) .leaf) (nat_lit 8209) (nat_lit 0)
  (.node (.node .leaf (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) .leaf)))
  (nat_lit 65794) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf)
  (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0) (.node (.node .leaf (nat_lit
  66064) (nat_lit 0) .leaf) (nat_lit 69633) (nat_lit 0) .leaf)) (nat_lit 69634) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) .leaf)
  (nat_lit 69888) (nat_lit 0) (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit
  69904) (nat_lit 0) .leaf)))) (nat_lit 70144) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 73729) (nat_lit 0) .leaf) (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984)
  (nat_lit 0) (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0)
  .leaf)) (nat_lit 135169) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 0)
  .leaf) (nat_lit 135424) (nat_lit 0) .leaf) (nat_lit 1048593) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1048594) (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) .leaf))) (nat_lit 1048834)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit
  1048849) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node (.node .leaf (nat_lit 1049104)
  (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit 0) .leaf)) (nat_lit 1052674) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) .leaf)
  (nat_lit 1052928) (nat_lit 0) (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit
  1052944) (nat_lit 0) .leaf))))) (nat_lit 1053184) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) .leaf) (nat_lit
  1057024) (nat_lit 0) (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114)
  (nat_lit 0) .leaf)) (nat_lit 1114128) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114129)
  (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit 1114624) (nat_lit 0) .leaf)))
  (nat_lit 1118208) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118209) (nat_lit 0)
  .leaf) (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit 0) .leaf)) (nat_lit 1179664)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744)
  (nat_lit 0) .leaf) (nat_lit 2097153) (nat_lit 0) (.node (.node .leaf (nat_lit 2097154) (nat_lit
  0) .leaf) (nat_lit 2097168) (nat_lit 0) .leaf)))) (nat_lit 2097169) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2097408) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0)
  .leaf) (nat_lit 2097424) (nat_lit 0) (.node (.node .leaf (nat_lit 2097664) (nat_lit 0) .leaf)
  (nat_lit 2101248) (nat_lit 0) .leaf)) (nat_lit 2101249) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) .leaf) (nat_lit 2105344)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit 2162689) (nat_lit
  0) .leaf))) (nat_lit 2162704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2162944)
  (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit 2228224) (nat_lit 0) (.node
  (.node .leaf (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit 3145729) (nat_lit 0) .leaf)) (nat_lit
  3145744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145984) (nat_lit 0) .leaf) (nat_lit
  3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304)
  (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E27 : List (List ℕ) := (keysK tE27).map (digsK 6)
/-- The rows of the class 27, with the losses. -/
def U27 : List (List ℤ) := [[0, -1, 0, 0, 0, 1], [0, 0, 1, 1, 0, -1, 1], [0, 1, 0, 0, 1, -1, 1],
  [1, 1, 0, 1, 0, -1, 1],
  [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1],
  [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1,
  0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 27. -/
def S27 : List (List ℤ × List (List ℤ)) := [([0, -1, 0, 0, 0, 1], [[0, 1, 0, 0, 0, 1], [0, 1, 0,
  0, 3, 1], [0, 1, 0, 3, 0, 1], [0, 1, 3, 0,
  0, 1], [3, 1, 0, 0, 0, 1]]), ([0, 1, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 1, 1],
  [0, 0, 3, 0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0,
  0, 1, 3, 1], [0, 0, 2, 1, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 3, 1], [1, 0, 2, 0, 1, 1]]),
  ([1, 1, 0, 1, 1, -2, 1], [[0, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1], [0, 1, 2, 0, 1, 1], [0, 1, 2,
  1, 0, 1], [1, 1, 0, 0, 0, 1], [1, 1, 2, 0, 0, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 1, 1,
  1], [0, 0, 1, 1, 2, 1], [0, 0, 1, 2, 1, 1], [1, 0, 0, 2, 1, 1]]), ([1, 1, 1, 0, 1, -2, 1], [[0,
  1, 0, 2, 1, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 2, 0, 1], [1, 1, 0, 2, 0, 1]]), ([1, 1, 1, 1, 1,
  -3, 1], [[0, 1, 0, 0, 2, 1], [0, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1], [1, 0, 0, 0, 2, 1], [1, 0,
  0, 1, 1, 1], [1, 0, 1, 0, 1, 1], [1, 1, 0, 1, 0, 1], [1, 1, 1, 0, 0, 1], [2, 0, 0, 0, 1, 1], [2,
  1, 0, 0, 0, 1]]), ([1, 1, 1, 1, 0, -2, 1], [[0, 1, 0, 1, 2, 1], [0, 1, 1, 0, 2, 1], [1, 0, 0, 1,
  2, 1], [1, 0, 1, 0, 2, 1], [1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 2, 1], [2, 0, 0, 0, 2, 1]]), ([0, 0,
  1, 1, 0, -1, 1], [[2, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 1], [2, 1, 0, 1, 0, 1], [2, 1, 1, 0, 0,
  1]])]
theorem ok27 : FacetFamily.Ok 5 (A27.map fun a => (a, 1)) U27 ![22, 19, 26, 26, 27] 32 4 S27 :=
  by decide +kernel
/-- The facet family of the class 27. -/
noncomputable def F27 : FacetFamily 5 := FacetFamily.ofCheck (A27.map fun a => (a, 1)) U27 _ _ 4
  S27 ok27
/-- The packed raises of the exponents. -/
def As27 : List ℕ := [(nat_lit 4802667077439488), (nat_lit 9306271286108160), (nat_lit
  4820263844712464), (nat_lit
  4786174385266688), (nat_lit 9289778593935360), (nat_lit 300166943870992), (nat_lit
  4803771152539664), (nat_lit 317763711143968), (nat_lit 4787278460366864), (nat_lit
  301271018971168), (nat_lit 76578785869168641), (nat_lit 81082390077837313), (nat_lit
  72356661218509056), (nat_lit 76860265427177728), (nat_lit 76596382636441617), (nat_lit
  72374257985782032), (nat_lit 76562293176995841), (nat_lit 81065897385664513), (nat_lit
  72340168526336256), (nat_lit 76843772735004928), (nat_lit 72076285735600145), (nat_lit
  76579889944268817), (nat_lit 72357765293609232), (nat_lit 72093882502873121), (nat_lit
  76563397252096017), (nat_lit 72341272601436432), (nat_lit 72077389810700321), (nat_lit
  148636384218906881), (nat_lit 144414259568247296), (nat_lit 148619891526734081), (nat_lit
  144397766876074496), (nat_lit 144133884085338385)]
/-- The packed raises of all exponents. -/
def Es27 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4802667077439488)), ((nat_lit 0), (nat_lit
  9306271286108160)), ((nat_lit
  0), (nat_lit 4820263844712464)), ((nat_lit 0), (nat_lit 4786174385266688)), ((nat_lit 0),
  (nat_lit 9289778593935360)), ((nat_lit 0), (nat_lit 300166943870992)), ((nat_lit 0), (nat_lit
  4803771152539664)), ((nat_lit 0), (nat_lit 317763711143968)), ((nat_lit 0), (nat_lit
  4787278460366864)), ((nat_lit 0), (nat_lit 301271018971168)), ((nat_lit 0), (nat_lit
  76578785869168641)), ((nat_lit 0), (nat_lit 81082390077837313)), ((nat_lit 0), (nat_lit
  72356661218509056)), ((nat_lit 0), (nat_lit 76860265427177728)), ((nat_lit 0), (nat_lit
  76596382636441617)), ((nat_lit 0), (nat_lit 72374257985782032)), ((nat_lit 0), (nat_lit
  76562293176995841)), ((nat_lit 0), (nat_lit 81065897385664513)), ((nat_lit 0), (nat_lit
  72340168526336256)), ((nat_lit 0), (nat_lit 76843772735004928)), ((nat_lit 0), (nat_lit
  72076285735600145)), ((nat_lit 0), (nat_lit 76579889944268817)), ((nat_lit 0), (nat_lit
  72357765293609232)), ((nat_lit 0), (nat_lit 72093882502873121)), ((nat_lit 0), (nat_lit
  76563397252096017)), ((nat_lit 0), (nat_lit 72341272601436432)), ((nat_lit 0), (nat_lit
  72077389810700321)), ((nat_lit 0), (nat_lit 148636384218906881)), ((nat_lit 0), (nat_lit
  144414259568247296)), ((nat_lit 0), (nat_lit 148619891526734081)), ((nat_lit 0), (nat_lit
  144397766876074496)), ((nat_lit 0), (nat_lit 144133884085338385)), ((nat_lit 1048576), (nat_lit
  4785074891464960)), ((nat_lit 1048576), (nat_lit 9288679100133632)), ((nat_lit 1048576),
  (nat_lit 4521192100728849)), ((nat_lit 1048576), (nat_lit 9024796309397521)), ((nat_lit
  1048576), (nat_lit 299067450069264)), ((nat_lit 1048576), (nat_lit 4802671658737936)), ((nat_lit
  1048576), (nat_lit 4538788868001825)), ((nat_lit 1048576), (nat_lit 316664217342240)), ((nat_lit
  1048576), (nat_lit 4504699408556049)), ((nat_lit 1048576), (nat_lit 9008303617224721)),
  ((nat_lit 1048576), (nat_lit 282574757896464)), ((nat_lit 1048576), (nat_lit 4786178966565136)),
  ((nat_lit 1048576), (nat_lit 18691967160353)), ((nat_lit 1048576), (nat_lit 4522296175829025)),
  ((nat_lit 1048576), (nat_lit 300171525169440)), ((nat_lit 1048576), (nat_lit 36288734433329)),
  ((nat_lit 1048576), (nat_lit 4505803483656225)), ((nat_lit 1048576), (nat_lit 283678832996640)),
  ((nat_lit 1048576), (nat_lit 19796042260529)), ((nat_lit 1048576), (nat_lit 76561193683194113)),
  ((nat_lit 1048576), (nat_lit 81064797891862785)), ((nat_lit 1048576), (nat_lit
  72339069032534528)), ((nat_lit 1048576), (nat_lit 76842673241203200)), ((nat_lit 1048576),
  (nat_lit 72075186241798417)), ((nat_lit 1048576), (nat_lit 76578790450467089)), ((nat_lit
  1048576), (nat_lit 72356665799807504)), ((nat_lit 1048576), (nat_lit 72092783009071393)),
  ((nat_lit 1048576), (nat_lit 72058693549625617)), ((nat_lit 1048576), (nat_lit
  76562297758294289)), ((nat_lit 1048576), (nat_lit 72340173107634704)), ((nat_lit 1048576),
  (nat_lit 72076290316898593)), ((nat_lit 1048576), (nat_lit 72059797624725793)), ((nat_lit
  1048576), (nat_lit 148618792032932353)), ((nat_lit 1048576), (nat_lit 144396667382272768)),
  ((nat_lit 1048576), (nat_lit 144132784591536657)), ((nat_lit 1048576), (nat_lit
  144116291899363857)), ((nat_lit 2097152), (nat_lit 4503599914754321)), ((nat_lit 2097152),
  (nat_lit 9007204123422993)), ((nat_lit 2097152), (nat_lit 281475264094736)), ((nat_lit 2097152),
  (nat_lit 4785079472763408)), ((nat_lit 2097152), (nat_lit 17592473358625)), ((nat_lit 2097152),
  (nat_lit 4521196682027297)), ((nat_lit 2097152), (nat_lit 299072031367712)), ((nat_lit 2097152),
  (nat_lit 35189240631601)), ((nat_lit 2097152), (nat_lit 1099781185825)), ((nat_lit 2097152),
  (nat_lit 4504703989854497)), ((nat_lit 2097152), (nat_lit 282579339194912)), ((nat_lit 2097152),
  (nat_lit 18696548458801)), ((nat_lit 2097152), (nat_lit 2203856286001)), ((nat_lit 2097152),
  (nat_lit 72057594055823889)), ((nat_lit 2097152), (nat_lit 76561198264492561)), ((nat_lit
  2097152), (nat_lit 72339073613832976)), ((nat_lit 2097152), (nat_lit 72075190823096865)),
  ((nat_lit 2097152), (nat_lit 72058698130924065)), ((nat_lit 2097152), (nat_lit
  144115192405562129)), ((nat_lit 3145728), (nat_lit 287384097)), ((nat_lit 3145728), (nat_lit
  4503604496052769)), ((nat_lit 3145728), (nat_lit 281479845393184)), ((nat_lit 3145728), (nat_lit
  17597054657073)), ((nat_lit 3145728), (nat_lit 1104362484273)), ((nat_lit 3145728), (nat_lit
  72057598637122337)), ((nat_lit 4194304), (nat_lit 4868682545))]
/-- The packed raises of the exponents of numerators. -/
def Et27 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 4785074891464960)), ((nat_lit 1048576),
  (nat_lit
  9288679100133632)), ((nat_lit 1048576), (nat_lit 4521192100728849)), ((nat_lit 1048576),
  (nat_lit 9024796309397521)), ((nat_lit 1048576), (nat_lit 299067450069264)), ((nat_lit 1048576),
  (nat_lit 4802671658737936)), ((nat_lit 1048576), (nat_lit 4538788868001825)), ((nat_lit
  1048576), (nat_lit 316664217342240)), ((nat_lit 1048576), (nat_lit 4504699408556049)), ((nat_lit
  1048576), (nat_lit 9008303617224721)), ((nat_lit 1048576), (nat_lit 282574757896464)), ((nat_lit
  1048576), (nat_lit 4786178966565136)), ((nat_lit 1048576), (nat_lit 18691967160353)), ((nat_lit
  1048576), (nat_lit 4522296175829025)), ((nat_lit 1048576), (nat_lit 300171525169440)), ((nat_lit
  1048576), (nat_lit 36288734433329)), ((nat_lit 1048576), (nat_lit 4505803483656225)), ((nat_lit
  1048576), (nat_lit 283678832996640)), ((nat_lit 1048576), (nat_lit 19796042260529)), ((nat_lit
  1048576), (nat_lit 76561193683194113)), ((nat_lit 1048576), (nat_lit 81064797891862785)),
  ((nat_lit 1048576), (nat_lit 72339069032534528)), ((nat_lit 1048576), (nat_lit
  76842673241203200)), ((nat_lit 1048576), (nat_lit 72075186241798417)), ((nat_lit 1048576),
  (nat_lit 76578790450467089)), ((nat_lit 1048576), (nat_lit 72356665799807504)), ((nat_lit
  1048576), (nat_lit 72092783009071393)), ((nat_lit 1048576), (nat_lit 72058693549625617)),
  ((nat_lit 1048576), (nat_lit 76562297758294289)), ((nat_lit 1048576), (nat_lit
  72340173107634704)), ((nat_lit 1048576), (nat_lit 72076290316898593)), ((nat_lit 1048576),
  (nat_lit 72059797624725793)), ((nat_lit 1048576), (nat_lit 148618792032932353)), ((nat_lit
  1048576), (nat_lit 144396667382272768)), ((nat_lit 1048576), (nat_lit 144132784591536657)),
  ((nat_lit 1048576), (nat_lit 144116291899363857)), ((nat_lit 2097152), (nat_lit
  4503599914754321)), ((nat_lit 2097152), (nat_lit 9007204123422993)), ((nat_lit 2097152),
  (nat_lit 281475264094736)), ((nat_lit 2097152), (nat_lit 4785079472763408)), ((nat_lit 2097152),
  (nat_lit 17592473358625)), ((nat_lit 2097152), (nat_lit 4521196682027297)), ((nat_lit 2097152),
  (nat_lit 299072031367712)), ((nat_lit 2097152), (nat_lit 35189240631601)), ((nat_lit 2097152),
  (nat_lit 1099781185825)), ((nat_lit 2097152), (nat_lit 4504703989854497)), ((nat_lit 2097152),
  (nat_lit 282579339194912)), ((nat_lit 2097152), (nat_lit 18696548458801)), ((nat_lit 2097152),
  (nat_lit 2203856286001)), ((nat_lit 2097152), (nat_lit 72057594055823889)), ((nat_lit 2097152),
  (nat_lit 76561198264492561)), ((nat_lit 2097152), (nat_lit 72339073613832976)), ((nat_lit
  2097152), (nat_lit 72075190823096865)), ((nat_lit 2097152), (nat_lit 72058698130924065)),
  ((nat_lit 2097152), (nat_lit 144115192405562129)), ((nat_lit 3145728), (nat_lit 287384097)),
  ((nat_lit 3145728), (nat_lit 4503604496052769)), ((nat_lit 3145728), (nat_lit 281479845393184)),
  ((nat_lit 3145728), (nat_lit 17597054657073)), ((nat_lit 3145728), (nat_lit 1104362484273)),
  ((nat_lit 3145728), (nat_lit 72057598637122337)), ((nat_lit 4194304), (nat_lit 4868682545))]
/-- The rows as pairs of natural numbers. -/
def V27 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C27 : Cols := ⟨[(nat_lit 1361129467682517123921778333303858790400), (nat_lit
  1329227994548185941183710637067337727), (nat_lit 1298072977903775187035100282881024), (nat_lit
  1266413870295355257668975461376), (nat_lit 1393796574908162709614870079197480989229056),
  (nat_lit 4948131016192464668031187969), (nat_lit 1210107565283851686118400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  4503604208668672), (nat_lit 281479558009087), (nat_lit 17596767272976), (nat_lit 1104075100176),
  (nat_lit 72057598349738240), (nat_lit 0), (nat_lit 4581298448)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 13456511247), (nat_lit 0)]⟩
/-! ### The class 28: 5 lines -/

/-- The exponents of the class 28. -/
noncomputable def A28 : List (List ℕ) := [(nat_lit 273), (nat_lit 289), (nat_lit 529), (nat_lit
  4113), (nat_lit 4129), (nat_lit 4368),
  (nat_lit 4369), (nat_lit 4384), (nat_lit 4624), (nat_lit 8209), (nat_lit 8464), (nat_lit 65793),
  (nat_lit 65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889),
  (nat_lit 69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 28 with the total power of the variables off the face, packed. -/
def tE28 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  273) (nat_lit 0) .leaf) (nat_lit
  289) (nat_lit 0) .leaf) (nat_lit 529) (nat_lit 0) (.node (.node .leaf (nat_lit 4113) (nat_lit 0)
  .leaf) (nat_lit 4129) (nat_lit 0) .leaf)) (nat_lit 4368) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 4369) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 4624) (nat_lit 0)
  (.node (.node .leaf (nat_lit 8209) (nat_lit 0) .leaf) (nat_lit 8464) (nat_lit 0) .leaf)))
  (nat_lit 65793) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf)
  (nat_lit 65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node (.node .leaf (nat_lit
  66049) (nat_lit 0) .leaf) (nat_lit 66064) (nat_lit 0) .leaf)) (nat_lit 69633) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69649) (nat_lit 0) .leaf)
  (nat_lit 69664) (nat_lit 0) (.node (.node .leaf (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit
  69889) (nat_lit 0) .leaf)))) (nat_lit 69904) (nat_lit 0) (.node (.node (.node (.node (.node
  .leaf (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) .leaf) (nat_lit 73744)
  (nat_lit 0) (.node (.node .leaf (nat_lit 73984) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0)
  .leaf)) (nat_lit 131344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 135169) (nat_lit 0)
  .leaf) (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1048593) (nat_lit 0) .leaf) (nat_lit 1048609) (nat_lit 0) .leaf))) (nat_lit 1048833)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit
  1048849) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node (.node .leaf (nat_lit 1049089)
  (nat_lit 0) .leaf) (nat_lit 1049104) (nat_lit 0) .leaf)) (nat_lit 1052673) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052689) (nat_lit 0) .leaf)
  (nat_lit 1052704) (nat_lit 0) (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit
  1052929) (nat_lit 0) .leaf))))) (nat_lit 1052944) (nat_lit 0) (.node (.node (.node (.node (.node
  (.node .leaf (nat_lit 1053184) (nat_lit 0) .leaf) (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit
  1056784) (nat_lit 0) (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113)
  (nat_lit 0) .leaf)) (nat_lit 1114128) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1114129)
  (nat_lit 0) .leaf) (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) (.node
  (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) .leaf)))
  (nat_lit 1114624) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1118208) (nat_lit 0)
  .leaf) (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) (.node (.node .leaf
  (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) .leaf)) (nat_lit 1179649)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904)
  (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0) (.node (.node .leaf (nat_lit 2097153) (nat_lit
  0) .leaf) (nat_lit 2097168) (nat_lit 0) .leaf)))) (nat_lit 2097169) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 2097184) (nat_lit 0) .leaf) (nat_lit 2097408) (nat_lit 0)
  .leaf) (nat_lit 2097409) (nat_lit 0) (.node (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf)
  (nat_lit 2097664) (nat_lit 0) .leaf)) (nat_lit 2101248) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) .leaf) (nat_lit 2101504)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2105344) (nat_lit 0) .leaf) (nat_lit 2162688) (nat_lit
  0) .leaf))) (nat_lit 2162689) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2162704)
  (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit 2166784) (nat_lit 0) (.node
  (.node .leaf (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) .leaf)) (nat_lit
  3145729) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145744) (nat_lit 0) .leaf) (nat_lit
  3145984) (nat_lit 0) .leaf) (nat_lit 3149824) (nat_lit 0) (.node (.node .leaf (nat_lit 3211264)
  (nat_lit 0) .leaf) (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E28 : List (List ℕ) := (keysK tE28).map (digsK 6)
/-- The rows of the class 28, with the losses. -/
def U28 : List (List ℤ) := [[-1, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, -1, 1], [0, 1, 0, 0, 1, -1, 1],
  [1, 0, 0, 1, 1, -1, 1],
  [1, 0, 1, 0, 1, -1, 1], [1, 0, 1, 1, 1, -2, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1],
  [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1],
  [-1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0,
  0, 0, 0], [1, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 28. -/
def S28 : List (List ℤ × List (List ℤ)) := [([-1, 0, 0, 0, 0, 1], [[1, 0, 0, 0, 0, 1], [1, 0, 0,
  0, 3, 1], [1, 0, 0, 3, 0, 1], [1, 0, 3, 0,
  0, 1], [1, 3, 0, 0, 0, 1]]), ([1, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0, 0, 1, 0, 1],
  [0, 0, 3, 0, 1, 1], [0, 0, 3, 1, 0, 1], [0, 3, 0, 0, 1, 1], [0, 3, 0, 1, 0, 1]]), ([1, 0, 1, 0,
  1, -1, 1], [[0, 0, 0, 3, 1, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 3, 0, 1], [0, 2, 1, 1, 0, 1]]),
  ([1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 3, 1], [0, 1, 0, 0, 1, 1], [0, 1, 0,
  0, 3, 1], [0, 1, 2, 0, 1, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 0, 1, 1, 2, 1], [0, 1, 0, 2, 1,
  1]]), ([1, 0, 1, 1, 1, -2, 1], [[0, 1, 0, 0, 2, 1], [0, 1, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1], [0,
  2, 0, 0, 2, 1], [0, 2, 0, 1, 1, 1], [0, 2, 1, 0, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 1, 0, 1],
  [1, 0, 1, 0, 0, 1], [1, 2, 0, 0, 1, 1], [1, 2, 0, 1, 0, 1], [1, 2, 1, 0, 0, 1]]), ([1, 1, 1, 1,
  0, -2, 1], [[0, 1, 0, 1, 2, 1], [0, 1, 1, 0, 2, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 0, 2, 1], [1,
  1, 0, 0, 1, 1], [1, 1, 0, 0, 2, 1]]), ([0, 0, 1, 1, 0, -1, 1], []), ([1, 1, 1, 1, 1, -3, 1],
  [[0, 0, 1, 1, 1, 1], [0, 0, 1, 2, 0, 1], [0, 0, 2, 1, 0, 1], [0, 1, 1, 1, 0, 1], [1, 0, 0, 1, 1,
  1], [1, 0, 0, 2, 0, 1], [1, 0, 1, 0, 1, 1], [1, 0, 2, 0, 0, 1], [1, 1, 0, 1, 0, 1], [1, 1, 1, 0,
  0, 1]]), ([1, 1, 0, 1, 1, -2, 1], [[0, 0, 2, 1, 1, 1], [0, 0, 2, 2, 0, 1], [0, 1, 2, 1, 0, 1],
  [1, 0, 1, 1, 0, 1], [1, 0, 2, 0, 1, 1], [1, 0, 2, 1, 0, 1], [1, 1, 2, 0, 0, 1]]), ([1, 1, 1, 0,
  1, -2, 1], [[0, 0, 1, 2, 1, 1], [0, 1, 1, 2, 0, 1], [1, 0, 0, 2, 1, 1], [1, 0, 1, 2, 0, 1], [1,
  1, 0, 2, 0, 1]]), ([0, 1, 0, 0, 1, -1, 1], [])]
theorem ok28 : FacetFamily.Ok 5 (A28.map fun a => (a, 1)) U28 ![16, 27, 27, 27, 27] 33 4 S28 :=
  by decide +kernel
/-- The facet family of the class 28. -/
noncomputable def F28 : FacetFamily 5 := FacetFamily.ofCheck (A28.map fun a => (a, 1)) U28 _ _ 4
  S28 ok28
/-- The packed raises of the exponents. -/
def As28 : List ℕ := [(nat_lit 314747571934507106304), (nat_lit 333194334773213987072), (nat_lit
  315900512203827183632), (nat_lit 313666707951208894464), (nat_lit 332113470789915775232),
  (nat_lit 19671724276177698833), (nat_lit 314819648220528971792), (nat_lit 38118487114884579601),
  (nat_lit 20824664545497776161), (nat_lit 313738784237230759952), (nat_lit 19743800562199564321),
  (nat_lit 296305330356602671104), (nat_lit 19604169250958278913), (nat_lit
  314752093195309551872), (nat_lit 38050932089665159681), (nat_lit 297458270625922748432),
  (nat_lit 20757109520278356241), (nat_lit 295224466373304459264), (nat_lit 18523305267660067073),
  (nat_lit 313671229212011340032), (nat_lit 36970068106366947841), (nat_lit 1229482698273263633),
  (nat_lit 296377406642624536592), (nat_lit 19676245536980144401), (nat_lit 2382422967593340961),
  (nat_lit 295296542659326324752), (nat_lit 18595381553681932561), (nat_lit 1301558984295129121),
  (nat_lit 296309851617405116672), (nat_lit 19608690511760724481), (nat_lit
  295228987634106904832), (nat_lit 18527826528462512641), (nat_lit 1234003959075709201)]
/-- The packed raises of all exponents. -/
def Es28 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 314747571934507106304)), ((nat_lit 0), (nat_lit
  333194334773213987072)),
  ((nat_lit 0), (nat_lit 315900512203827183632)), ((nat_lit 0), (nat_lit 313666707951208894464)),
  ((nat_lit 0), (nat_lit 332113470789915775232)), ((nat_lit 0), (nat_lit 19671724276177698833)),
  ((nat_lit 0), (nat_lit 314819648220528971792)), ((nat_lit 0), (nat_lit 38118487114884579601)),
  ((nat_lit 0), (nat_lit 20824664545497776161)), ((nat_lit 0), (nat_lit 313738784237230759952)),
  ((nat_lit 0), (nat_lit 19743800562199564321)), ((nat_lit 0), (nat_lit 296305330356602671104)),
  ((nat_lit 0), (nat_lit 19604169250958278913)), ((nat_lit 0), (nat_lit 314752093195309551872)),
  ((nat_lit 0), (nat_lit 38050932089665159681)), ((nat_lit 0), (nat_lit 297458270625922748432)),
  ((nat_lit 0), (nat_lit 20757109520278356241)), ((nat_lit 0), (nat_lit 295224466373304459264)),
  ((nat_lit 0), (nat_lit 18523305267660067073)), ((nat_lit 0), (nat_lit 313671229212011340032)),
  ((nat_lit 0), (nat_lit 36970068106366947841)), ((nat_lit 0), (nat_lit 1229482698273263633)),
  ((nat_lit 0), (nat_lit 296377406642624536592)), ((nat_lit 0), (nat_lit 19676245536980144401)),
  ((nat_lit 0), (nat_lit 2382422967593340961)), ((nat_lit 0), (nat_lit 295296542659326324752)),
  ((nat_lit 0), (nat_lit 18595381553681932561)), ((nat_lit 0), (nat_lit 1301558984295129121)),
  ((nat_lit 0), (nat_lit 296309851617405116672)), ((nat_lit 0), (nat_lit 19608690511760724481)),
  ((nat_lit 0), (nat_lit 295228987634106904832)), ((nat_lit 0), (nat_lit 18527826528462512641)),
  ((nat_lit 0), (nat_lit 1234003959075709201)), ((nat_lit 1048576), (nat_lit
  313594650430185476352)), ((nat_lit 1048576), (nat_lit 332041413268892357120)), ((nat_lit
  1048576), (nat_lit 296300827860798672912)), ((nat_lit 1048576), (nat_lit 19599666755154280721)),
  ((nat_lit 1048576), (nat_lit 314747590699505553680)), ((nat_lit 1048576), (nat_lit
  38046429593861161489)), ((nat_lit 1048576), (nat_lit 297453768130118750240)), ((nat_lit
  1048576), (nat_lit 20752607024474358049)), ((nat_lit 1048576), (nat_lit 295219963877500461072)),
  ((nat_lit 1048576), (nat_lit 18518802771856068881)), ((nat_lit 1048576), (nat_lit
  313666726716207341840)), ((nat_lit 1048576), (nat_lit 36965565610562949649)), ((nat_lit
  1048576), (nat_lit 1224980202469265441)), ((nat_lit 1048576), (nat_lit 296372904146820538400)),
  ((nat_lit 1048576), (nat_lit 19671743041176146209)), ((nat_lit 1048576), (nat_lit
  2377920471789342769)), ((nat_lit 1048576), (nat_lit 295292040163522326560)), ((nat_lit 1048576),
  (nat_lit 18590879057877934369)), ((nat_lit 1048576), (nat_lit 1297056488491130929)), ((nat_lit
  1048576), (nat_lit 295152408852281041152)), ((nat_lit 1048576), (nat_lit 18451247746636648961)),
  ((nat_lit 1048576), (nat_lit 313599171690987921920)), ((nat_lit 1048576), (nat_lit
  36898010585343529729)), ((nat_lit 1048576), (nat_lit 1157425177249845521)), ((nat_lit 1048576),
  (nat_lit 296305349121601118480)), ((nat_lit 1048576), (nat_lit 19604188015956726289)), ((nat_lit
  1048576), (nat_lit 2310365446569922849)), ((nat_lit 1048576), (nat_lit 76561193951633681)),
  ((nat_lit 1048576), (nat_lit 295224485138302906640)), ((nat_lit 1048576), (nat_lit
  18523324032658514449)), ((nat_lit 1048576), (nat_lit 1229501463271711009)), ((nat_lit 1048576),
  (nat_lit 148637479973499169)), ((nat_lit 1048576), (nat_lit 295156930113083486720)), ((nat_lit
  1048576), (nat_lit 18455769007439094529)), ((nat_lit 1048576), (nat_lit 1161946438052291089)),
  ((nat_lit 1048576), (nat_lit 81082454754079249)), ((nat_lit 2097152), (nat_lit
  295147906356477042960)), ((nat_lit 2097152), (nat_lit 18446745250832650769)), ((nat_lit
  2097152), (nat_lit 313594669195183923728)), ((nat_lit 2097152), (nat_lit 36893508089539531537)),
  ((nat_lit 2097152), (nat_lit 1152922681445847329)), ((nat_lit 2097152), (nat_lit
  296300846625797120288)), ((nat_lit 2097152), (nat_lit 19599685520152728097)), ((nat_lit
  2097152), (nat_lit 2305862950765924657)), ((nat_lit 2097152), (nat_lit 72058698147635489)),
  ((nat_lit 2097152), (nat_lit 295219982642498908448)), ((nat_lit 2097152), (nat_lit
  18518821536854516257)), ((nat_lit 2097152), (nat_lit 1224998967467712817)), ((nat_lit 2097152),
  (nat_lit 144134984169500977)), ((nat_lit 2097152), (nat_lit 4503672928215569)), ((nat_lit
  2097152), (nat_lit 295152427617279488528)), ((nat_lit 2097152), (nat_lit 18451266511635096337)),
  ((nat_lit 2097152), (nat_lit 1157443942248292897)), ((nat_lit 2097152), (nat_lit
  76579958950081057)), ((nat_lit 2097152), (nat_lit 9024933730661137)), ((nat_lit 3145728),
  (nat_lit 1177124217377)), ((nat_lit 3145728), (nat_lit 295147925121475490336)), ((nat_lit
  3145728), (nat_lit 18446764015831098145)), ((nat_lit 3145728), (nat_lit 1152941446444294705)),
  ((nat_lit 3145728), (nat_lit 72077463146082865)), ((nat_lit 3145728), (nat_lit
  4522437926662945)), ((nat_lit 4194304), (nat_lit 19942122664753))]
/-- The packed raises of the exponents of numerators. -/
def Et28 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 313594650430185476352)), ((nat_lit
  1048576), (nat_lit
  332041413268892357120)), ((nat_lit 1048576), (nat_lit 296300827860798672912)), ((nat_lit
  1048576), (nat_lit 19599666755154280721)), ((nat_lit 1048576), (nat_lit 314747590699505553680)),
  ((nat_lit 1048576), (nat_lit 38046429593861161489)), ((nat_lit 1048576), (nat_lit
  297453768130118750240)), ((nat_lit 1048576), (nat_lit 20752607024474358049)), ((nat_lit
  1048576), (nat_lit 295219963877500461072)), ((nat_lit 1048576), (nat_lit 18518802771856068881)),
  ((nat_lit 1048576), (nat_lit 313666726716207341840)), ((nat_lit 1048576), (nat_lit
  36965565610562949649)), ((nat_lit 1048576), (nat_lit 1224980202469265441)), ((nat_lit 1048576),
  (nat_lit 296372904146820538400)), ((nat_lit 1048576), (nat_lit 19671743041176146209)), ((nat_lit
  1048576), (nat_lit 2377920471789342769)), ((nat_lit 1048576), (nat_lit 295292040163522326560)),
  ((nat_lit 1048576), (nat_lit 18590879057877934369)), ((nat_lit 1048576), (nat_lit
  1297056488491130929)), ((nat_lit 1048576), (nat_lit 295152408852281041152)), ((nat_lit 1048576),
  (nat_lit 18451247746636648961)), ((nat_lit 1048576), (nat_lit 313599171690987921920)), ((nat_lit
  1048576), (nat_lit 36898010585343529729)), ((nat_lit 1048576), (nat_lit 1157425177249845521)),
  ((nat_lit 1048576), (nat_lit 296305349121601118480)), ((nat_lit 1048576), (nat_lit
  19604188015956726289)), ((nat_lit 1048576), (nat_lit 2310365446569922849)), ((nat_lit 1048576),
  (nat_lit 76561193951633681)), ((nat_lit 1048576), (nat_lit 295224485138302906640)), ((nat_lit
  1048576), (nat_lit 18523324032658514449)), ((nat_lit 1048576), (nat_lit 1229501463271711009)),
  ((nat_lit 1048576), (nat_lit 148637479973499169)), ((nat_lit 1048576), (nat_lit
  295156930113083486720)), ((nat_lit 1048576), (nat_lit 18455769007439094529)), ((nat_lit
  1048576), (nat_lit 1161946438052291089)), ((nat_lit 1048576), (nat_lit 81082454754079249)),
  ((nat_lit 2097152), (nat_lit 295147906356477042960)), ((nat_lit 2097152), (nat_lit
  18446745250832650769)), ((nat_lit 2097152), (nat_lit 313594669195183923728)), ((nat_lit
  2097152), (nat_lit 36893508089539531537)), ((nat_lit 2097152), (nat_lit 1152922681445847329)),
  ((nat_lit 2097152), (nat_lit 296300846625797120288)), ((nat_lit 2097152), (nat_lit
  19599685520152728097)), ((nat_lit 2097152), (nat_lit 2305862950765924657)), ((nat_lit 2097152),
  (nat_lit 72058698147635489)), ((nat_lit 2097152), (nat_lit 295219982642498908448)), ((nat_lit
  2097152), (nat_lit 18518821536854516257)), ((nat_lit 2097152), (nat_lit 1224998967467712817)),
  ((nat_lit 2097152), (nat_lit 144134984169500977)), ((nat_lit 2097152), (nat_lit
  4503672928215569)), ((nat_lit 2097152), (nat_lit 295152427617279488528)), ((nat_lit 2097152),
  (nat_lit 18451266511635096337)), ((nat_lit 2097152), (nat_lit 1157443942248292897)), ((nat_lit
  2097152), (nat_lit 76579958950081057)), ((nat_lit 2097152), (nat_lit 9024933730661137)),
  ((nat_lit 3145728), (nat_lit 1177124217377)), ((nat_lit 3145728), (nat_lit
  295147925121475490336)), ((nat_lit 3145728), (nat_lit 18446764015831098145)), ((nat_lit
  3145728), (nat_lit 1152941446444294705)), ((nat_lit 3145728), (nat_lit 72077463146082865)),
  ((nat_lit 3145728), (nat_lit 4522437926662945)), ((nat_lit 4194304), (nat_lit 19942122664753))]
/-- The rows as pairs of natural numbers. -/
def V28 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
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
def C28 : Cols := ⟨[(nat_lit 1496577676626843260311920588169682895518862013366271), (nat_lit
  1461501637329574989551004300925365283842530738176), (nat_lit
  1427247691378031228377752996788344100380214272), (nat_lit
  1393795246979510026665226370435706098025472), (nat_lit
  1359801537763421512907379883283678494720), (nat_lit 5313015222717470547706236356665539585),
  (nat_lit 1299343104384081987198247370753024)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 295147923944351272959), (nat_lit
  18446762838706880768), (nat_lit 1152940269320077328), (nat_lit 72076286021865488), (nat_lit
  4521260802445568), (nat_lit 0), (nat_lit 18764998447376)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 55117871124751), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleAll
