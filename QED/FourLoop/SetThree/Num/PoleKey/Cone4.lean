/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 12 to 14 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleKey

/-! ### The class 12: 5 lines -/

/-- The exponents of the class 12. -/
noncomputable def A12 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 4609),
  (nat_lit 4624), (nat_lit 8449), (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit
  65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633),
  (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69889), (nat_lit
  69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169),
  (nat_lit 135184)].map (digsK 5)
/-- The exponents of the class 12 with the total power of the variables off the face, packed. -/
def tE12 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) .leaf) (nat_lit 4368) (nat_lit 0) (.node (.node .leaf (nat_lit 4369)
  (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) .leaf)) (nat_lit 4609) (nat_lit 0) (.node (.node
  (.node .leaf (nat_lit 4624) (nat_lit 0) .leaf) (nat_lit 8449) (nat_lit 0) .leaf) (nat_lit 8464)
  (nat_lit 0) (.node .leaf (nat_lit 65793) (nat_lit 0) .leaf))) (nat_lit 65794) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65809) (nat_lit 0) .leaf)
  (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 66049) (nat_lit 0) .leaf)) (nat_lit 66064)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf) (nat_lit 69634)
  (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0) (.node .leaf (nat_lit 69649) (nat_lit 0)
  .leaf)))) (nat_lit 69664) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 69889)
  (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node (.node
  .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 131329) (nat_lit 0) .leaf)) (nat_lit 131344)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184)
  (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) (.node .leaf (nat_lit 1048834) (nat_lit 0)
  .leaf))) (nat_lit 1048848) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1048849)
  (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) (.node
  .leaf (nat_lit 1049104) (nat_lit 0) .leaf)) (nat_lit 1052673) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 1052674) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit
  1052689) (nat_lit 0) (.node .leaf (nat_lit 1052704) (nat_lit 0) .leaf))))) (nat_lit 1052928)
  (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf)
  (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) (.node (.node .leaf (nat_lit
  1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) .leaf)) (nat_lit 1057024) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114) (nat_lit 0)
  .leaf) (nat_lit 1114128) (nat_lit 0) (.node .leaf (nat_lit 1114129) (nat_lit 0) .leaf)))
  (nat_lit 1114144) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1114368) (nat_lit 0)
  .leaf) (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit 1114624) (nat_lit 0) (.node .leaf (nat_lit
  1118208) (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0)
  (.node .leaf (nat_lit 1179649) (nat_lit 0) .leaf)))) (nat_lit 1179664) (nat_lit 0) (.node (.node
  (.node (.node (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0)
  .leaf) (nat_lit 2097153) (nat_lit 0) (.node (.node .leaf (nat_lit 2097154) (nat_lit 0) .leaf)
  (nat_lit 2097168) (nat_lit 0) .leaf)) (nat_lit 2097169) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 2097184) (nat_lit 0) .leaf) (nat_lit 2097408) (nat_lit 0) .leaf) (nat_lit 2097409)
  (nat_lit 0) (.node .leaf (nat_lit 2097664) (nat_lit 0) .leaf))) (nat_lit 2101248) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101504)
  (nat_lit 0) .leaf) (nat_lit 2105344) (nat_lit 0) (.node .leaf (nat_lit 2162688) (nat_lit 0)
  .leaf)) (nat_lit 2162689) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2166784) (nat_lit 0)
  .leaf) (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) (.node .leaf (nat_lit
  3145729) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E12 : List (List ℕ) := (keysK tE12).map (digsK 6)
/-- The rows of the class 12, with the losses. -/
def U12 : List (List ℤ) := [[0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1,
  1], [0, 0, 1, 1, 1, -2, 1],
  [1, 1, 0, 0, 0, -1, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0,
  1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0]]
/-- The completeness of the rows of the class 12. -/
def S12 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 1, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0,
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
theorem ok12 : FacetFamily.Ok 5 (A12.map fun a => (a, 1)) U12 ![19, 19, 24, 24, 24] 29 4 S12 :=
  by decide +kernel
/-- The facet family of the class 12. -/
noncomputable def F12 : FacetFamily 5 := FacetFamily.ofCheck (A12.map fun a => (a, 1)) U12 _ _ 4
  S12 ok12
/-- The packed raises of the exponents. -/
def As12 : List ℕ := [(nat_lit 1104075030784), (nat_lit 2203586724096), (nat_lit 73282879744),
  (nat_lit
  1172794573056), (nat_lit 142002422016), (nat_lit 1108370002448), (nat_lit 77577851408), (nat_lit
  1104343470593), (nat_lit 73551319553), (nat_lit 1103823372304), (nat_lit 2203335065616),
  (nat_lit 73031221264), (nat_lit 1172542914576), (nat_lit 141750763536), (nat_lit 1108118343968),
  (nat_lit 77326192928), (nat_lit 1099796840449), (nat_lit 2199308533761), (nat_lit 69004689409),
  (nat_lit 1168516382721), (nat_lit 137724231681), (nat_lit 1104091812113), (nat_lit 73299661073),
  (nat_lit 1100065280258), (nat_lit 69273129218), (nat_lit 1103840153633), (nat_lit 73048002593),
  (nat_lit 1099813621778), (nat_lit 69021470738)]
/-- The packed raises of all exponents. -/
def Es12 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1104075030784)), ((nat_lit 0), (nat_lit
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
  1103823442209)), ((nat_lit 1048576), (nat_lit 8606720561)), ((nat_lit 1048576), (nat_lit
  285217042)), ((nat_lit 1048576), (nat_lit 1099796910354)), ((nat_lit 1048576), (nat_lit
  69004759314)), ((nat_lit 1048576), (nat_lit 4580188706)), ((nat_lit 1048576), (nat_lit
  553656851)), ((nat_lit 1048576), (nat_lit 1099545251874)), ((nat_lit 1048576), (nat_lit
  68753100834)), ((nat_lit 1048576), (nat_lit 4328530226)), ((nat_lit 1048576), (nat_lit
  301998371)), ((nat_lit 2097152), (nat_lit 1099511759121)), ((nat_lit 2097152), (nat_lit
  2199023452433)), ((nat_lit 2097152), (nat_lit 68719608081)), ((nat_lit 2097152), (nat_lit
  1168231301393)), ((nat_lit 2097152), (nat_lit 137439150353)), ((nat_lit 2097152), (nat_lit
  4295037473)), ((nat_lit 2097152), (nat_lit 1103806730785)), ((nat_lit 2097152), (nat_lit
  8590009137)), ((nat_lit 2097152), (nat_lit 268505618)), ((nat_lit 2097152), (nat_lit
  1099780198930)), ((nat_lit 2097152), (nat_lit 4563477282)), ((nat_lit 2097152), (nat_lit
  536945427)), ((nat_lit 2097152), (nat_lit 16847138)), ((nat_lit 2097152), (nat_lit
  1099528540450)), ((nat_lit 2097152), (nat_lit 285286947)), ((nat_lit 2097152), (nat_lit
  33628467)), ((nat_lit 3145728), (nat_lit 135714)), ((nat_lit 3145728), (nat_lit 1099511829026))]
/-- The packed raises of the exponents of numerators. -/
def Et12 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 1103806660880)), ((nat_lit 1048576),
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
  1048576), (nat_lit 8606720561)), ((nat_lit 1048576), (nat_lit 285217042)), ((nat_lit 1048576),
  (nat_lit 1099796910354)), ((nat_lit 1048576), (nat_lit 69004759314)), ((nat_lit 1048576),
  (nat_lit 4580188706)), ((nat_lit 1048576), (nat_lit 553656851)), ((nat_lit 1048576), (nat_lit
  1099545251874)), ((nat_lit 1048576), (nat_lit 68753100834)), ((nat_lit 1048576), (nat_lit
  4328530226)), ((nat_lit 1048576), (nat_lit 301998371)), ((nat_lit 2097152), (nat_lit
  1099511759121)), ((nat_lit 2097152), (nat_lit 2199023452433)), ((nat_lit 2097152), (nat_lit
  68719608081)), ((nat_lit 2097152), (nat_lit 1168231301393)), ((nat_lit 2097152), (nat_lit
  137439150353)), ((nat_lit 2097152), (nat_lit 4295037473)), ((nat_lit 2097152), (nat_lit
  1103806730785)), ((nat_lit 2097152), (nat_lit 8590009137)), ((nat_lit 2097152), (nat_lit
  268505618)), ((nat_lit 2097152), (nat_lit 1099780198930)), ((nat_lit 2097152), (nat_lit
  4563477282)), ((nat_lit 2097152), (nat_lit 536945427)), ((nat_lit 2097152), (nat_lit 16847138)),
  ((nat_lit 2097152), (nat_lit 1099528540450)), ((nat_lit 2097152), (nat_lit 285286947)),
  ((nat_lit 2097152), (nat_lit 33628467)), ((nat_lit 3145728), (nat_lit 135714)), ((nat_lit
  3145728), (nat_lit 1099511829026))]
/-- The rows as pairs of natural numbers. -/
def V12 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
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
def C12 : Cols := ⟨[(nat_lit 1267650600228228276696307990528), (nat_lit
  1237940039284255474503909376), (nat_lit
  1208925818488730342654976), (nat_lit 1180590494818579251201), (nat_lit 1151795605773747201),
  (nat_lit 4502497967209471), (nat_lit 1100586419201)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 1099511693312), (nat_lit
  68719542272), (nat_lit 4294971664), (nat_lit 268439809), (nat_lit 16781329), (nat_lit 0),
  (nat_lit 69905)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  74001), (nat_lit 0)]⟩
/-! ### The class 13: 5 lines -/

/-- The exponents of the class 13. -/
noncomputable def A13 : List (List ℕ) := [(nat_lit 273), (nat_lit 274), (nat_lit 529), (nat_lit
  4113), (nat_lit 4114), (nat_lit 4368),
  (nat_lit 4369), (nat_lit 4624), (nat_lit 8209), (nat_lit 8464), (nat_lit 65793), (nat_lit
  65794), (nat_lit 65808), (nat_lit 65809), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633),
  (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69888), (nat_lit 69889), (nat_lit
  69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329),
  (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 13 with the total power of the variables off the face, packed. -/
def tE13 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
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
noncomputable def E13 : List (List ℕ) := (keysK tE13).map (digsK 6)
/-- The rows of the class 13, with the losses. -/
def U13 : List (List ℤ) := [[0, -1, 0, 0, 0, 1], [0, 0, 1, 1, 0, -1, 1], [0, 1, 0, 0, 1, -1, 1],
  [1, 1, 0, 1, 0, -1, 1],
  [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1],
  [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1,
  0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 13. -/
def S13 : List (List ℤ × List (List ℤ)) := [([0, -1, 0, 0, 0, 1], [[0, 1, 0, 0, 0, 1], [0, 1, 0,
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
theorem ok13 : FacetFamily.Ok 5 (A13.map fun a => (a, 1)) U13 ![22, 19, 26, 26, 27] 32 4 S13 :=
  by decide +kernel
/-- The facet family of the class 13. -/
noncomputable def F13 : FacetFamily 5 := FacetFamily.ofCheck (A13.map fun a => (a, 1)) U13 _ _ 4
  S13 ok13
/-- The packed raises of the exponents. -/
def As13 : List ℕ := [(nat_lit 4802667077439488), (nat_lit 9306271286108160), (nat_lit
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
def Es13 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4802667077439488)), ((nat_lit 0), (nat_lit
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
def Et13 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 4785074891464960)), ((nat_lit 1048576),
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
def V13 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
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
def C13 : Cols := ⟨[(nat_lit 1361129467682517123921778333303858790400), (nat_lit
  1329227994548185941183710637067337727), (nat_lit 1298072977903775187035100282881024), (nat_lit
  1266413870295355257668975461376), (nat_lit 1393796574908162709614870079197480989229056),
  (nat_lit 4948131016192464668031187969), (nat_lit 1210107565283851686118400)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  4503604208668672), (nat_lit 281479558009087), (nat_lit 17596767272976), (nat_lit 1104075100176),
  (nat_lit 72057598349738240), (nat_lit 0), (nat_lit 4581298448)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 13456511247), (nat_lit 0)]⟩
/-! ### The class 14: 5 lines -/

/-- The exponents of the class 14. -/
noncomputable def A14 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4354), (nat_lit 4368), (nat_lit
  4369), (nat_lit 4384), (nat_lit 4609),
  (nat_lit 4624), (nat_lit 8449), (nat_lit 8464), (nat_lit 65793), (nat_lit 65794), (nat_lit
  65808), (nat_lit 65809), (nat_lit 65824), (nat_lit 66049), (nat_lit 66064), (nat_lit 69633),
  (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888), (nat_lit
  69889), (nat_lit 69904), (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984),
  (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map
  (digsK 5)
/-- The exponents of the class 14 with the total power of the variables off the face, packed. -/
def tE14 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4354) (nat_lit 0) (.node .leaf (nat_lit 4368) (nat_lit 0) .leaf)) (nat_lit 4369)
  (nat_lit 0) (.node (.node .leaf (nat_lit 4384) (nat_lit 0) .leaf) (nat_lit 4609) (nat_lit 0)
  .leaf)) (nat_lit 4624) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 8449) (nat_lit 0) .leaf)
  (nat_lit 8464) (nat_lit 0) .leaf) (nat_lit 65793) (nat_lit 0) (.node (.node .leaf (nat_lit
  65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) .leaf))) (nat_lit 65809) (nat_lit 0)
  (.node (.node (.node (.node .leaf (nat_lit 65824) (nat_lit 0) .leaf) (nat_lit 66049) (nat_lit 0)
  .leaf) (nat_lit 66064) (nat_lit 0) (.node (.node .leaf (nat_lit 69633) (nat_lit 0) .leaf)
  (nat_lit 69634) (nat_lit 0) .leaf)) (nat_lit 69648) (nat_lit 0) (.node (.node (.node .leaf
  (nat_lit 69649) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit
  0) (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904) (nat_lit 0) .leaf))))
  (nat_lit 70144) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 73729) (nat_lit 0)
  .leaf) (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node (.node .leaf
  (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf)) (nat_lit 135169)
  (nat_lit 0) (.node (.node (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit 135424)
  (nat_lit 0) .leaf) (nat_lit 1048833) (nat_lit 0) (.node (.node .leaf (nat_lit 1048834) (nat_lit
  0) .leaf) (nat_lit 1048848) (nat_lit 0) .leaf))) (nat_lit 1048849) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1049089) (nat_lit 0) .leaf)
  (nat_lit 1049104) (nat_lit 0) (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit
  1052674) (nat_lit 0) .leaf)) (nat_lit 1052688) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1052689) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0) .leaf) (nat_lit 1052928) (nat_lit 0)
  (.node (.node .leaf (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0)
  .leaf))))) (nat_lit 1053184) (nat_lit 0) (.node (.node (.node (.node (.node (.node .leaf
  (nat_lit 1056769) (nat_lit 0) .leaf) (nat_lit 1056784) (nat_lit 0) (.node .leaf (nat_lit
  1057024) (nat_lit 0) .leaf)) (nat_lit 1114113) (nat_lit 0) (.node (.node .leaf (nat_lit 1114114)
  (nat_lit 0) .leaf) (nat_lit 1114128) (nat_lit 0) .leaf)) (nat_lit 1114129) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368) (nat_lit 0) .leaf)
  (nat_lit 1114369) (nat_lit 0) (.node (.node .leaf (nat_lit 1114384) (nat_lit 0) .leaf) (nat_lit
  1114624) (nat_lit 0) .leaf))) (nat_lit 1118208) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 1118209) (nat_lit 0) .leaf) (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1122304) (nat_lit 0) .leaf) (nat_lit 1179649) (nat_lit
  0) .leaf)) (nat_lit 1179664) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1179904) (nat_lit
  0) .leaf) (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit 2097153) (nat_lit 0) (.node (.node .leaf
  (nat_lit 2097154) (nat_lit 0) .leaf) (nat_lit 2097168) (nat_lit 0) .leaf)))) (nat_lit 2097169)
  (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2097184) (nat_lit 0) .leaf)
  (nat_lit 2097408) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit 0) (.node (.node .leaf (nat_lit
  2097424) (nat_lit 0) .leaf) (nat_lit 2097664) (nat_lit 0) .leaf)) (nat_lit 2101248) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0)
  .leaf) (nat_lit 2101504) (nat_lit 0) (.node (.node .leaf (nat_lit 2105344) (nat_lit 0) .leaf)
  (nat_lit 2162688) (nat_lit 0) .leaf))) (nat_lit 2162689) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 2162704) (nat_lit 0) .leaf) (nat_lit 2162944) (nat_lit 0) .leaf) (nat_lit
  2166784) (nat_lit 0) (.node (.node .leaf (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728)
  (nat_lit 0) .leaf)) (nat_lit 3145729) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145744)
  (nat_lit 0) .leaf) (nat_lit 3145984) (nat_lit 0) .leaf) (nat_lit 3149824) (nat_lit 0) (.node
  (.node .leaf (nat_lit 3211264) (nat_lit 0) .leaf) (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E14 : List (List ℕ) := (keysK tE14).map (digsK 6)
/-- The rows of the class 14, with the losses. -/
def U14 : List (List ℤ) := [[0, 0, 0, 1, 1, -1, 1], [0, 0, 1, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1,
  1], [0, 0, 1, 1, 1, -2, 1],
  [1, 1, 0, 0, 1, -1, 1], [1, 1, 0, 1, 0, -1, 1], [1, 1, 0, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1],
  [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1, 1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4],
  [0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0,
  0]]
/-- The completeness of the rows of the class 14. -/
def S14 : List (List ℤ × List (List ℤ)) := [([1, 1, 1, 1, 1, -3, 1], [[0, 0, 0, 0, 3, 1], [0, 0,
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
  2, 1], [2, 0, 0, 0, 1, 1], [2, 0, 0, 0, 2, 1]]), ([0, 0, 0, 1, 1, -1, 1], [[0, 3, 0, 0, 1, 1],
  [0, 3, 0, 1, 0, 1], [3, 0, 0, 0, 1, 1], [3, 0, 0, 1, 0, 1]]), ([0, 0, 1, 0, 1, -1, 1], [[0, 2,
  1, 1, 0, 1], [2, 0, 1, 1, 0, 1]]), ([0, 0, 1, 1, 1, -2, 1], [[0, 2, 0, 1, 1, 1], [0, 2, 1, 0, 1,
  1], [2, 0, 0, 1, 1, 1], [2, 0, 1, 0, 1, 1]]), ([0, 0, 1, 1, 0, -1, 1], [])]
theorem ok14 : FacetFamily.Ok 5 (A14.map fun a => (a, 1)) U14 ![19, 19, 29, 29, 29] 33 4 S14 :=
  by decide +kernel
/-- The facet family of the class 14. -/
noncomputable def F14 : FacetFamily 5 := FacetFamily.ofCheck (A14.map fun a => (a, 1)) U14 _ _ 4
  S14 ok14
/-- The packed raises of the exponents. -/
def As14 : List ℕ := [(nat_lit 18523305336363811072), (nat_lit 36970050582885761280), (nat_lit
  1229482767261106432),
  (nat_lit 19676228013783056640), (nat_lit 2382405444680352000), (nat_lit 18595364103196250640),
  (nat_lit 1301541534093546000), (nat_lit 18527810104240116225), (nat_lit 1233987535137411585),
  (nat_lit 18519083147287658512), (nat_lit 36965828393809608720), (nat_lit 1225260578184953872),
  (nat_lit 19672005824706904080), (nat_lit 2378183255604199440), (nat_lit 18591141914120098080),
  (nat_lit 1297319345017393440), (nat_lit 18451529148331524097), (nat_lit 36898274394853474305),
  (nat_lit 1157706579228819457), (nat_lit 19604451825750769665), (nat_lit 2310629256648065025),
  (nat_lit 76842668642013457), (nat_lit 18523587915163963665), (nat_lit 1229765346061259025),
  (nat_lit 148901435474453025), (nat_lit 18456033916207829250), (nat_lit 1162211347105124610),
  (nat_lit 81347436518318610), (nat_lit 18519365726087811105), (nat_lit 1225543156985106465),
  (nat_lit 18451811727131676690), (nat_lit 1157989158028972050), (nat_lit 77125247442166050)]
/-- The packed raises of all exponents. -/
def Es14 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18523305336363811072)), ((nat_lit 0), (nat_lit
  36970050582885761280)),
  ((nat_lit 0), (nat_lit 1229482767261106432)), ((nat_lit 0), (nat_lit 19676228013783056640)),
  ((nat_lit 0), (nat_lit 2382405444680352000)), ((nat_lit 0), (nat_lit 18595364103196250640)),
  ((nat_lit 0), (nat_lit 1301541534093546000)), ((nat_lit 0), (nat_lit 18527810104240116225)),
  ((nat_lit 0), (nat_lit 1233987535137411585)), ((nat_lit 0), (nat_lit 18519083147287658512)),
  ((nat_lit 0), (nat_lit 36965828393809608720)), ((nat_lit 0), (nat_lit 1225260578184953872)),
  ((nat_lit 0), (nat_lit 19672005824706904080)), ((nat_lit 0), (nat_lit 2378183255604199440)),
  ((nat_lit 0), (nat_lit 18591141914120098080)), ((nat_lit 0), (nat_lit 1297319345017393440)),
  ((nat_lit 0), (nat_lit 18451529148331524097)), ((nat_lit 0), (nat_lit 36898274394853474305)),
  ((nat_lit 0), (nat_lit 1157706579228819457)), ((nat_lit 0), (nat_lit 19604451825750769665)),
  ((nat_lit 0), (nat_lit 2310629256648065025)), ((nat_lit 0), (nat_lit 76842668642013457)),
  ((nat_lit 0), (nat_lit 18523587915163963665)), ((nat_lit 0), (nat_lit 1229765346061259025)),
  ((nat_lit 0), (nat_lit 148901435474453025)), ((nat_lit 0), (nat_lit 18456033916207829250)),
  ((nat_lit 0), (nat_lit 1162211347105124610)), ((nat_lit 0), (nat_lit 81347436518318610)),
  ((nat_lit 0), (nat_lit 18519365726087811105)), ((nat_lit 0), (nat_lit 1225543156985106465)),
  ((nat_lit 0), (nat_lit 18451811727131676690)), ((nat_lit 0), (nat_lit 1157989158028972050)),
  ((nat_lit 0), (nat_lit 77125247442166050)), ((nat_lit 1048576), (nat_lit 18518801741299908880)),
  ((nat_lit 1048576), (nat_lit 36965546987821859088)), ((nat_lit 1048576), (nat_lit
  1224979172197204240)), ((nat_lit 1048576), (nat_lit 19671724418719154448)), ((nat_lit 1048576),
  (nat_lit 2377901849616449808)), ((nat_lit 1048576), (nat_lit 18590860508132348448)), ((nat_lit
  1048576), (nat_lit 1297037939029643808)), ((nat_lit 1048576), (nat_lit 18451247742343774465)),
  ((nat_lit 1048576), (nat_lit 36897992988865724673)), ((nat_lit 1048576), (nat_lit
  1157425173241069825)), ((nat_lit 1048576), (nat_lit 19604170419763020033)), ((nat_lit 1048576),
  (nat_lit 2310347850660315393)), ((nat_lit 1048576), (nat_lit 76561262654263825)), ((nat_lit
  1048576), (nat_lit 18523306509176214033)), ((nat_lit 1048576), (nat_lit 1229483940073509393)),
  ((nat_lit 1048576), (nat_lit 148620029486703393)), ((nat_lit 1048576), (nat_lit
  18455752510220079618)), ((nat_lit 1048576), (nat_lit 1161929941117374978)), ((nat_lit 1048576),
  (nat_lit 81066030530568978)), ((nat_lit 1048576), (nat_lit 18447025553267621905)), ((nat_lit
  1048576), (nat_lit 36893770799789572113)), ((nat_lit 1048576), (nat_lit 1153202984164917265)),
  ((nat_lit 1048576), (nat_lit 19599948230686867473)), ((nat_lit 1048576), (nat_lit
  2306125661584162833)), ((nat_lit 1048576), (nat_lit 72339073578111265)), ((nat_lit 1048576),
  (nat_lit 18519084320100061473)), ((nat_lit 1048576), (nat_lit 1225261750997356833)), ((nat_lit
  1048576), (nat_lit 144397840410550833)), ((nat_lit 1048576), (nat_lit 4785074621976850)),
  ((nat_lit 1048576), (nat_lit 18451530321143927058)), ((nat_lit 1048576), (nat_lit
  1157707752041222418)), ((nat_lit 1048576), (nat_lit 76843841454416418)), ((nat_lit 1048576),
  (nat_lit 9289842498282003)), ((nat_lit 1048576), (nat_lit 18447308132067774498)), ((nat_lit
  1048576), (nat_lit 1153485562965069858)), ((nat_lit 1048576), (nat_lit 72621652378263858)),
  ((nat_lit 1048576), (nat_lit 5067653422129443)), ((nat_lit 2097152), (nat_lit
  18446744147279872273)), ((nat_lit 2097152), (nat_lit 36893489393801822481)), ((nat_lit 2097152),
  (nat_lit 1152921578177167633)), ((nat_lit 2097152), (nat_lit 19599666824699117841)), ((nat_lit
  2097152), (nat_lit 2305844255596413201)), ((nat_lit 2097152), (nat_lit 72057667590361633)),
  ((nat_lit 2097152), (nat_lit 18518802914112311841)), ((nat_lit 2097152), (nat_lit
  1224980345009607201)), ((nat_lit 2097152), (nat_lit 144116434422801201)), ((nat_lit 2097152),
  (nat_lit 4503668634227218)), ((nat_lit 2097152), (nat_lit 18451248915156177426)), ((nat_lit
  2097152), (nat_lit 1157426346053472786)), ((nat_lit 2097152), (nat_lit 76562435466666786)),
  ((nat_lit 2097152), (nat_lit 9008436510532371)), ((nat_lit 2097152), (nat_lit 281479558074658)),
  ((nat_lit 2097152), (nat_lit 18447026726080024866)), ((nat_lit 2097152), (nat_lit
  1153204156977320226)), ((nat_lit 2097152), (nat_lit 72340246390514226)), ((nat_lit 2097152),
  (nat_lit 4786247434379811)), ((nat_lit 2097152), (nat_lit 564058358227251)), ((nat_lit 3145728),
  (nat_lit 73570325026)), ((nat_lit 3145728), (nat_lit 18446745320092275234)), ((nat_lit 3145728),
  (nat_lit 1152922750989570594)), ((nat_lit 3145728), (nat_lit 72058840402764594)), ((nat_lit
  3145728), (nat_lit 4504841446630179)), ((nat_lit 3145728), (nat_lit 282652370477619)), ((nat_lit
  4194304), (nat_lit 1246382727987))]
/-- The packed raises of the exponents of numerators. -/
def Et14 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 18518801741299908880)), ((nat_lit
  1048576), (nat_lit
  36965546987821859088)), ((nat_lit 1048576), (nat_lit 1224979172197204240)), ((nat_lit 1048576),
  (nat_lit 19671724418719154448)), ((nat_lit 1048576), (nat_lit 2377901849616449808)), ((nat_lit
  1048576), (nat_lit 18590860508132348448)), ((nat_lit 1048576), (nat_lit 1297037939029643808)),
  ((nat_lit 1048576), (nat_lit 18451247742343774465)), ((nat_lit 1048576), (nat_lit
  36897992988865724673)), ((nat_lit 1048576), (nat_lit 1157425173241069825)), ((nat_lit 1048576),
  (nat_lit 19604170419763020033)), ((nat_lit 1048576), (nat_lit 2310347850660315393)), ((nat_lit
  1048576), (nat_lit 76561262654263825)), ((nat_lit 1048576), (nat_lit 18523306509176214033)),
  ((nat_lit 1048576), (nat_lit 1229483940073509393)), ((nat_lit 1048576), (nat_lit
  148620029486703393)), ((nat_lit 1048576), (nat_lit 18455752510220079618)), ((nat_lit 1048576),
  (nat_lit 1161929941117374978)), ((nat_lit 1048576), (nat_lit 81066030530568978)), ((nat_lit
  1048576), (nat_lit 18447025553267621905)), ((nat_lit 1048576), (nat_lit 36893770799789572113)),
  ((nat_lit 1048576), (nat_lit 1153202984164917265)), ((nat_lit 1048576), (nat_lit
  19599948230686867473)), ((nat_lit 1048576), (nat_lit 2306125661584162833)), ((nat_lit 1048576),
  (nat_lit 72339073578111265)), ((nat_lit 1048576), (nat_lit 18519084320100061473)), ((nat_lit
  1048576), (nat_lit 1225261750997356833)), ((nat_lit 1048576), (nat_lit 144397840410550833)),
  ((nat_lit 1048576), (nat_lit 4785074621976850)), ((nat_lit 1048576), (nat_lit
  18451530321143927058)), ((nat_lit 1048576), (nat_lit 1157707752041222418)), ((nat_lit 1048576),
  (nat_lit 76843841454416418)), ((nat_lit 1048576), (nat_lit 9289842498282003)), ((nat_lit
  1048576), (nat_lit 18447308132067774498)), ((nat_lit 1048576), (nat_lit 1153485562965069858)),
  ((nat_lit 1048576), (nat_lit 72621652378263858)), ((nat_lit 1048576), (nat_lit
  5067653422129443)), ((nat_lit 2097152), (nat_lit 18446744147279872273)), ((nat_lit 2097152),
  (nat_lit 36893489393801822481)), ((nat_lit 2097152), (nat_lit 1152921578177167633)), ((nat_lit
  2097152), (nat_lit 19599666824699117841)), ((nat_lit 2097152), (nat_lit 2305844255596413201)),
  ((nat_lit 2097152), (nat_lit 72057667590361633)), ((nat_lit 2097152), (nat_lit
  18518802914112311841)), ((nat_lit 2097152), (nat_lit 1224980345009607201)), ((nat_lit 2097152),
  (nat_lit 144116434422801201)), ((nat_lit 2097152), (nat_lit 4503668634227218)), ((nat_lit
  2097152), (nat_lit 18451248915156177426)), ((nat_lit 2097152), (nat_lit 1157426346053472786)),
  ((nat_lit 2097152), (nat_lit 76562435466666786)), ((nat_lit 2097152), (nat_lit
  9008436510532371)), ((nat_lit 2097152), (nat_lit 281479558074658)), ((nat_lit 2097152), (nat_lit
  18447026726080024866)), ((nat_lit 2097152), (nat_lit 1153204156977320226)), ((nat_lit 2097152),
  (nat_lit 72340246390514226)), ((nat_lit 2097152), (nat_lit 4786247434379811)), ((nat_lit
  2097152), (nat_lit 564058358227251)), ((nat_lit 3145728), (nat_lit 73570325026)), ((nat_lit
  3145728), (nat_lit 18446745320092275234)), ((nat_lit 3145728), (nat_lit 1152922750989570594)),
  ((nat_lit 3145728), (nat_lit 72058840402764594)), ((nat_lit 3145728), (nat_lit
  4504841446630179)), ((nat_lit 3145728), (nat_lit 282652370477619)), ((nat_lit 4194304), (nat_lit
  1246382727987))]
/-- The rows as pairs of natural numbers. -/
def V14 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)),
  ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 2)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 1), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 3)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)),
  ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C14 : Cols := ⟨[(nat_lit 1461501637330901621398359949384455952654063894528), (nat_lit
  1427247692704663075733402637622428134514098176), (nat_lit
  1393796573611358621462649410925017774949376), (nat_lit
  1361128170878427760415260126280181350401), (nat_lit 1327931189222091321198613167268168705),
  (nat_lit 5188491428435029831745469879942143), (nat_lit 1268889750375080065623288448001)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 18446745246521950208), (nat_lit 1152922677419245568), (nat_lit 72058766832439568),
  (nat_lit 4504767876305153), (nat_lit 282578800152593), (nat_lit 0), (nat_lit 1172812402961)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 3444866883857),
  (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleKey
