/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleSector

/-!
# Classes of faces: exponents and rows

For the classes 14 to 16 of faces of the sectors, the exponents of the two polynomials and
the rows of the cone that they span, with a certificate that the rows are complete.
-/

@[expose] public section

open QED.DimReg QED.DimReg.LineCont QED.DimReg.Sector QED.DimReg.LineCont.Pack
open QED.DimReg.GaussCert Filter Topology Asymptotics
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.PoleBGHJ

/-! ### The class 14: 5 lines -/

/-- The exponents of the class 14. -/
noncomputable def A14 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65808), (nat_lit 65824),
  (nat_lit 66049), (nat_lit 66064), (nat_lit
  69633), (nat_lit 69648), (nat_lit 69664), (nat_lit 69888), (nat_lit 69889), (nat_lit 69904),
  (nat_lit 70144), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit 131329), (nat_lit
  131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 14 with the total power of the variables off the face, packed. -/
def tE14 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf (nat_lit 66049)
  (nat_lit 0) .leaf)) (nat_lit 66064) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 69633)
  (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0) .leaf) (nat_lit 69664) (nat_lit 0) (.node .leaf
  (nat_lit 69888) (nat_lit 0) .leaf))) (nat_lit 69889) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69904) (nat_lit 0) .leaf) (nat_lit 70144) (nat_lit 0) .leaf) (nat_lit 73729)
  (nat_lit 0) (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf)) (nat_lit 73984) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf) (nat_lit 131344) (nat_lit 0) .leaf)
  (nat_lit 135169) (nat_lit 0) (.node .leaf (nat_lit 135184) (nat_lit 0) .leaf)))) (nat_lit
  135424) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 1048833) (nat_lit 0)
  .leaf) (nat_lit 1048848) (nat_lit 0) .leaf) (nat_lit 1048864) (nat_lit 0) (.node .leaf (nat_lit
  1049089) (nat_lit 0) .leaf)) (nat_lit 1049104) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1052673) (nat_lit 0) .leaf) (nat_lit 1052688) (nat_lit 0) .leaf) (nat_lit 1052704) (nat_lit 0)
  (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf))) (nat_lit 1052929) (nat_lit 0) (.node (.node
  (.node (.node .leaf (nat_lit 1052944) (nat_lit 0) .leaf) (nat_lit 1053184) (nat_lit 0) .leaf)
  (nat_lit 1056769) (nat_lit 0) (.node .leaf (nat_lit 1056784) (nat_lit 0) .leaf)) (nat_lit
  1057024) (nat_lit 0) (.node (.node .leaf (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114128)
  (nat_lit 0) (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf))))) (nat_lit 1114368) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114369) (nat_lit 0) .leaf) (nat_lit
  1114384) (nat_lit 0) .leaf) (nat_lit 1114624) (nat_lit 0) (.node .leaf (nat_lit 1118208)
  (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1118224)
  (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) (.node
  .leaf (nat_lit 1179649) (nat_lit 0) .leaf))) (nat_lit 1179664) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit
  2097153) (nat_lit 0) (.node .leaf (nat_lit 2097168) (nat_lit 0) .leaf)) (nat_lit 2097184)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2097408) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit
  0) (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf)))) (nat_lit 2097664) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2101248) (nat_lit 0) .leaf) (nat_lit 2101249)
  (nat_lit 0) .leaf) (nat_lit 2101264) (nat_lit 0) (.node .leaf (nat_lit 2101504) (nat_lit 0)
  .leaf)) (nat_lit 2105344) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 2162688) (nat_lit 0)
  .leaf) (nat_lit 2162689) (nat_lit 0) .leaf) (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit
  2162944) (nat_lit 0) .leaf))) (nat_lit 2166784) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 2228224) (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit 3145729)
  (nat_lit 0) (.node .leaf (nat_lit 3145744) (nat_lit 0) .leaf)) (nat_lit 3145984) (nat_lit 0)
  (.node (.node .leaf (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node
  .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E14 : List (List ℕ) := (keysK tE14).map (digsK 6)
/-- The rows of the class 14, with the losses. -/
def U14 : List (List ℤ) := [[-2, -1, 0, 0, 0, 2], [0, 0, 0, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1, 1],
  [1, 1, 0, 1, 0, -1, 1],
  [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 0, 1, 0, 0], [0,
  0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 14. -/
def S14 : List (List ℤ × List (List ℤ)) := [([0, 0, 0, 0, 1, -1, 1], [[0, 0, 0, 0, 1, 1], [0, 0,
  0, 3, 1, 1], [0, 0, 3, 0, 1, 1], [0, 3, 0,
  0, 1, 1], [3, 0, 0, 0, 1, 1]]), ([-2, -1, 0, 0, 0, 2], [[0, 2, 0, 0, 1, 1], [0, 2, 0, 0, 2, 1],
  [0, 2, 0, 1, 1, 1], [0, 2, 1, 0, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 3, 1], [1, 0, 0, 2, 1,
  1], [1, 0, 2, 0, 1, 1]]), ([1, 1, 0, 1, 0, -1, 1], [[0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 3, 1], [0,
  0, 2, 1, 1, 1], [0, 1, 0, 0, 1, 1], [0, 1, 0, 0, 3, 1], [0, 1, 2, 0, 1, 1]]), ([1, 1, 1, 0, 0,
  -1, 1], [[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 2, 1], [0, 0, 1, 2, 1, 1], [0, 1, 0, 2, 1, 1]]), ([1,
  1, 1, 1, 0, -2, 1], [[0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 2, 1], [0, 1, 1, 0, 1, 1], [0, 1, 1, 0, 2,
  1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 2, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1]]), ([0, 0, 1,
  1, 0, -1, 1], [])]
theorem ok14 : FacetFamily.Ok 5 (A14.map fun a => (a, 1)) U14 ![7, 11, 16, 16, 25] 20 4 S14 :=
  by decide +kernel
/-- The facet family of the class 14. -/
noncomputable def F14 : FacetFamily 5 := FacetFamily.ofCheck (A14.map fun a => (a, 1)) U14 _ _ 4
  S14 ok14
/-- The packed raises of the exponents. -/
def As14 : List ℕ := [(nat_lit 18695992705024), (nat_lit 17665200553985), (nat_lit
  17733921148928), (nat_lit
  18700288786688), (nat_lit 17669496635649), (nat_lit 18691966111744), (nat_lit 17661173960705),
  (nat_lit 17729894555648), (nat_lit 17596749447426), (nat_lit 18696262193408), (nat_lit
  17665470042369), (nat_lit 17601045529090), (nat_lit 18692235600128), (nat_lit 17661443449089),
  (nat_lit 17597018935810), (nat_lit 36288178749456), (nat_lit 35257386598417), (nat_lit
  36284152156176), (nat_lit 35253360005137), (nat_lit 35188935491858)]
/-- The packed raises of all exponents. -/
def Es14 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 18695992705024)), ((nat_lit 0), (nat_lit
  17665200553985)), ((nat_lit 0),
  (nat_lit 17733921148928)), ((nat_lit 0), (nat_lit 18700288786688)), ((nat_lit 0), (nat_lit
  17669496635649)), ((nat_lit 0), (nat_lit 18691966111744)), ((nat_lit 0), (nat_lit
  17661173960705)), ((nat_lit 0), (nat_lit 17729894555648)), ((nat_lit 0), (nat_lit
  17596749447426)), ((nat_lit 0), (nat_lit 18696262193408)), ((nat_lit 0), (nat_lit
  17665470042369)), ((nat_lit 0), (nat_lit 17601045529090)), ((nat_lit 0), (nat_lit
  18692235600128)), ((nat_lit 0), (nat_lit 17661443449089)), ((nat_lit 0), (nat_lit
  17597018935810)), ((nat_lit 0), (nat_lit 36288178749456)), ((nat_lit 0), (nat_lit
  35257386598417)), ((nat_lit 0), (nat_lit 36284152156176)), ((nat_lit 0), (nat_lit
  35253360005137)), ((nat_lit 0), (nat_lit 35188935491858)), ((nat_lit 1048576), (nat_lit
  1103807779072)), ((nat_lit 1048576), (nat_lit 73015628033)), ((nat_lit 1048576), (nat_lit
  141736222976)), ((nat_lit 1048576), (nat_lit 1108103860736)), ((nat_lit 1048576), (nat_lit
  77311709697)), ((nat_lit 1048576), (nat_lit 1099781185792)), ((nat_lit 1048576), (nat_lit
  68989034753)), ((nat_lit 1048576), (nat_lit 137709629696)), ((nat_lit 1048576), (nat_lit
  4564521474)), ((nat_lit 1048576), (nat_lit 1104077267456)), ((nat_lit 1048576), (nat_lit
  73285116417)), ((nat_lit 1048576), (nat_lit 8860603138)), ((nat_lit 1048576), (nat_lit
  1100050674176)), ((nat_lit 1048576), (nat_lit 69258523137)), ((nat_lit 1048576), (nat_lit
  4834009858)), ((nat_lit 1048576), (nat_lit 18691697741840)), ((nat_lit 1048576), (nat_lit
  17660905590801)), ((nat_lit 1048576), (nat_lit 17729626185744)), ((nat_lit 1048576), (nat_lit
  17596481077522)), ((nat_lit 1048576), (nat_lit 18695993823504)), ((nat_lit 1048576), (nat_lit
  17665201672465)), ((nat_lit 1048576), (nat_lit 17600777159186)), ((nat_lit 1048576), (nat_lit
  17592454484242)), ((nat_lit 1048576), (nat_lit 18691967230224)), ((nat_lit 1048576), (nat_lit
  17661175079185)), ((nat_lit 1048576), (nat_lit 17596750565906)), ((nat_lit 1048576), (nat_lit
  17592723972626)), ((nat_lit 1048576), (nat_lit 36283883786272)), ((nat_lit 1048576), (nat_lit
  35253091635233)), ((nat_lit 1048576), (nat_lit 35188667121954)), ((nat_lit 1048576), (nat_lit
  35184640528674)), ((nat_lit 2097152), (nat_lit 1099512815888)), ((nat_lit 2097152), (nat_lit
  68720664849)), ((nat_lit 2097152), (nat_lit 137441259792)), ((nat_lit 2097152), (nat_lit
  4296151570)), ((nat_lit 2097152), (nat_lit 1103808897552)), ((nat_lit 2097152), (nat_lit
  73016746513)), ((nat_lit 2097152), (nat_lit 8592233234)), ((nat_lit 2097152), (nat_lit
  269558290)), ((nat_lit 2097152), (nat_lit 1099782304272)), ((nat_lit 2097152), (nat_lit
  68990153233)), ((nat_lit 2097152), (nat_lit 4565639954)), ((nat_lit 2097152), (nat_lit
  539046674)), ((nat_lit 2097152), (nat_lit 17592186114338)), ((nat_lit 2097152), (nat_lit
  18691698860320)), ((nat_lit 2097152), (nat_lit 17660906709281)), ((nat_lit 2097152), (nat_lit
  17596482196002)), ((nat_lit 2097152), (nat_lit 17592455602722)), ((nat_lit 2097152), (nat_lit
  35184372158770)), ((nat_lit 3145728), (nat_lit 1188386)), ((nat_lit 3145728), (nat_lit
  1099513934368)), ((nat_lit 3145728), (nat_lit 68721783329)), ((nat_lit 3145728), (nat_lit
  4297270050)), ((nat_lit 3145728), (nat_lit 270676770)), ((nat_lit 3145728), (nat_lit
  17592187232818)), ((nat_lit 4194304), (nat_lit 2306866))]
/-- The packed raises of the exponents of numerators. -/
def Et14 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 1103807779072)), ((nat_lit 1048576),
  (nat_lit 73015628033)),
  ((nat_lit 1048576), (nat_lit 141736222976)), ((nat_lit 1048576), (nat_lit 1108103860736)),
  ((nat_lit 1048576), (nat_lit 77311709697)), ((nat_lit 1048576), (nat_lit 1099781185792)),
  ((nat_lit 1048576), (nat_lit 68989034753)), ((nat_lit 1048576), (nat_lit 137709629696)),
  ((nat_lit 1048576), (nat_lit 4564521474)), ((nat_lit 1048576), (nat_lit 1104077267456)),
  ((nat_lit 1048576), (nat_lit 73285116417)), ((nat_lit 1048576), (nat_lit 8860603138)), ((nat_lit
  1048576), (nat_lit 1100050674176)), ((nat_lit 1048576), (nat_lit 69258523137)), ((nat_lit
  1048576), (nat_lit 4834009858)), ((nat_lit 1048576), (nat_lit 18691697741840)), ((nat_lit
  1048576), (nat_lit 17660905590801)), ((nat_lit 1048576), (nat_lit 17729626185744)), ((nat_lit
  1048576), (nat_lit 17596481077522)), ((nat_lit 1048576), (nat_lit 18695993823504)), ((nat_lit
  1048576), (nat_lit 17665201672465)), ((nat_lit 1048576), (nat_lit 17600777159186)), ((nat_lit
  1048576), (nat_lit 17592454484242)), ((nat_lit 1048576), (nat_lit 18691967230224)), ((nat_lit
  1048576), (nat_lit 17661175079185)), ((nat_lit 1048576), (nat_lit 17596750565906)), ((nat_lit
  1048576), (nat_lit 17592723972626)), ((nat_lit 1048576), (nat_lit 36283883786272)), ((nat_lit
  1048576), (nat_lit 35253091635233)), ((nat_lit 1048576), (nat_lit 35188667121954)), ((nat_lit
  1048576), (nat_lit 35184640528674)), ((nat_lit 2097152), (nat_lit 1099512815888)), ((nat_lit
  2097152), (nat_lit 68720664849)), ((nat_lit 2097152), (nat_lit 137441259792)), ((nat_lit
  2097152), (nat_lit 4296151570)), ((nat_lit 2097152), (nat_lit 1103808897552)), ((nat_lit
  2097152), (nat_lit 73016746513)), ((nat_lit 2097152), (nat_lit 8592233234)), ((nat_lit 2097152),
  (nat_lit 269558290)), ((nat_lit 2097152), (nat_lit 1099782304272)), ((nat_lit 2097152), (nat_lit
  68990153233)), ((nat_lit 2097152), (nat_lit 4565639954)), ((nat_lit 2097152), (nat_lit
  539046674)), ((nat_lit 2097152), (nat_lit 17592186114338)), ((nat_lit 2097152), (nat_lit
  18691698860320)), ((nat_lit 2097152), (nat_lit 17660906709281)), ((nat_lit 2097152), (nat_lit
  17596482196002)), ((nat_lit 2097152), (nat_lit 17592455602722)), ((nat_lit 2097152), (nat_lit
  35184372158770)), ((nat_lit 3145728), (nat_lit 1188386)), ((nat_lit 3145728), (nat_lit
  1099513934368)), ((nat_lit 3145728), (nat_lit 68721783329)), ((nat_lit 3145728), (nat_lit
  4297270050)), ((nat_lit 3145728), (nat_lit 270676770)), ((nat_lit 3145728), (nat_lit
  17592187232818)), ((nat_lit 4194304), (nat_lit 2306866))]
/-- The rows as pairs of natural numbers. -/
def V14 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], [(nat_lit 2),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 2)],
  (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)],
  [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C14 : Cols := ⟨[(nat_lit 1267650600227077606992588570622), (nat_lit
  1237940038133585770784489471), (nat_lit
  1208924667820123987378176), (nat_lit 1179439825113786089472), (nat_lit
  1298074214633705754211119475459072), (nat_lit 4609433118027283458), (nat_lit 1127000493261824)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 1099512745982), (nat_lit 68720594943), (nat_lit 4296081664), (nat_lit 269488384),
  (nat_lit 17592186044432), (nat_lit 0), (nat_lit 1118480)], [(nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 2167054), (nat_lit 0)]⟩
/-! ### The class 15: 5 lines -/

/-- The exponents of the class 15. -/
noncomputable def A15 : List (List ℕ) := [(nat_lit 65793), (nat_lit 65794), (nat_lit 65808),
  (nat_lit 65809), (nat_lit 65824), (nat_lit
  69633), (nat_lit 69634), (nat_lit 69648), (nat_lit 69649), (nat_lit 69664), (nat_lit 69888),
  (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit 73984), (nat_lit
  131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit 135424)].map (digsK 5)
/-- The exponents of the class 15 with the total power of the variables off the face, packed. -/
def tE15 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  65793) (nat_lit 0) .leaf)
  (nat_lit 65794) (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) (.node (.node .leaf (nat_lit
  65809) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) .leaf)) (nat_lit 69633) (nat_lit 0) (.node
  (.node (.node .leaf (nat_lit 69634) (nat_lit 0) .leaf) (nat_lit 69648) (nat_lit 0) .leaf)
  (nat_lit 69649) (nat_lit 0) (.node .leaf (nat_lit 69664) (nat_lit 0) .leaf))) (nat_lit 69888)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 69889) (nat_lit 0) .leaf) (nat_lit 69904)
  (nat_lit 0) .leaf) (nat_lit 73729) (nat_lit 0) (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf))
  (nat_lit 73984) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 131329) (nat_lit 0) .leaf)
  (nat_lit 131344) (nat_lit 0) .leaf) (nat_lit 135169) (nat_lit 0) (.node .leaf (nat_lit 135184)
  (nat_lit 0) .leaf)))) (nat_lit 135424) (nat_lit 0) (.node (.node (.node (.node (.node .leaf
  (nat_lit 1048833) (nat_lit 0) .leaf) (nat_lit 1048834) (nat_lit 0) .leaf) (nat_lit 1048848)
  (nat_lit 0) (.node .leaf (nat_lit 1048849) (nat_lit 0) .leaf)) (nat_lit 1048864) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 1052673) (nat_lit 0) .leaf) (nat_lit 1052674) (nat_lit 0)
  .leaf) (nat_lit 1052688) (nat_lit 0) (.node .leaf (nat_lit 1052689) (nat_lit 0) .leaf)))
  (nat_lit 1052704) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 1052928) (nat_lit 0)
  .leaf) (nat_lit 1052929) (nat_lit 0) .leaf) (nat_lit 1052944) (nat_lit 0) (.node .leaf (nat_lit
  1056769) (nat_lit 0) .leaf)) (nat_lit 1056784) (nat_lit 0) (.node (.node (.node .leaf (nat_lit
  1057024) (nat_lit 0) .leaf) (nat_lit 1114113) (nat_lit 0) .leaf) (nat_lit 1114114) (nat_lit 0)
  (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf))))) (nat_lit 1114129) (nat_lit 0) (.node
  (.node (.node (.node (.node (.node .leaf (nat_lit 1114144) (nat_lit 0) .leaf) (nat_lit 1114368)
  (nat_lit 0) .leaf) (nat_lit 1114369) (nat_lit 0) (.node .leaf (nat_lit 1114384) (nat_lit 0)
  .leaf)) (nat_lit 1118208) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1118209) (nat_lit 0)
  .leaf) (nat_lit 1118224) (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) (.node .leaf (nat_lit
  1122304) (nat_lit 0) .leaf))) (nat_lit 1179649) (nat_lit 0) (.node (.node (.node (.node .leaf
  (nat_lit 1179664) (nat_lit 0) .leaf) (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744)
  (nat_lit 0) (.node .leaf (nat_lit 2097153) (nat_lit 0) .leaf)) (nat_lit 2097154) (nat_lit 0)
  (.node (.node (.node .leaf (nat_lit 2097168) (nat_lit 0) .leaf) (nat_lit 2097169) (nat_lit 0)
  .leaf) (nat_lit 2097184) (nat_lit 0) (.node .leaf (nat_lit 2097408) (nat_lit 0) .leaf))))
  (nat_lit 2097409) (nat_lit 0) (.node (.node (.node (.node (.node .leaf (nat_lit 2097424)
  (nat_lit 0) .leaf) (nat_lit 2101248) (nat_lit 0) .leaf) (nat_lit 2101249) (nat_lit 0) (.node
  .leaf (nat_lit 2101264) (nat_lit 0) .leaf)) (nat_lit 2101504) (nat_lit 0) (.node (.node (.node
  .leaf (nat_lit 2105344) (nat_lit 0) .leaf) (nat_lit 2162688) (nat_lit 0) .leaf) (nat_lit
  2162689) (nat_lit 0) (.node .leaf (nat_lit 2162704) (nat_lit 0) .leaf))) (nat_lit 2162944)
  (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2166784) (nat_lit 0) .leaf) (nat_lit
  2228224) (nat_lit 0) .leaf) (nat_lit 3145728) (nat_lit 0) (.node .leaf (nat_lit 3145729)
  (nat_lit 0) .leaf)) (nat_lit 3145744) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 3145984)
  (nat_lit 0) .leaf) (nat_lit 3149824) (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node
  .leaf (nat_lit 4194304) (nat_lit 0) .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E15 : List (List ℕ) := (keysK tE15).map (digsK 6)
/-- The rows of the class 15, with the losses. -/
def U15 : List (List ℤ) := [[0, 0, -1, 0, 0, 1], [0, 0, 0, 0, 1, -1, 1], [0, 0, 1, 1, 0, -1, 1],
  [1, 1, 1, 0, 0, -1, 1],
  [1, 1, 1, 1, 0, -2, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0,
  0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 15. -/
def S15 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1,
  0, 3, 1], [0, 0, 1, 3, 0, 1], [0, 3, 1, 0,
  0, 1], [3, 0, 1, 0, 0, 1]]), ([0, 0, 1, 1, 0, -1, 1], [[0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 3, 1],
  [0, 3, 0, 1, 0, 1], [3, 0, 0, 1, 0, 1]]), ([1, 1, 1, 0, 0, -1, 1], [[0, 1, 0, 1, 0, 1], [0, 1,
  0, 1, 2, 1], [0, 1, 0, 3, 0, 1], [1, 0, 0, 1, 0, 1], [1, 0, 0, 1, 2, 1], [1, 0, 0, 3, 0, 1]]),
  ([1, 1, 1, 1, 0, -2, 1], [[0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 2, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1,
  0, 2, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 1]]), ([0, 0, 0, 0, 1, -1, 1], [[0, 0, 1, 1, 1,
  1], [0, 0, 1, 2, 1, 1], [0, 1, 0, 1, 1, 1], [0, 1, 0, 2, 1, 1], [0, 1, 1, 0, 1, 1], [0, 2, 0, 1,
  1, 1], [0, 2, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 2, 1, 1], [1, 0, 1, 0, 1, 1], [2, 0, 0,
  1, 1, 1], [2, 0, 1, 0, 1, 1]])]
theorem ok15 : FacetFamily.Ok 5 (A15.map fun a => (a, 1)) U15 ![12, 12, 12, 17, 26] 21 4 S15 :=
  by decide +kernel
/-- The facet family of the class 15. -/
noncomputable def F15 : FacetFamily 5 := FacetFamily.ofCheck (A15.map fun a => (a, 1)) U15 _ _ 4
  S15 ok15
/-- The packed raises of the exponents. -/
def As15 : List ℕ := [(nat_lit 1103823376384), (nat_lit 1108118413312), (nat_lit 1099796844544),
  (nat_lit
  1104091881472), (nat_lit 1100065349632), (nat_lit 1172526071809), (nat_lit 1176821108737),
  (nat_lit 1168499539969), (nat_lit 1172794576897), (nat_lit 1168768045057), (nat_lit
  1168247881984), (nat_lit 1172542918912), (nat_lit 1168516387072), (nat_lit 1241245614337),
  (nat_lit 1237219082497), (nat_lit 1236967424512), (nat_lit 2203335004176), (nat_lit
  2199308472336), (nat_lit 2272037699601), (nat_lit 2268011167761), (nat_lit 2267759509776)]
/-- The packed raises of all exponents. -/
def Es15 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 1103823376384)), ((nat_lit 0), (nat_lit
  1108118413312)), ((nat_lit 0),
  (nat_lit 1099796844544)), ((nat_lit 0), (nat_lit 1104091881472)), ((nat_lit 0), (nat_lit
  1100065349632)), ((nat_lit 0), (nat_lit 1172526071809)), ((nat_lit 0), (nat_lit 1176821108737)),
  ((nat_lit 0), (nat_lit 1168499539969)), ((nat_lit 0), (nat_lit 1172794576897)), ((nat_lit 0),
  (nat_lit 1168768045057)), ((nat_lit 0), (nat_lit 1168247881984)), ((nat_lit 0), (nat_lit
  1172542918912)), ((nat_lit 0), (nat_lit 1168516387072)), ((nat_lit 0), (nat_lit 1241245614337)),
  ((nat_lit 0), (nat_lit 1237219082497)), ((nat_lit 0), (nat_lit 1236967424512)), ((nat_lit 0),
  (nat_lit 2203335004176)), ((nat_lit 0), (nat_lit 2199308472336)), ((nat_lit 0), (nat_lit
  2272037699601)), ((nat_lit 0), (nat_lit 2268011167761)), ((nat_lit 0), (nat_lit 2267759509776)),
  ((nat_lit 1048576), (nat_lit 4311818496)), ((nat_lit 1048576), (nat_lit 8606855424)), ((nat_lit
  1048576), (nat_lit 285286656)), ((nat_lit 1048576), (nat_lit 4580323584)), ((nat_lit 1048576),
  (nat_lit 553791744)), ((nat_lit 1048576), (nat_lit 73014513921)), ((nat_lit 1048576), (nat_lit
  77309550849)), ((nat_lit 1048576), (nat_lit 68987982081)), ((nat_lit 1048576), (nat_lit
  73283019009)), ((nat_lit 1048576), (nat_lit 69256487169)), ((nat_lit 1048576), (nat_lit
  68736324096)), ((nat_lit 1048576), (nat_lit 73031361024)), ((nat_lit 1048576), (nat_lit
  69004829184)), ((nat_lit 1048576), (nat_lit 141734056449)), ((nat_lit 1048576), (nat_lit
  137707524609)), ((nat_lit 1048576), (nat_lit 137455866624)), ((nat_lit 1048576), (nat_lit
  1103806599185)), ((nat_lit 1048576), (nat_lit 1108101636113)), ((nat_lit 1048576), (nat_lit
  1099780067345)), ((nat_lit 1048576), (nat_lit 1104075104273)), ((nat_lit 1048576), (nat_lit
  1100048572433)), ((nat_lit 1048576), (nat_lit 1099528409360)), ((nat_lit 1048576), (nat_lit
  1103823446288)), ((nat_lit 1048576), (nat_lit 1099796914448)), ((nat_lit 1048576), (nat_lit
  1168231104785)), ((nat_lit 1048576), (nat_lit 1172526141713)), ((nat_lit 1048576), (nat_lit
  1168499609873)), ((nat_lit 1048576), (nat_lit 1168247951888)), ((nat_lit 1048576), (nat_lit
  1236950647313)), ((nat_lit 1048576), (nat_lit 2203318226977)), ((nat_lit 1048576), (nat_lit
  2199291695137)), ((nat_lit 1048576), (nat_lit 2199040037152)), ((nat_lit 1048576), (nat_lit
  2267742732577)), ((nat_lit 2097152), (nat_lit 4295041297)), ((nat_lit 2097152), (nat_lit
  8590078225)), ((nat_lit 2097152), (nat_lit 268509457)), ((nat_lit 2097152), (nat_lit
  4563546385)), ((nat_lit 2097152), (nat_lit 537014545)), ((nat_lit 2097152), (nat_lit 16851472)),
  ((nat_lit 2097152), (nat_lit 4311888400)), ((nat_lit 2097152), (nat_lit 285356560)), ((nat_lit
  2097152), (nat_lit 68719546897)), ((nat_lit 2097152), (nat_lit 73014583825)), ((nat_lit
  2097152), (nat_lit 68988051985)), ((nat_lit 2097152), (nat_lit 68736394000)), ((nat_lit
  2097152), (nat_lit 137439089425)), ((nat_lit 2097152), (nat_lit 1099511632161)), ((nat_lit
  2097152), (nat_lit 1103806669089)), ((nat_lit 2097152), (nat_lit 1099780137249)), ((nat_lit
  2097152), (nat_lit 1099528479264)), ((nat_lit 2097152), (nat_lit 1168231174689)), ((nat_lit
  2097152), (nat_lit 2199023259953)), ((nat_lit 3145728), (nat_lit 74273)), ((nat_lit 3145728),
  (nat_lit 4295111201)), ((nat_lit 3145728), (nat_lit 268579361)), ((nat_lit 3145728), (nat_lit
  16921376)), ((nat_lit 3145728), (nat_lit 68719616801)), ((nat_lit 3145728), (nat_lit
  1099511702065)), ((nat_lit 4194304), (nat_lit 144177))]
/-- The packed raises of the exponents of numerators. -/
def Et15 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 4311818496)), ((nat_lit 1048576),
  (nat_lit 8606855424)), ((nat_lit
  1048576), (nat_lit 285286656)), ((nat_lit 1048576), (nat_lit 4580323584)), ((nat_lit 1048576),
  (nat_lit 553791744)), ((nat_lit 1048576), (nat_lit 73014513921)), ((nat_lit 1048576), (nat_lit
  77309550849)), ((nat_lit 1048576), (nat_lit 68987982081)), ((nat_lit 1048576), (nat_lit
  73283019009)), ((nat_lit 1048576), (nat_lit 69256487169)), ((nat_lit 1048576), (nat_lit
  68736324096)), ((nat_lit 1048576), (nat_lit 73031361024)), ((nat_lit 1048576), (nat_lit
  69004829184)), ((nat_lit 1048576), (nat_lit 141734056449)), ((nat_lit 1048576), (nat_lit
  137707524609)), ((nat_lit 1048576), (nat_lit 137455866624)), ((nat_lit 1048576), (nat_lit
  1103806599185)), ((nat_lit 1048576), (nat_lit 1108101636113)), ((nat_lit 1048576), (nat_lit
  1099780067345)), ((nat_lit 1048576), (nat_lit 1104075104273)), ((nat_lit 1048576), (nat_lit
  1100048572433)), ((nat_lit 1048576), (nat_lit 1099528409360)), ((nat_lit 1048576), (nat_lit
  1103823446288)), ((nat_lit 1048576), (nat_lit 1099796914448)), ((nat_lit 1048576), (nat_lit
  1168231104785)), ((nat_lit 1048576), (nat_lit 1172526141713)), ((nat_lit 1048576), (nat_lit
  1168499609873)), ((nat_lit 1048576), (nat_lit 1168247951888)), ((nat_lit 1048576), (nat_lit
  1236950647313)), ((nat_lit 1048576), (nat_lit 2203318226977)), ((nat_lit 1048576), (nat_lit
  2199291695137)), ((nat_lit 1048576), (nat_lit 2199040037152)), ((nat_lit 1048576), (nat_lit
  2267742732577)), ((nat_lit 2097152), (nat_lit 4295041297)), ((nat_lit 2097152), (nat_lit
  8590078225)), ((nat_lit 2097152), (nat_lit 268509457)), ((nat_lit 2097152), (nat_lit
  4563546385)), ((nat_lit 2097152), (nat_lit 537014545)), ((nat_lit 2097152), (nat_lit 16851472)),
  ((nat_lit 2097152), (nat_lit 4311888400)), ((nat_lit 2097152), (nat_lit 285356560)), ((nat_lit
  2097152), (nat_lit 68719546897)), ((nat_lit 2097152), (nat_lit 73014583825)), ((nat_lit
  2097152), (nat_lit 68988051985)), ((nat_lit 2097152), (nat_lit 68736394000)), ((nat_lit
  2097152), (nat_lit 137439089425)), ((nat_lit 2097152), (nat_lit 1099511632161)), ((nat_lit
  2097152), (nat_lit 1103806669089)), ((nat_lit 2097152), (nat_lit 1099780137249)), ((nat_lit
  2097152), (nat_lit 1099528479264)), ((nat_lit 2097152), (nat_lit 1168231174689)), ((nat_lit
  2097152), (nat_lit 2199023259953)), ((nat_lit 3145728), (nat_lit 74273)), ((nat_lit 3145728),
  (nat_lit 4295111201)), ((nat_lit 3145728), (nat_lit 268579361)), ((nat_lit 3145728), (nat_lit
  16921376)), ((nat_lit 3145728), (nat_lit 68719616801)), ((nat_lit 3145728), (nat_lit
  1099511702065)), ((nat_lit 4194304), (nat_lit 144177))]
/-- The rows as pairs of natural numbers. -/
def V15 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], [(nat_lit 0),
  (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 1), (nat_lit 1), (nat_lit 1), (nat_lit 1),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 2)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 1)], [], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit
  0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit
  0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit
  0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C15 : Cols := ⟨[(nat_lit 1208925818489829853233152), (nat_lit 1180590495918089830400), (nat_lit
  1151796705286422527), (nat_lit 1237940039284255474504957952), (nat_lit
  1267650600228228275596796363776), (nat_lit 4501399529323521), (nat_lit 1100586419200)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  [(nat_lit 4295036928), (nat_lit 268505088), (nat_lit 16847103), (nat_lit 68719542528), (nat_lit
  1099511627792), (nat_lit 0), (nat_lit 69904)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit
  0), (nat_lit 0), (nat_lit 135439), (nat_lit 0)]⟩
/-! ### The class 16: 5 lines -/

/-- The exponents of the class 16. -/
noncomputable def A16 : List (List ℕ) := [(nat_lit 4353), (nat_lit 4368), (nat_lit 4384), (nat_lit
  8449), (nat_lit 8464), (nat_lit
  65793), (nat_lit 65808), (nat_lit 65824), (nat_lit 69633), (nat_lit 69648), (nat_lit 69664),
  (nat_lit 69888), (nat_lit 69889), (nat_lit 69904), (nat_lit 73729), (nat_lit 73744), (nat_lit
  73984), (nat_lit 131329), (nat_lit 131344), (nat_lit 135169), (nat_lit 135184), (nat_lit
  135424)].map (digsK 5)
/-- The exponents of the class 16 with the total power of the variables off the face, packed. -/
def tE16 : LineCont.Pack.Tab := (.node (.node (.node (.node (.node (.node (.node .leaf (nat_lit
  4353) (nat_lit 0) .leaf)
  (nat_lit 4368) (nat_lit 0) .leaf) (nat_lit 4384) (nat_lit 0) (.node .leaf (nat_lit 8449)
  (nat_lit 0) .leaf)) (nat_lit 8464) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 65793)
  (nat_lit 0) .leaf) (nat_lit 65808) (nat_lit 0) .leaf) (nat_lit 65824) (nat_lit 0) (.node .leaf
  (nat_lit 69633) (nat_lit 0) .leaf))) (nat_lit 69648) (nat_lit 0) (.node (.node (.node (.node
  .leaf (nat_lit 69664) (nat_lit 0) .leaf) (nat_lit 69888) (nat_lit 0) .leaf) (nat_lit 69889)
  (nat_lit 0) (.node .leaf (nat_lit 69904) (nat_lit 0) .leaf)) (nat_lit 73729) (nat_lit 0) (.node
  (.node .leaf (nat_lit 73744) (nat_lit 0) .leaf) (nat_lit 73984) (nat_lit 0) (.node .leaf
  (nat_lit 131329) (nat_lit 0) .leaf)))) (nat_lit 131344) (nat_lit 0) (.node (.node (.node (.node
  (.node .leaf (nat_lit 135169) (nat_lit 0) .leaf) (nat_lit 135184) (nat_lit 0) .leaf) (nat_lit
  135424) (nat_lit 0) (.node .leaf (nat_lit 1048833) (nat_lit 0) .leaf)) (nat_lit 1048848)
  (nat_lit 0) (.node (.node .leaf (nat_lit 1048864) (nat_lit 0) .leaf) (nat_lit 1052673) (nat_lit
  0) (.node .leaf (nat_lit 1052688) (nat_lit 0) .leaf))) (nat_lit 1052704) (nat_lit 0) (.node
  (.node (.node (.node .leaf (nat_lit 1052928) (nat_lit 0) .leaf) (nat_lit 1052929) (nat_lit 0)
  .leaf) (nat_lit 1052944) (nat_lit 0) (.node .leaf (nat_lit 1056769) (nat_lit 0) .leaf)) (nat_lit
  1056784) (nat_lit 0) (.node (.node .leaf (nat_lit 1057024) (nat_lit 0) .leaf) (nat_lit 1114113)
  (nat_lit 0) (.node .leaf (nat_lit 1114128) (nat_lit 0) .leaf))))) (nat_lit 1114144) (nat_lit 0)
  (.node (.node (.node (.node (.node (.node .leaf (nat_lit 1114368) (nat_lit 0) .leaf) (nat_lit
  1114369) (nat_lit 0) .leaf) (nat_lit 1114384) (nat_lit 0) (.node .leaf (nat_lit 1118208)
  (nat_lit 0) .leaf)) (nat_lit 1118209) (nat_lit 0) (.node (.node (.node .leaf (nat_lit 1118224)
  (nat_lit 0) .leaf) (nat_lit 1118464) (nat_lit 0) .leaf) (nat_lit 1122304) (nat_lit 0) (.node
  .leaf (nat_lit 1179649) (nat_lit 0) .leaf))) (nat_lit 1179664) (nat_lit 0) (.node (.node (.node
  (.node .leaf (nat_lit 1179904) (nat_lit 0) .leaf) (nat_lit 1183744) (nat_lit 0) .leaf) (nat_lit
  2097153) (nat_lit 0) (.node .leaf (nat_lit 2097168) (nat_lit 0) .leaf)) (nat_lit 2097184)
  (nat_lit 0) (.node (.node .leaf (nat_lit 2097408) (nat_lit 0) .leaf) (nat_lit 2097409) (nat_lit
  0) (.node .leaf (nat_lit 2097424) (nat_lit 0) .leaf)))) (nat_lit 2101248) (nat_lit 0) (.node
  (.node (.node (.node (.node .leaf (nat_lit 2101249) (nat_lit 0) .leaf) (nat_lit 2101264)
  (nat_lit 0) .leaf) (nat_lit 2101504) (nat_lit 0) (.node .leaf (nat_lit 2105344) (nat_lit 0)
  .leaf)) (nat_lit 2162688) (nat_lit 0) (.node (.node .leaf (nat_lit 2162689) (nat_lit 0) .leaf)
  (nat_lit 2162704) (nat_lit 0) (.node .leaf (nat_lit 2162944) (nat_lit 0) .leaf))) (nat_lit
  2166784) (nat_lit 0) (.node (.node (.node (.node .leaf (nat_lit 2228224) (nat_lit 0) .leaf)
  (nat_lit 3145728) (nat_lit 0) .leaf) (nat_lit 3145729) (nat_lit 0) (.node .leaf (nat_lit
  3145744) (nat_lit 0) .leaf)) (nat_lit 3145984) (nat_lit 0) (.node (.node .leaf (nat_lit 3149824)
  (nat_lit 0) .leaf) (nat_lit 3211264) (nat_lit 0) (.node .leaf (nat_lit 4194304) (nat_lit 0)
  .leaf))))))
/-- The same exponents as lists. -/
noncomputable def E16 : List (List ℕ) := (keysK tE16).map (digsK 6)
/-- The rows of the class 16, with the losses. -/
def U16 : List (List ℤ) := [[-2, -1, 0, 0, 0, 2], [0, 0, -1, 0, 0, 1], [0, 0, 1, 0, 1, -1, 1], [0,
  0, 1, 1, 0, -1, 1], [0,
  0, 1, 1, 1, -2, 1], [1, 1, 1, 0, 0, -1, 1], [1, 1, 1, 0, 1, -2, 1], [1, 1, 1, 1, 0, -2, 1], [1,
  1, 1, 1, 1, -3, 1], [-1, -1, -1, -1, -1, 4], [0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [1, 0, 0,
  0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]
/-- The completeness of the rows of the class 16. -/
def S16 : List (List ℤ × List (List ℤ)) := [([0, 0, -1, 0, 0, 1], [[0, 0, 1, 0, 0, 1], [0, 0, 1,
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
  1]]), ([-2, -1, 0, 0, 0, 2], [])]
theorem ok16 : FacetFamily.Ok 5 (A16.map fun a => (a, 1)) U16 ![8, 14, 15, 22, 22] 22 4 S16 :=
  by decide +kernel
/-- The facet family of the class 16. -/
noncomputable def F16 : FacetFamily 5 := FacetFamily.ofCheck (A16.map fun a => (a, 1)) U16 _ _ 4
  S16 ok16
/-- The packed raises of the exponents. -/
def As16 : List ℕ := [(nat_lit 4786174385197056), (nat_lit 4522291594530817), (nat_lit
  4539888361803776), (nat_lit
  9289778576039936), (nat_lit 9025895785373697), (nat_lit 72340168544092416), (nat_lit
  72076285753426177), (nat_lit 72093882520699136), (nat_lit 76842668642009104), (nat_lit
  76578785851342865), (nat_lit 76596382618615824), (nat_lit 76562293176996098), (nat_lit
  76843772734935296), (nat_lit 76579889944269057), (nat_lit 81346272832851984), (nat_lit
  81082390042185745), (nat_lit 81065897367838978), (nat_lit 144397766893830656), (nat_lit
  144133884103164417), (nat_lit 148900266991747344), (nat_lit 148636384201081105), (nat_lit
  148619891526734338)]
/-- The packed raises of all exponents. -/
def Es16 : List (ℕ × ℕ) := [((nat_lit 0), (nat_lit 4786174385197056)), ((nat_lit 0), (nat_lit
  4522291594530817)), ((nat_lit
  0), (nat_lit 4539888361803776)), ((nat_lit 0), (nat_lit 9289778576039936)), ((nat_lit 0),
  (nat_lit 9025895785373697)), ((nat_lit 0), (nat_lit 72340168544092416)), ((nat_lit 0), (nat_lit
  72076285753426177)), ((nat_lit 0), (nat_lit 72093882520699136)), ((nat_lit 0), (nat_lit
  76842668642009104)), ((nat_lit 0), (nat_lit 76578785851342865)), ((nat_lit 0), (nat_lit
  76596382618615824)), ((nat_lit 0), (nat_lit 76562293176996098)), ((nat_lit 0), (nat_lit
  76843772734935296)), ((nat_lit 0), (nat_lit 76579889944269057)), ((nat_lit 0), (nat_lit
  81346272832851984)), ((nat_lit 0), (nat_lit 81082390042185745)), ((nat_lit 0), (nat_lit
  81065897367838978)), ((nat_lit 0), (nat_lit 144397766893830656)), ((nat_lit 0), (nat_lit
  144133884103164417)), ((nat_lit 0), (nat_lit 148900266991747344)), ((nat_lit 0), (nat_lit
  148636384201081105)), ((nat_lit 0), (nat_lit 148619891526734338)), ((nat_lit 1048576), (nat_lit
  282574775652608)), ((nat_lit 1048576), (nat_lit 18691984986369)), ((nat_lit 1048576), (nat_lit
  36288752259328)), ((nat_lit 1048576), (nat_lit 4785074873569296)), ((nat_lit 1048576), (nat_lit
  4521192082903057)), ((nat_lit 1048576), (nat_lit 4538788850176016)), ((nat_lit 1048576),
  (nat_lit 4504699408556290)), ((nat_lit 1048576), (nat_lit 4786178966495488)), ((nat_lit
  1048576), (nat_lit 4522296175829249)), ((nat_lit 1048576), (nat_lit 9288679064412176)),
  ((nat_lit 1048576), (nat_lit 9024796273745937)), ((nat_lit 1048576), (nat_lit
  9008303599399170)), ((nat_lit 1048576), (nat_lit 72339069032464656)), ((nat_lit 1048576),
  (nat_lit 72075186241798417)), ((nat_lit 1048576), (nat_lit 72092783009071376)), ((nat_lit
  1048576), (nat_lit 72058693567451650)), ((nat_lit 1048576), (nat_lit 72340173125390848)),
  ((nat_lit 1048576), (nat_lit 72076290334724609)), ((nat_lit 1048576), (nat_lit
  76561193665368338)), ((nat_lit 1048576), (nat_lit 76842673223307536)), ((nat_lit 1048576),
  (nat_lit 76578790432641297)), ((nat_lit 1048576), (nat_lit 76562297758294530)), ((nat_lit
  1048576), (nat_lit 81064797856211218)), ((nat_lit 1048576), (nat_lit 144396667382202896)),
  ((nat_lit 1048576), (nat_lit 144132784591536657)), ((nat_lit 1048576), (nat_lit
  144116291917189890)), ((nat_lit 1048576), (nat_lit 148618792015106578)), ((nat_lit 2097152),
  (nat_lit 281475264024848)), ((nat_lit 2097152), (nat_lit 17592473358609)), ((nat_lit 2097152),
  (nat_lit 35189240631568)), ((nat_lit 2097152), (nat_lit 1099799011842)), ((nat_lit 2097152),
  (nat_lit 282579356951040)), ((nat_lit 2097152), (nat_lit 18696566284801)), ((nat_lit 2097152),
  (nat_lit 4503599896928530)), ((nat_lit 2097152), (nat_lit 4785079454867728)), ((nat_lit
  2097152), (nat_lit 4521196664201489)), ((nat_lit 2097152), (nat_lit 4504703989854722)),
  ((nat_lit 2097152), (nat_lit 9007204087771410)), ((nat_lit 2097152), (nat_lit
  72057594055823890)), ((nat_lit 2097152), (nat_lit 72339073613763088)), ((nat_lit 2097152),
  (nat_lit 72075190823096849)), ((nat_lit 2097152), (nat_lit 72058698148750082)), ((nat_lit
  2097152), (nat_lit 76561198246666770)), ((nat_lit 2097152), (nat_lit 144115192405562130)),
  ((nat_lit 3145728), (nat_lit 287384082)), ((nat_lit 3145728), (nat_lit 281479845323280)),
  ((nat_lit 3145728), (nat_lit 17597054657041)), ((nat_lit 3145728), (nat_lit 1104380310274)),
  ((nat_lit 3145728), (nat_lit 4503604478226962)), ((nat_lit 3145728), (nat_lit
  72057598637122322)), ((nat_lit 4194304), (nat_lit 4868682514))]
/-- The packed raises of the exponents of numerators. -/
def Et16 : List (ℕ × ℕ) := [((nat_lit 1048576), (nat_lit 282574775652608)), ((nat_lit 1048576),
  (nat_lit 18691984986369)),
  ((nat_lit 1048576), (nat_lit 36288752259328)), ((nat_lit 1048576), (nat_lit 4785074873569296)),
  ((nat_lit 1048576), (nat_lit 4521192082903057)), ((nat_lit 1048576), (nat_lit
  4538788850176016)), ((nat_lit 1048576), (nat_lit 4504699408556290)), ((nat_lit 1048576),
  (nat_lit 4786178966495488)), ((nat_lit 1048576), (nat_lit 4522296175829249)), ((nat_lit
  1048576), (nat_lit 9288679064412176)), ((nat_lit 1048576), (nat_lit 9024796273745937)),
  ((nat_lit 1048576), (nat_lit 9008303599399170)), ((nat_lit 1048576), (nat_lit
  72339069032464656)), ((nat_lit 1048576), (nat_lit 72075186241798417)), ((nat_lit 1048576),
  (nat_lit 72092783009071376)), ((nat_lit 1048576), (nat_lit 72058693567451650)), ((nat_lit
  1048576), (nat_lit 72340173125390848)), ((nat_lit 1048576), (nat_lit 72076290334724609)),
  ((nat_lit 1048576), (nat_lit 76561193665368338)), ((nat_lit 1048576), (nat_lit
  76842673223307536)), ((nat_lit 1048576), (nat_lit 76578790432641297)), ((nat_lit 1048576),
  (nat_lit 76562297758294530)), ((nat_lit 1048576), (nat_lit 81064797856211218)), ((nat_lit
  1048576), (nat_lit 144396667382202896)), ((nat_lit 1048576), (nat_lit 144132784591536657)),
  ((nat_lit 1048576), (nat_lit 144116291917189890)), ((nat_lit 1048576), (nat_lit
  148618792015106578)), ((nat_lit 2097152), (nat_lit 281475264024848)), ((nat_lit 2097152),
  (nat_lit 17592473358609)), ((nat_lit 2097152), (nat_lit 35189240631568)), ((nat_lit 2097152),
  (nat_lit 1099799011842)), ((nat_lit 2097152), (nat_lit 282579356951040)), ((nat_lit 2097152),
  (nat_lit 18696566284801)), ((nat_lit 2097152), (nat_lit 4503599896928530)), ((nat_lit 2097152),
  (nat_lit 4785079454867728)), ((nat_lit 2097152), (nat_lit 4521196664201489)), ((nat_lit
  2097152), (nat_lit 4504703989854722)), ((nat_lit 2097152), (nat_lit 9007204087771410)),
  ((nat_lit 2097152), (nat_lit 72057594055823890)), ((nat_lit 2097152), (nat_lit
  72339073613763088)), ((nat_lit 2097152), (nat_lit 72075190823096849)), ((nat_lit 2097152),
  (nat_lit 72058698148750082)), ((nat_lit 2097152), (nat_lit 76561198246666770)), ((nat_lit
  2097152), (nat_lit 144115192405562130)), ((nat_lit 3145728), (nat_lit 287384082)), ((nat_lit
  3145728), (nat_lit 281479845323280)), ((nat_lit 3145728), (nat_lit 17597054657041)), ((nat_lit
  3145728), (nat_lit 1104380310274)), ((nat_lit 3145728), (nat_lit 4503604478226962)), ((nat_lit
  3145728), (nat_lit 72057598637122322)), ((nat_lit 4194304), (nat_lit 4868682514))]
/-- The rows as pairs of natural numbers. -/
def V16 : List (List ℕ × List ℕ × ℕ) := [([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 2)], [(nat_lit 2),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1)], [(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0),
  (nat_lit 1), (nat_lit 0), (nat_lit 1), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1),
  (nat_lit 1), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 1)], (nat_lit 1)), ([(nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 1),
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
  0), (nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], (nat_lit 0)), ([(nat_lit 1), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0)], (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0),
  (nat_lit 0)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)],
  (nat_lit 0)), ([(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 1), (nat_lit 0)],
  [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)], (nat_lit 0))]
/-- The columns of the rows. -/
def C16 : Cols := ⟨[(nat_lit 1329227994548185941183709536480919550), (nat_lit
  1298072977903775187035100282879999),
  (nat_lit 1266413870296509305073490197504), (nat_lit 1361129467682517123920624285899345100800),
  (nat_lit 1393796574908162709614870079197480989229056), (nat_lit 4948131016192464668031190018),
  (nat_lit 1210107565283851686117376)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 0), (nat_lit 0), (nat_lit 0)], [(nat_lit 281479557939198), (nat_lit 17596767272959),
  (nat_lit 1104092926192), (nat_lit 4503604190842880), (nat_lit 72057598349738240), (nat_lit 0),
  (nat_lit 4581298432)], [(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0),
  (nat_lit 13456511214), (nat_lit 0)]⟩

end QED.FourLoop.SetThree.Num.PoleBGHJ
